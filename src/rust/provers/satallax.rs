// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! Satallax higher-order automated theorem prover backend

#![allow(dead_code)]

use super::process::{version_limit, OutputWithin};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use tokio::process::Command;

use super::{tptp_output, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

pub struct SatallaxBackend {
    config: ProverConfig,
}

impl SatallaxBackend {
    pub fn new(config: ProverConfig) -> Self {
        SatallaxBackend { config }
    }

    fn to_tptp(&self, state: &ProofState) -> Result<String> {
        let mut tptp = String::new();
        for (i, axiom) in state.context.axioms.iter().enumerate() {
            tptp.push_str(&format!("thf(axiom_{}, axiom, {}).\n", i, axiom));
        }
        for (i, def) in state.context.definitions.iter().enumerate() {
            tptp.push_str(&format!("thf(definition_{}, axiom, {}).\n", i, def));
        }
        if let Some(goal) = state.goals.first() {
            tptp.push_str(&format!("thf(conjecture, conjecture, {}).\n", goal.target));
        }
        Ok(tptp)
    }

    fn parse_result(&self, output: &str) -> Result<bool> {
        tptp_output::parse_szs_status(output)
    }
}

#[async_trait]
impl ProverBackend for SatallaxBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Satallax
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("-v")
            .output_within(version_limit(self.config.timeout))
            .await
            .context("Failed to run satallax -v")?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let version = if !stdout.is_empty() {
            stdout.lines().next().unwrap_or("unknown").to_string()
        } else {
            stderr.lines().next().unwrap_or("unknown").to_string()
        };
        Ok(version.trim().to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .context("Failed to read proof file")?;
        let mut state = self.parse_string(&content).await?;
        state.metadata.insert(
            "source_path".to_string(),
            serde_json::Value::String(path.to_string_lossy().into_owned()),
        );
        Ok(state)
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut state = ProofState::default();
        state.metadata.insert(
            "satallax_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        for line in content.lines() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('%') {
                continue;
            }
            if line.starts_with("thf(") {
                if let Some(formula) = line.split(',').nth(2) {
                    let formula = formula.trim_end_matches(").").trim();
                    if line.contains("axiom") {
                        state.context.axioms.push(formula.to_string());
                    } else if line.contains("conjecture") {
                        state.goals.push(Goal {
                            id: format!("goal_{}", state.goals.len()),
                            target: Term::Const(formula.to_string()),
                            hypotheses: vec![],
                        });
                    }
                }
            }
        }
        Ok(state)
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!(
            "Satallax is a fully automated prover - interactive tactics not supported"
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let problems = tptp_output::problems("Satallax", state, "satallax_source", |goal| {
            self.to_tptp(goal)
        })?;
        tptp_output::prove_each_satallax("Satallax", &problems, &self.config).await
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_tptp(state)
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        let tactics = vec![Tactic::Custom {
            prover: "satallax".to_string(),
            command: "timeout".to_string(),
            args: vec![format!("{}", self.config.timeout)],
        }];
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "satallax", tactics, limit)
                .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        Ok(vec![])
    }

    fn config(&self) -> &ProverConfig {
        &self.config
    }

    fn set_config(&mut self, config: ProverConfig) {
        self.config = config;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_satallax_backend_creation() {
        let config = ProverConfig::default();
        let backend = SatallaxBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::Satallax);
    }

    #[test]
    fn test_satallax_parse_result_theorem() {
        let config = ProverConfig::default();
        let backend = SatallaxBackend::new(config);
        assert!(backend.parse_result("% SZS status Theorem\n").unwrap());
    }

    #[test]
    fn test_satallax_parse_result_satisfiable() {
        let config = ProverConfig::default();
        let backend = SatallaxBackend::new(config);
        assert!(!backend.parse_result("% SZS status Satisfiable\n").unwrap());
    }

    /// Exit statuses from Satallax 2.7's `satallaxmain.ml`: 20 for a theorem,
    /// 10 for a countermodel. The problem has to arrive as a file.
    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_exit_twenty_is_a_theorem() {
        for (status, exit, want) in [
            ("Theorem", 20, Some(true)),
            ("CounterSatisfiable", 10, Some(false)),
            ("Theorem", 3, None),
        ] {
            let dir = tempfile::tempdir().unwrap();
            let executable = dir.path().join("satallax");
            crate::provers::test_fixture::write_executable(
                &executable,
                &format!("#!/bin/sh\ngrep -q conjecture \"$3\" || exit 1\necho '% SZS status {status}'\nexit {exit}\n"),
            );
            let backend = SatallaxBackend::new(ProverConfig {
                executable,
                timeout: 10,
                ..Default::default()
            });
            let state = backend
                .parse_string("thf(c, conjecture, $true).")
                .await
                .unwrap();
            let got = backend.verify_proof(&state).await;
            assert_eq!(got.as_ref().ok(), want.as_ref(), "{status} {exit}: {got:?}");
        }
    }
}
