// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath)

//! Zipperposition Backend
//!
//! Zipperposition is a higher-order and first-order automated theorem prover
//! for the TPTP/TSTP format. Supports full TPTP syntax with superposition,
//! resolution, and unification.
//!
//! Input format: TPTP `.p` files (problem statements with FOL + HOL).
//! Executable: `zipperposition` with `--input tptp` flag.

#![allow(dead_code)]

use anyhow::Context;
use anyhow::Result;
use async_trait::async_trait;
use std::path::PathBuf;
use tokio::process::Command;

use super::{tptp_output, verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

/// Zipperposition ATP backend
pub struct ZipperpositionBackend {
    /// Backend configuration (executable path, timeout, etc.)
    config: ProverConfig,
}

impl ZipperpositionBackend {
    /// Create a new Zipperposition backend with the given configuration
    pub fn new(config: ProverConfig) -> Self {
        ZipperpositionBackend { config }
    }

    /// Parse Zipperposition output to determine success or failure
    ///
    /// Proved when the SZS status is "Theorem".
    fn parse_result(&self, output: &str) -> Result<bool> {
        tptp_output::parse_szs_status(output)
    }
}

#[async_trait]
impl ProverBackend for ZipperpositionBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Zipperposition
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("--version")
            .output()
            .await
            .context("Failed to get Zipperposition version")?;

        Ok(String::from_utf8_lossy(&output.stdout).to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path).await?;
        self.parse_string(&content).await
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut state = ProofState {
            goals: vec![Goal {
                id: "zipperposition-file".to_string(),
                target: Term::Const(content.to_string()),
                hypotheses: vec![],
            }],
            ..ProofState::default()
        };
        state.metadata.insert(
            "zipperposition_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        Ok(state)
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Ok(TacticResult::Error(
            "Tactic application not supported for Zipperposition".to_string(),
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let source = verdict::required_source("Zipperposition", state, "zipperposition_source")?;
        tptp_output::one_conjecture("Zipperposition", source)?;
        let file = tempfile::Builder::new()
            .prefix("echidna_zipperposition_")
            .suffix(".p")
            .tempfile()
            .context("Zipperposition: creating the problem file")?;
        tokio::fs::write(file.path(), source)
            .await
            .context("Zipperposition: writing the problem file")?;
        let output = tptp_output::run(
            "Zipperposition",
            Command::new(&self.config.executable)
                .arg("--input")
                .arg("tptp")
                .arg(file.path()),
            "",
            self.config.timeout + 5,
        )
        .await?;
        tptp_output::settle("Zipperposition", &output, |out| self.parse_result(out))
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        Ok(state
            .goals
            .iter()
            .map(|g| format!("{}", g.target))
            .collect::<Vec<_>>()
            .join("\n"))
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // Zipperposition is a higher-order superposition ATP.
        // Suggestions are prover flags and strategy hints.
        let tactics = vec![
            Tactic::Custom {
                prover: "zipperposition".to_string(),
                command: "strategy".to_string(),
                args: vec!["--mode best".to_string()],
            },
            Tactic::Custom {
                prover: "zipperposition".to_string(),
                command: "strategy".to_string(),
                args: vec!["--mode ho-competitive".to_string()],
            },
            Tactic::Custom {
                prover: "zipperposition".to_string(),
                command: "set-option".to_string(),
                args: vec!["--ho-unif-max-depth 4".to_string()],
            },
            Tactic::Custom {
                prover: "zipperposition".to_string(),
                command: "set-option".to_string(),
                args: vec!["--fp-index ".to_string()],
            },
            Tactic::Simplify,
        ];
        Ok(crate::provers::gnn_augment_tactics(
            &self.config,
            state,
            "zipperposition",
            tactics,
            limit,
        )
        .await)
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // ATP solvers do not maintain searchable theorem libraries.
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
    fn test_zipperposition_backend_creation() {
        let config = ProverConfig::default();
        let backend = ZipperpositionBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::Zipperposition);
    }

    #[test]
    fn test_parse_result_success() {
        let config = ProverConfig::default();
        let backend = ZipperpositionBackend::new(config);
        let output = "% SZS status Theorem\n";
        assert!(backend.parse_result(output).unwrap());
    }

    #[test]
    fn test_parse_result_unknown() {
        let config = ProverConfig::default();
        let backend = ZipperpositionBackend::new(config);
        let output = "% SZS status Unknown\n";
        assert!(!backend.parse_result(output).unwrap());
    }

    #[test]
    fn verdict_szs_line_only() {
        let backend = ZipperpositionBackend::new(ProverConfig::default());
        for (output, want) in [
            // The TPTP SZS convention; not checked against a real run.
            ("% SZS status Theorem for 't.p'", Some(true)),
            ("% SZS status GaveUp for 't.p'", Some(false)),
            (
                "% SZS status Theorem for a\n% SZS status Satisfiable for b",
                Some(false),
            ),
            ("name: SZS status Theorem", Some(false)),
        ] {
            assert_eq!(backend.parse_result(output).ok(), want, "{output}");
        }
    }
}
