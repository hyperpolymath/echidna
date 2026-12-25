// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! MetiTarski ATP backend
//!
//! MetiTarski is a first-order automated theorem prover extended with
//! support for transcendental functions (sin, cos, exp, log, etc.) via
//! real-closed field decision procedures.
//!
//! Features:
//! - First-order logic with transcendental arithmetic
//! - TPTP format input with real-arithmetic extensions
//! - Polynomial/exponential/trigonometric function reasoning
//! - RCF integration for decision procedures

#![allow(dead_code)]

use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use tokio::process::Command;

use super::{tptp_output, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

/// MetiTarski theorem prover backend
pub struct MetiTarskiBackend {
    config: ProverConfig,
}

impl MetiTarskiBackend {
    pub fn new(config: ProverConfig) -> Self {
        MetiTarskiBackend { config }
    }

    /// Convert proof state to TPTP format
    fn to_tptp(&self, state: &ProofState) -> Result<String> {
        let mut tptp = String::new();

        for (i, axiom) in state.context.axioms.iter().enumerate() {
            tptp.push_str(&format!("fof(axiom_{}, axiom, {}).\n", i, axiom));
        }

        for (i, def) in state.context.definitions.iter().enumerate() {
            tptp.push_str(&format!("fof(definition_{}, axiom, {}).\n", i, def));
        }

        if let Some(goal) = state.goals.first() {
            tptp.push_str(&format!("fof(conjecture, conjecture, {}).\n", goal.target));
        }

        Ok(tptp)
    }

    /// Parse MetiTarski output to determine proof success
    fn parse_result(&self, output: &str) -> Result<bool> {
        // Only the SZS status is a verdict. Free text is not: Vampire, for one,
        // prints "Termination reason: Refutation not found" when it fails.
        tptp_output::parse_szs_refutation("MetiTarski", output)
    }
}

#[async_trait]
impl ProverBackend for MetiTarskiBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::MetiTarski
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("--version")
            .output()
            .await
            .context("Failed to run metit --version")?;

        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);

        let version = if !stderr.is_empty() {
            stderr.lines().next().unwrap_or("unknown").to_string()
        } else {
            stdout.lines().next().unwrap_or("unknown").to_string()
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
            "metitarski_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );

        for line in content.lines() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('%') {
                continue;
            }

            if line.starts_with("fof(") {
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
            "MetiTarski is a fully automated prover - interactive tactics not supported"
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // The original source is preferred: `to_tptp` rebuilds the problem from
        // a line-based reading that loses anything it did not recognise.
        let problems = tptp_output::problems("MetiTarski", state, "metitarski_source", |goal| {
            self.to_tptp(goal)
        })?;
        tptp_output::prove_each(
            "MetiTarski",
            &problems,
            self.config.timeout + 5,
            || Command::new(&self.config.executable),
            |output| self.parse_result(output),
        )
        .await
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_tptp(state)
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "metitarski", vec![], limit)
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
    fn test_metitarski_kind() {
        let config = ProverConfig::default();
        let backend = MetiTarskiBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::MetiTarski);
    }

    #[test]
    fn test_metitarski_to_tptp() {
        let config = ProverConfig::default();
        let backend = MetiTarskiBackend::new(config);

        let mut state = ProofState::default();
        state.context.axioms.push("sin(x) < 1".to_string());
        state.goals.push(Goal {
            id: "goal_0".to_string(),
            target: Term::Const("cos(x) >= 0".to_string()),
            hypotheses: vec![],
        });
        let tptp = backend.to_tptp(&state).expect("to_tptp failed");
        assert!(tptp.contains("fof(axiom_0, axiom, sin(x) < 1)."));
        assert!(tptp.contains("fof(conjecture, conjecture, cos(x) >= 0)."));
    }

    #[test]
    fn test_metitarski_parse_result_theorem() {
        let config = ProverConfig::default();
        let backend = MetiTarskiBackend::new(config);

        let output = "% SZS status Theorem\nproof found";
        let result = backend.parse_result(output).expect("parse_result failed");
        assert!(result);
    }

    #[test]
    fn test_metitarski_parse_result_satisfiable() {
        let config = ProverConfig::default();
        let backend = MetiTarskiBackend::new(config);

        let output = "% SZS status Satisfiable\nmodel not found";
        let result = backend.parse_result(output).expect("parse_result failed");
        assert!(!result);
    }

    #[test]
    fn verdict_szs_line_only() {
        let backend = MetiTarskiBackend::new(ProverConfig::default());
        for (output, want) in [
            // MetiTarski follows the TPTP SZS convention; not checked against a real run.
            ("SZS status Theorem for t.tptp", Some(true)),
            ("SZS status GaveUp for t.tptp", Some(false)),
            ("not proved", None),
            ("cnf(unproved_lemma, axiom, p).", None),
        ] {
            assert_eq!(backend.parse_result(output).ok(), want, "{output}");
        }
    }
}
