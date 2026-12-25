// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! iProver ATP backend
//!
//! iProver is a competitive first-order automated theorem prover that combines
//! tableau and resolution strategies through a portfolio approach.
//!
//! Features:
//! - First-order logic with equality
//! - TPTP format input/output
//! - Multiple proof strategies (tableau, resolution, instantiation)
//! - Award-winning CASC performance

#![allow(dead_code)]

use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use tokio::process::Command;

use super::{tptp_output, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

/// iProver theorem prover backend
pub struct IProverBackend {
    config: ProverConfig,
}

impl IProverBackend {
    pub fn new(config: ProverConfig) -> Self {
        IProverBackend { config }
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

    /// Parse iProver output to determine proof success
    fn parse_result(&self, output: &str) -> Result<bool> {
        // Only the SZS status is a verdict. Free text is not: Vampire, for one,
        // prints "Termination reason: Refutation not found" when it fails.
        tptp_output::parse_szs_refutation("iProver", output)
    }
}

#[async_trait]
impl ProverBackend for IProverBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::IProver
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("--version")
            .output()
            .await
            .context("Failed to run iprover --version")?;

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
            "iprover_source".to_string(),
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
            "iProver is a fully automated prover - interactive tactics not supported"
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // The original source is preferred: `to_tptp` rebuilds the problem from
        // a line-based reading that loses anything it did not recognise.
        let problems = tptp_output::problems("iProver", state, "iprover_source", |goal| {
            self.to_tptp(goal)
        })?;
        tptp_output::prove_each(
            "iProver",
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
            crate::provers::gnn_augment_tactics(&self.config, state, "iprover", vec![], limit)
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
    fn test_iprover_kind() {
        let config = ProverConfig::default();
        let backend = IProverBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::IProver);
    }

    #[test]
    fn test_iprover_to_tptp() {
        let config = ProverConfig::default();
        let backend = IProverBackend::new(config);

        let mut state = ProofState::default();
        state.context.axioms.push("p => q".to_string());
        state.goals.push(Goal {
            id: "goal_0".to_string(),
            target: Term::Const("q".to_string()),
            hypotheses: vec![],
        });
        let tptp = backend.to_tptp(&state).expect("to_tptp failed");
        assert!(tptp.contains("fof(axiom_0, axiom, p => q)."));
        assert!(tptp.contains("fof(conjecture, conjecture, q)."));
    }

    #[test]
    fn test_iprover_parse_result_theorem() {
        let config = ProverConfig::default();
        let backend = IProverBackend::new(config);

        let output = "% SZS status Theorem\nproof found";
        let result = backend.parse_result(output).expect("parse_result failed");
        assert!(result);
    }

    #[test]
    fn test_iprover_parse_result_satisfiable() {
        let config = ProverConfig::default();
        let backend = IProverBackend::new(config);

        let output = "% SZS status Satisfiable\nmodel not found";
        let result = backend.parse_result(output).expect("parse_result failed");
        assert!(!result);
    }

    #[test]
    fn verdict_szs_line_only() {
        let backend = IProverBackend::new(ProverConfig::default());
        for (output, want) in [
            // iProver follows the TPTP SZS convention; not checked against a real run.
            ("% SZS status Theorem for t.p", Some(true)),
            ("% SZS status CounterSatisfiable for t.p", Some(false)),
            ("% NOT SUCCESSFUL: NO SUCCESS", None),
            ("Refutation found: false", None),
        ] {
            assert_eq!(backend.parse_result(output).ok(), want, "{output}");
        }
    }
}
