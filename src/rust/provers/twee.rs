// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! Twee equational theorem prover backend
//!
//! Twee is a fully automated pure equational theorem prover based on the
//! Knuth-Bendix completion procedure. It is deterministic and has been
//! formally audited, making it trust-tier 3.
//!
//! Features:
//! - Pure equational reasoning (FOL without predicates)
//! - Knuth-Bendix completion algorithm
//! - Deterministic output (fully auditable)
//! - TPTP equality-only input

#![allow(dead_code)]

use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use tokio::process::Command;

use super::{tptp_output, verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

/// Twee equational theorem prover backend
pub struct TweeBackend {
    config: ProverConfig,
}

impl TweeBackend {
    pub fn new(config: ProverConfig) -> Self {
        TweeBackend { config }
    }

    /// Convert proof state to TPTP equational format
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

    /// Parse Twee output to determine proof success
    fn parse_result(&self, output: &str) -> Result<bool> {
        // Twee closes with one line such as
        // `RESULT: Theorem (the conjecture is true).`
        let results: Vec<&str> = output
            .lines()
            .filter_map(|line| line.strip_prefix("RESULT: "))
            .filter_map(|result| result.split_whitespace().next())
            .collect();
        if !results.is_empty() {
            return Ok(results
                .iter()
                .all(|r| matches!(*r, "Theorem" | "Unsatisfiable")));
        }
        if verdict::has_line(output, "COUNTER-SATISFIABLE") {
            Ok(false)
        } else if verdict::has_line(output, "THEOREM") {
            Ok(true)
        } else {
            tptp_output::parse_szs_refutation("Twee", output)
        }
    }
}

#[async_trait]
impl ProverBackend for TweeBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Twee
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("--version")
            .output()
            .await
            .context("Failed to run twee --version")?;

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
            "twee_source".to_string(),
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
            "Twee is a fully automated equational prover - interactive tactics not supported"
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // The original source is preferred: `to_tptp` rebuilds the problem from
        // a line-based reading that loses anything it did not recognise.
        let problems =
            tptp_output::problems("Twee", state, "twee_source", |goal| self.to_tptp(goal))?;
        tptp_output::prove_each(
            "Twee",
            &problems,
            self.config.timeout + 5,
            || {
                let mut command = Command::new(&self.config.executable);
                // Without `-` Twee reads no input at all.
                command.arg("-");
                command
            },
            |output| self.parse_result(output),
        )
        .await
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_tptp(state)
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        Ok(crate::provers::gnn_augment_tactics(&self.config, state, "twee", vec![], limit).await)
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
    fn test_twee_kind() {
        let config = ProverConfig::default();
        let backend = TweeBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::Twee);
    }

    #[test]
    fn test_twee_to_tptp() {
        let config = ProverConfig::default();
        let backend = TweeBackend::new(config);

        let mut state = ProofState::default();
        state.context.axioms.push("f(x) = g(x)".to_string());
        state.goals.push(Goal {
            id: "goal_0".to_string(),
            target: Term::Const("f(a) = g(a)".to_string()),
            hypotheses: vec![],
        });
        let tptp = backend.to_tptp(&state).expect("to_tptp failed");
        assert!(tptp.contains("fof(axiom_0, axiom, f(x) = g(x))."));
        assert!(tptp.contains("fof(conjecture, conjecture, f(a) = g(a))."));
    }

    #[test]
    fn test_twee_parse_result_theorem() {
        let config = ProverConfig::default();
        let backend = TweeBackend::new(config);

        let output = "THEOREM";
        let result = backend.parse_result(output).expect("parse_result failed");
        assert!(result);
    }

    #[test]
    fn test_twee_parse_result_counter_satisfiable() {
        let config = ProverConfig::default();
        let backend = TweeBackend::new(config);

        let output = "COUNTER-SATISFIABLE";
        let result = backend.parse_result(output).expect("parse_result failed");
        assert!(!result);
    }

    /// Closing lines from real runs of Twee 2.4.2.
    #[test]
    fn verdict_real_output() {
        let backend = TweeBackend::new(ProverConfig::default());
        for (output, want) in [
            ("The conjecture is true! Here is a proof.\n\nRESULT: Theorem (the conjecture is true).", Some(true)),
            (
                "Ran out of critical pairs. This means the conjecture is not true.\n\n\
                 RESULT: CounterSatisfiable (the conjecture is false).",
                Some(false),
            ),
            // Two conjectures, one true: Twee proves the first, then gives up.
            (
                "The conjecture is true! Here is a proof.\nRESULT: GaveUp (couldn't solve the problem).",
                Some(false),
            ),
            // Names from the problem are echoed.
            ("  Axiom 1 (THEOREM): f(X) = X.\n  Goal 1 (YES): a = b.", None),
            ("No input files specified! Try --help.", None),
        ] {
            assert_eq!(backend.parse_result(output).ok(), want, "{output}");
        }
    }

    /// Runs the real prover. `None` means the problem must be refused.
    #[tokio::test]
    #[ignore] // Requires twee on PATH
    async fn verdict_live() {
        let backend = TweeBackend::new(ProverConfig {
            executable: PathBuf::from("twee"),
            timeout: 10,
            ..ProverConfig::default()
        });
        for (source, want) in [
            (
                "fof(a,axiom,![X]:f(X)=X).\nfof(g,conjecture,f(a)=a).",
                Some(true),
            ),
            (
                "fof(a,axiom,![X]:f(X)=X).\nfof(g,conjecture,a=b).",
                Some(false),
            ),
            (
                "fof(a,axiom,![X]:f(X)=X).\nfof(g,conjecture,f(a)=a).\nfof(h,conjecture,a=b).",
                None,
            ),
        ] {
            let state = backend.parse_string(source).await.unwrap();
            let got = backend.verify_proof(&state).await;
            assert_eq!(got.as_ref().ok(), want.as_ref(), "{source}: {got:?}");
        }

        // Without a source, every goal has to be proved, not just the first.
        let mut state = ProofState::default();
        state.context.axioms.push("![X]: f(X) = X".to_string());
        for target in ["f(a) = a", "a = b"] {
            state.goals.push(Goal {
                id: target.to_string(),
                target: Term::Const(target.to_string()),
                hypotheses: vec![],
            });
        }
        assert_ne!(backend.verify_proof(&state).await.ok(), Some(true));
        state.goals.pop();
        assert!(backend.verify_proof(&state).await.unwrap());
    }
}
