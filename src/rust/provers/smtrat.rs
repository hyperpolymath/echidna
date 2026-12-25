// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath)

//! SMT-RAT Backend
//!
//! SMT-RAT is a nonlinear arithmetic SMT solver from RWTH Aachen.
//! Supports QF_NIA, QF_NRA, QF_LRA, and hybrid logics with
//! cylindrical algebraic decomposition.
//!
//! Input format: SMT-LIB2 `.smt2` files (nonlinear arithmetic).
//! Executable: `smtrat` with SMT-LIB2 input.

#![allow(dead_code)]

use anyhow::Context;
use anyhow::Result;
use async_trait::async_trait;
use std::path::PathBuf;
use tokio::process::Command;

use super::{tptp_output, verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

/// SMT-RAT nonlinear arithmetic SMT solver backend
pub struct SmtRatBackend {
    /// Backend configuration (executable path, timeout, etc.)
    config: ProverConfig,
}

impl SmtRatBackend {
    /// Create a new SMT-RAT backend with the given configuration
    pub fn new(config: ProverConfig) -> Self {
        SmtRatBackend { config }
    }

    /// Parse SMT-RAT output to determine success or failure
    ///
    /// Proved when every answer is "unsat"; an error line or no answer is an error.
    fn parse_result(&self, output: &str) -> Result<bool> {
        verdict::smtlib_verdict("SMT-RAT", "", output)
    }
}

#[async_trait]
impl ProverBackend for SmtRatBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::SmtRat
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("--version")
            .output()
            .await
            .context("Failed to get SMT-RAT version")?;

        Ok(String::from_utf8_lossy(&output.stdout).to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path).await?;
        self.parse_string(&content).await
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut state = ProofState {
            goals: vec![Goal {
                id: "smtrat-file".to_string(),
                target: Term::Const(content.to_string()),
                hypotheses: vec![],
            }],
            ..ProofState::default()
        };
        state.metadata.insert(
            "smtrat_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        Ok(state)
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Ok(TacticResult::Error(
            "Tactic application not supported for SMT-RAT".to_string(),
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let source = verdict::required_source("SMT-RAT", state, "smtrat_source")?;

        let file = tempfile::Builder::new()
            .prefix("echidna_smtrat_")
            .suffix(".smt2")
            .tempfile()
            .context("SMT-RAT: creating the problem file")?;
        tokio::fs::write(file.path(), source)
            .await
            .context("SMT-RAT: writing the problem file")?;
        let output = tptp_output::run(
            "SMT-RAT",
            Command::new(&self.config.executable).arg(file.path()),
            "",
            self.config.timeout + 5,
        )
        .await?;
        tptp_output::settle("SMT-RAT", &output, |out| {
            verdict::smtlib_verdict("SMT-RAT", source, out)
        })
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
        // SMT-RAT is a modular SMT solver framework. Suggestions are module
        // and strategy hints that shape which theory solvers are activated.
        let tactics = vec![
            Tactic::Simplify,
            Tactic::Custom {
                prover: "smtrat".to_string(),
                command: "set-logic".to_string(),
                args: vec!["QF_NRA".to_string()],
            },
            Tactic::Custom {
                prover: "smtrat".to_string(),
                command: "strategy".to_string(),
                args: vec!["NLSAT".to_string()],
            },
            Tactic::Custom {
                prover: "smtrat".to_string(),
                command: "strategy".to_string(),
                args: vec!["Simplex".to_string()],
            },
            Tactic::Custom {
                prover: "smtrat".to_string(),
                command: "set-option".to_string(),
                args: vec![":print-model true".to_string()],
            },
        ];
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "smtrat", tactics, limit)
                .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // SMT solvers do not maintain searchable theorem libraries.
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
    fn test_smtrat_backend_creation() {
        let config = ProverConfig::default();
        let backend = SmtRatBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::SmtRat);
    }

    #[test]
    fn test_parse_result_unsat() {
        let config = ProverConfig::default();
        let backend = SmtRatBackend::new(config);
        let output = "unsat\n";
        assert!(backend.parse_result(output).unwrap());
    }

    #[test]
    fn test_parse_result_sat() {
        let config = ProverConfig::default();
        let backend = SmtRatBackend::new(config);
        let output = "sat\n";
        assert!(!backend.parse_result(output).unwrap());
    }

    #[test]
    fn verdict_every_answer_counts() {
        let backend = SmtRatBackend::new(ProverConfig::default());
        for (output, want) in [
            ("unsat\nsat", Some(false)),
            ("unknown", Some(false)),
            // What OpenSMT 2.7.0 prints for `(assert (not zz))(assert false)`.
            ("(error \"Unknown symbol `zz '\")\n\nunsat", None),
            ("", None),
        ] {
            assert_eq!(backend.parse_result(output).ok(), want, "{output}");
        }
    }
}
