// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath)

//! Prover9 Backend
//!
//! Prover9 is an automated theorem prover for first-order and equational
//! logic. It uses superposition, resolution, and paramodulation.
//! Pairs with Mace4 for counter-example generation.
//!
//! Input format: Prover9 `.p9` clause notation files.
//! Executable: `prover9` with `-f` flag.

#![allow(dead_code)]

use anyhow::Context;
use anyhow::Result;
use async_trait::async_trait;
use std::path::PathBuf;
use tokio::process::Command;

use super::{tptp_output, verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

/// Prover9 ATP backend
pub struct Prover9Backend {
    /// Backend configuration (executable path, timeout, etc.)
    config: ProverConfig,
}

impl Prover9Backend {
    /// Create a new Prover9 backend with the given configuration
    pub fn new(config: ProverConfig) -> Self {
        Prover9Backend { config }
    }

    /// Parse Prover9 output to determine success or failure
    ///
    /// Proved on a line that is exactly "THEOREM PROVED", unless the run also failed.
    fn parse_result(&self, output: &str) -> Result<bool> {
        Ok(verdict::has_line(output, "THEOREM PROVED")
            && !verdict::has_line(output, "SEARCH FAILED")
            && !output.contains("Fatal error"))
    }
}

/// Refuse a Prover9 input that does not state exactly one goal.
///
/// The Prover9 manual ("Goals and Denials", version 2009-11A) says of several
/// formulas in `formulas(goals)`: "The answer: disjunction: if any goal is
/// proved, the proof is reported". With no goal, a proof shows only that the
/// assumptions contradict each other.
fn one_goal(input: &str) -> Result<()> {
    // Drop comments (`%` to the end of the line), quoted strings and spaces.
    let mut code = String::with_capacity(input.len());
    let mut chars = input.chars();
    while let Some(c) = chars.next() {
        match c {
            '%' => {
                let _ = chars.by_ref().find(|&d| d == '\n');
            },
            '"' => {
                let _ = chars.by_ref().find(|&d| d == '"');
                code.push('q');
            },
            _ if c.is_whitespace() => {},
            _ => code.push(c),
        }
    }
    let mut goals = 0;
    for list in ["formulas(goals).", "clauses(goals)."] {
        for part in code.split(list).skip(1) {
            let formulas = part.split("end_of_list.").next().unwrap_or(part);
            goals += formulas.matches('.').count();
        }
    }
    if goals != 1 {
        anyhow::bail!(
            "Prover9: the input states {goals} goals; exactly one is needed, because Prover9 \
             reports a proof as soon as any one goal holds"
        );
    }
    Ok(())
}

#[async_trait]
impl ProverBackend for Prover9Backend {
    fn kind(&self) -> ProverKind {
        ProverKind::Prover9
    }

    async fn version(&self) -> Result<String> {
        // Prover9 does not have a standard --version flag; extract from help
        let output = Command::new(&self.config.executable)
            .arg("--help")
            .output()
            .await;

        match output {
            Ok(out) => {
                let stderr = String::from_utf8_lossy(&out.stderr);
                if !stderr.is_empty() {
                    let first_line = stderr.lines().next().unwrap_or("unknown");
                    Ok(first_line.to_string())
                } else {
                    Ok("Prover9 (version unknown)".to_string())
                }
            },
            Err(_) => Ok("Prover9 (version unknown)".to_string()),
        }
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path).await?;
        self.parse_string(&content).await
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut state = ProofState {
            goals: vec![Goal {
                id: "prover9-file".to_string(),
                target: Term::Const(content.to_string()),
                hypotheses: vec![],
            }],
            ..ProofState::default()
        };
        state.metadata.insert(
            "prover9_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        Ok(state)
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Ok(TacticResult::Error(
            "Tactic application not supported for Prover9".to_string(),
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let source = verdict::required_source("Prover9", state, "prover9_source")?;
        one_goal(source)?;
        let file = tempfile::Builder::new()
            .prefix("echidna_prover9_")
            .suffix(".p9")
            .tempfile()
            .context("Prover9: creating the problem file")?;
        tokio::fs::write(file.path(), source)
            .await
            .context("Prover9: writing the problem file")?;
        let output = tptp_output::run(
            "Prover9",
            Command::new(&self.config.executable)
                .arg("-f")
                .arg(file.path()),
            "",
            self.config.timeout + 5,
        )
        .await?;
        tptp_output::settle("Prover9", &output, |out| self.parse_result(out))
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
        // Prover9 is a first-order ATP (resolution + paramodulation).
        // Suggestions are weight-function and strategy flags passed to the binary.
        let tactics = vec![
            Tactic::Custom {
                prover: "prover9".to_string(),
                command: "set".to_string(),
                args: vec!["auto".to_string()],
            },
            Tactic::Custom {
                prover: "prover9".to_string(),
                command: "set".to_string(),
                args: vec!["paramodulation".to_string()],
            },
            Tactic::Custom {
                prover: "prover9".to_string(),
                command: "set".to_string(),
                args: vec!["back_subsumption".to_string()],
            },
            Tactic::Custom {
                prover: "prover9".to_string(),
                command: "assign".to_string(),
                args: vec!["max_seconds 60".to_string()],
            },
            Tactic::Simplify,
        ];
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "prover9", tactics, limit)
                .await,
        )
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
    fn test_prover9_backend_creation() {
        let config = ProverConfig::default();
        let backend = Prover9Backend::new(config);
        assert_eq!(backend.kind(), ProverKind::Prover9);
    }

    #[test]
    fn test_parse_result_success() {
        let config = ProverConfig::default();
        let backend = Prover9Backend::new(config);
        let output = "THEOREM PROVED\n";
        assert!(backend.parse_result(output).unwrap());
    }

    #[test]
    fn test_parse_result_failure() {
        let config = ProverConfig::default();
        let backend = Prover9Backend::new(config);
        let output = "SEARCH FAILED\n";
        assert!(!backend.parse_result(output).unwrap());
    }

    #[test]
    fn verdict_whole_line() {
        let backend = Prover9Backend::new(ProverConfig::default());
        for (output, want) in [
            // The Prover9 manual, 2009-11A.
            ("THEOREM PROVED\n\nExiting with 1 proof.", Some(true)),
            ("SEARCH FAILED\n\nExiting with failure.", Some(false)),
            ("p # label(\"THEOREM PROVED\").", Some(false)),
        ] {
            assert_eq!(backend.parse_result(output).ok(), want, "{output}");
        }
    }

    #[test]
    fn verdict_needs_exactly_one_goal() {
        for (goals, ok) in [
            ("q.", true),
            ("", false),
            ("q. r.", false),
            ("q # label(\"%\"). r.", false),
            ("q. % r.\n", true),
        ] {
            let input = format!("formulas(assumptions).\np.\nend_of_list.\nformulas(goals).\n{goals}\nend_of_list.\n");
            assert_eq!(one_goal(&input).is_ok(), ok, "{goals}");
        }
    }
}
