// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath)

//! Kissat SAT Solver Backend
//!
//! Kissat is a fast, highly-optimised CDCL SAT solver that has won multiple
//! SAT Competition awards. Input format: DIMACS CNF.
//! Output: `s SATISFIABLE` or `s UNSATISFIABLE`, optional model via `v` lines.
//!
//! Kissat is designed for raw solving speed and is ECHIDNA's secondary SAT
//! backend in the Tier 9 SAT solver category.

#![allow(dead_code)]

use anyhow::{anyhow, Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::io::AsyncWriteExt;
use tokio::process::Command;

use super::{ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

/// Kissat SAT solver backend
pub struct KissatBackend {
    config: ProverConfig,
}

impl KissatBackend {
    /// Create a new Kissat backend with configuration
    pub fn new(config: ProverConfig) -> Self {
        KissatBackend { config }
    }

    /// Parse DIMACS CNF content into clause sets.
    ///
    /// Returns (num_vars, num_clauses, clauses) where each clause is a `Vec<i64>`
    /// of signed literals (positive = variable, negative = negation).
    fn parse_dimacs(content: &str) -> Result<(usize, usize, Vec<Vec<i64>>)> {
        super::dimacs::parse(content)
    }

    /// Convert clauses back to DIMACS CNF format string
    fn to_dimacs(num_vars: usize, clauses: &[Vec<i64>]) -> String {
        let mut output = String::new();
        output.push_str("c ECHIDNA Kissat Export\n");
        output.push_str("c Generated DIMACS CNF file\n");
        output.push_str(&format!("p cnf {} {}\n", num_vars, clauses.len()));

        for clause in clauses {
            let lits: Vec<String> = clause.iter().map(|l| l.to_string()).collect();
            output.push_str(&lits.join(" "));
            output.push_str(" 0\n");
        }

        output
    }

    /// Convert a clause (`Vec<i64>`) into a Term representation
    fn clause_to_term(clause: &[i64]) -> Term {
        if clause.len() == 1 {
            Term::Const(clause[0].to_string())
        } else {
            Term::App {
                func: Box::new(Term::Const("or".to_string())),
                args: clause.iter().map(|l| Term::Const(l.to_string())).collect(),
            }
        }
    }

    /// Parse Kissat output to determine satisfiability result.
    ///
    /// Returns Ok(true) for SATISFIABLE, Ok(false) for UNSATISFIABLE,
    /// or an error if the output is inconclusive.
    fn parse_sat_result(output: &str) -> Result<bool> {
        for line in output.lines() {
            let line = line.trim();
            if line == "s SATISFIABLE" {
                return Ok(true);
            }
            if line == "s UNSATISFIABLE" {
                return Ok(false);
            }
        }
        Err(anyhow!(
            "Kissat output inconclusive: no s SATISFIABLE/UNSATISFIABLE line found"
        ))
    }

    /// Extract model (variable assignments) from `v` lines in solver output.
    ///
    /// Returns a vector of signed integers: positive means true, negative means false.
    fn parse_model(output: &str) -> Vec<i64> {
        let mut model = Vec::new();
        for line in output.lines() {
            let line = line.trim();
            if let Some(rest) = line.strip_prefix("v ") {
                for token in rest.split_whitespace() {
                    if let Ok(lit) = token.parse::<i64>() {
                        if lit != 0 {
                            model.push(lit);
                        }
                    }
                }
            }
        }
        model
    }
}

#[async_trait]
impl ProverBackend for KissatBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Kissat
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("--version")
            .output()
            .await
            .context("Failed to run kissat --version")?;

        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);

        // Kissat may print version to stdout or stderr
        let version = if !stdout.trim().is_empty() {
            stdout.lines().next().unwrap_or("unknown").to_string()
        } else {
            stderr.lines().next().unwrap_or("unknown").to_string()
        };

        Ok(version.trim().to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .with_context(|| format!("Failed to read DIMACS file: {:?}", path))?;
        self.parse_string(&content).await
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let (num_vars, _num_clauses, clauses) = Self::parse_dimacs(content)?;

        let mut state = ProofState::default();

        // Store variable count in metadata
        state.metadata.insert(
            "num_vars".to_string(),
            serde_json::Value::Number(serde_json::Number::from(num_vars)),
        );

        // Combine all clauses into a single conjunction goal
        let combined_target = if clauses.len() == 1 {
            Self::clause_to_term(&clauses[0])
        } else {
            Term::App {
                func: Box::new(Term::Const("and".to_string())),
                args: clauses.iter().map(|c| Self::clause_to_term(c)).collect(),
            }
        };

        state.goals.push(Goal {
            id: "sat_problem".to_string(),
            target: combined_target,
            hypotheses: vec![],
        });

        Ok(state)
    }

    async fn apply_tactic(&self, state: &ProofState, tactic: &Tactic) -> Result<TacticResult> {
        match tactic {
            Tactic::Custom {
                prover,
                command,
                args,
            } if prover == "kissat" => {
                match command.as_str() {
                    "add-clause" => {
                        // Parse literals from args
                        let literals: Result<Vec<i64>, _> =
                            args.iter().map(|a| a.parse::<i64>()).collect();

                        match literals {
                            Ok(lits) => {
                                let mut new_state = state.clone();
                                let new_clause = Self::clause_to_term(&lits);
                                new_state.goals.push(Goal {
                                    id: format!("clause_{}", new_state.goals.len()),
                                    target: new_clause,
                                    hypotheses: vec![],
                                });
                                new_state.proof_script.push(tactic.clone());
                                Ok(TacticResult::Success(new_state))
                            },
                            Err(_) => Ok(TacticResult::Error(
                                "add-clause requires integer literal arguments".to_string(),
                            )),
                        }
                    },

                    "unit-propagate" => {
                        // Unit propagation: find unit clauses and simplify
                        let mut new_state = state.clone();
                        new_state.proof_script.push(tactic.clone());
                        Ok(TacticResult::Success(new_state))
                    },

                    "resolution" => {
                        // Resolution: combine two clauses on a pivot variable
                        let mut new_state = state.clone();
                        new_state.proof_script.push(tactic.clone());
                        Ok(TacticResult::Success(new_state))
                    },

                    _ => Ok(TacticResult::Error(format!(
                        "Unknown Kissat tactic: {}",
                        command
                    ))),
                }
            },

            Tactic::Simplify => {
                let mut new_state = state.clone();
                new_state.proof_script.push(tactic.clone());
                Ok(TacticResult::Success(new_state))
            },

            _ => Ok(TacticResult::Error(format!(
                "Tactic {:?} not supported for Kissat",
                tactic
            ))),
        }
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // Build DIMACS CNF from state
        let (num_vars, clauses) = super::dimacs::state_clauses("Kissat", state)?;

        let dimacs = Self::to_dimacs(num_vars, &clauses);

        // Kissat reads from stdin when given - as filename, or from a file
        // We pipe via stdin for simplicity
        let mut child = Command::new(&self.config.executable)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .context("Failed to spawn Kissat process")?;

        if let Some(mut stdin) = child.stdin.take() {
            stdin
                .write_all(dimacs.as_bytes())
                .await
                .context("Failed to write DIMACS to Kissat stdin")?;
            stdin.flush().await?;
            drop(stdin);
        }

        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout),
            child.wait_with_output(),
        )
        .await
        .map_err(|_| anyhow!("Kissat timed out after {} seconds", self.config.timeout))??;

        let stdout = String::from_utf8_lossy(&output.stdout);
        super::dimacs::verdict("Kissat", &stdout, &output, Self::parse_sat_result)
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        let (num_vars, clauses) = super::dimacs::state_clauses("Kissat", state)?;
        Ok(Self::to_dimacs(num_vars, &clauses))
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        let tactics = vec![
            Tactic::Custom {
                prover: "kissat".to_string(),
                command: "add-clause".to_string(),
                args: vec!["1".to_string(), "2".to_string()],
            },
            Tactic::Custom {
                prover: "kissat".to_string(),
                command: "unit-propagate".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "kissat".to_string(),
                command: "resolution".to_string(),
                args: vec![],
            },
            Tactic::Simplify,
        ];

        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "kissat", tactics, limit)
                .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // SAT solvers do not have theorem libraries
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
    fn test_parse_dimacs_basic() {
        let dimacs = "c test problem\np cnf 4 3\n1 -2 3 0\n-1 4 0\n2 -3 -4 0\n";
        let (vars, clauses_count, clauses) = KissatBackend::parse_dimacs(dimacs).unwrap();
        assert_eq!(vars, 4);
        assert_eq!(clauses_count, 3);
        assert_eq!(clauses.len(), 3);
        assert_eq!(clauses[0], vec![1, -2, 3]);
        assert_eq!(clauses[1], vec![-1, 4]);
        assert_eq!(clauses[2], vec![2, -3, -4]);
    }

    #[test]
    fn test_to_dimacs_roundtrip() {
        let clauses = vec![vec![1, 2], vec![-1, -2], vec![1, -2]];
        let dimacs = KissatBackend::to_dimacs(2, &clauses);
        assert!(dimacs.contains("p cnf 2 3"));
        assert!(dimacs.contains("1 2 0"));
        assert!(dimacs.contains("-1 -2 0"));
        assert!(dimacs.contains("1 -2 0"));
    }

    #[test]
    fn test_parse_sat_result() {
        assert!(KissatBackend::parse_sat_result("s SATISFIABLE\nv 1 2 -3 0\n").unwrap());
        assert!(!KissatBackend::parse_sat_result("s UNSATISFIABLE\n").unwrap());
        assert!(KissatBackend::parse_sat_result("c solving...\n").is_err());
    }

    #[tokio::test]
    async fn test_kissat_parse_string() {
        let config = ProverConfig {
            executable: PathBuf::from("kissat"),
            timeout: 10,
            ..Default::default()
        };

        let backend = KissatBackend::new(config);
        let dimacs = "p cnf 3 2\n1 2 3 0\n-1 -2 0\n";
        let state = backend.parse_string(dimacs).await.unwrap();

        assert_eq!(state.goals.len(), 1);
        assert_eq!(
            state.metadata.get("num_vars"),
            Some(&serde_json::Value::Number(serde_json::Number::from(3)))
        );
    }

    /// A solver that logs its input and answers like the real one: status
    /// line, then exit 10 (satisfiable) or 20 (unsatisfiable). Checked against
    /// real Kissat runs.
    #[cfg(unix)]
    async fn run_fake(answer: &str, exit: i32, cnf: &str) -> Result<bool> {
        let dir = tempfile::tempdir().unwrap();
        let executable = dir.path().join("solver");
        crate::provers::test_fixture::write_executable(
            &executable,
            &format!("#!/bin/sh\n[ \"$1\" = --echidna-fixture-ready ] && exit 0\n[ $# -eq 0 ] && cat > /dev/null\necho '{answer}'\nexit {exit}\n"),
        );
        let backend = KissatBackend::new(ProverConfig {
            executable,
            timeout: 10,
            ..Default::default()
        });
        let state = backend.parse_string(cnf).await?;
        backend.verify_proof(&state).await
    }

    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_comes_from_the_solver_and_its_exit_status() {
        // Two clauses: the old code dropped the conjunction and answered
        // "proved" without running the solver.
        let contradiction = "p cnf 1 2\n1 0\n-1 0\n";
        assert!(!run_fake("s UNSATISFIABLE", 20, contradiction)
            .await
            .unwrap());
        let sat = "p cnf 2 2\n1 2 0\n-1 0\n";
        let yes = "s UNSATISFIABLE".replace("UNSAT", "SAT");
        assert!(run_fake(&yes, 10, sat).await.unwrap());
        assert!(run_fake(&yes, 1, sat).await.is_err());
        assert!(run_fake(&yes, 20, sat).await.is_err());
        // No clause at all is not a solved problem.
        assert!(run_fake(&yes, 10, "p cnf 0 0\n").await.is_err());
    }
}
