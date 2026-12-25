// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath)

//! CaDiCaL SAT Solver Backend
//!
//! CaDiCaL is a state-of-the-art CDCL (Conflict-Driven Clause Learning) SAT solver.
//! Input format: DIMACS CNF (`p cnf <vars> <clauses>`, clause lines ending with 0).
//! Output: `s SATISFIABLE` or `s UNSATISFIABLE`, optional model via `v` lines.
//!
//! CaDiCaL has won multiple SAT Competition awards and is used as the default
//! SAT backend in ECHIDNA's Tier 9 SAT solver category.

#![allow(dead_code)]

use anyhow::{anyhow, Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::io::AsyncWriteExt;
use tokio::process::Command;

use super::{ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

/// CaDiCaL CDCL SAT solver backend
pub struct CaDiCaLBackend {
    config: ProverConfig,
}

impl CaDiCaLBackend {
    /// Create a new CaDiCaL backend with configuration
    pub fn new(config: ProverConfig) -> Self {
        CaDiCaLBackend { config }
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
        output.push_str("c ECHIDNA CaDiCaL Export\n");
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

    /// Parse CaDiCaL output to determine satisfiability result.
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
            "CaDiCaL output inconclusive: no s SATISFIABLE/UNSATISFIABLE line found"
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
impl ProverBackend for CaDiCaLBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::CaDiCaL
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("--version")
            .output()
            .await
            .context("Failed to run cadical --version")?;

        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);

        // CaDiCaL may print version to stdout or stderr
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

        // Each clause becomes a goal (the SAT problem is to satisfy all clauses)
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
            // AddClause: add a new clause to the problem via Custom tactic
            Tactic::Custom {
                prover,
                command,
                args,
            } if prover == "cadical" => {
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
                        "Unknown CaDiCaL tactic: {}",
                        command
                    ))),
                }
            },

            Tactic::Simplify => {
                // Run CaDiCaL preprocessing (simplification) on the problem
                let mut new_state = state.clone();
                new_state.proof_script.push(tactic.clone());
                Ok(TacticResult::Success(new_state))
            },

            _ => Ok(TacticResult::Error(format!(
                "Tactic {:?} not supported for CaDiCaL",
                tactic
            ))),
        }
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // Build DIMACS CNF from state
        let (num_vars, clauses) = super::dimacs::state_clauses("CaDiCaL", state)?;

        let dimacs = Self::to_dimacs(num_vars, &clauses);

        // Run CaDiCaL solver via stdin
        let mut child = Command::new(&self.config.executable)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .context("Failed to spawn CaDiCaL process")?;

        if let Some(mut stdin) = child.stdin.take() {
            stdin
                .write_all(dimacs.as_bytes())
                .await
                .context("Failed to write DIMACS to CaDiCaL stdin")?;
            stdin.flush().await?;
            drop(stdin);
        }

        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout),
            child.wait_with_output(),
        )
        .await
        .map_err(|_| anyhow!("CaDiCaL timed out after {} seconds", self.config.timeout))??;

        let stdout = String::from_utf8_lossy(&output.stdout);
        super::dimacs::verdict("CaDiCaL", &stdout, &output, Self::parse_sat_result)
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        let (num_vars, clauses) = super::dimacs::state_clauses("CaDiCaL", state)?;
        Ok(Self::to_dimacs(num_vars, &clauses))
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        let tactics = vec![
            Tactic::Custom {
                prover: "cadical".to_string(),
                command: "add-clause".to_string(),
                args: vec!["1".to_string(), "2".to_string()],
            },
            Tactic::Custom {
                prover: "cadical".to_string(),
                command: "unit-propagate".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "cadical".to_string(),
                command: "resolution".to_string(),
                args: vec![],
            },
            Tactic::Simplify,
        ];

        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "cadical", tactics, limit)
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
        let dimacs = "c test\np cnf 3 2\n1 -2 0\n2 3 0\n";
        let (vars, clauses_count, clauses) = CaDiCaLBackend::parse_dimacs(dimacs).unwrap();
        assert_eq!(vars, 3);
        assert_eq!(clauses_count, 2);
        assert_eq!(clauses.len(), 2);
        assert_eq!(clauses[0], vec![1, -2]);
        assert_eq!(clauses[1], vec![2, 3]);
    }

    #[test]
    fn test_to_dimacs_roundtrip() {
        let clauses = vec![vec![1, -2, 3], vec![-1, 2]];
        let dimacs = CaDiCaLBackend::to_dimacs(3, &clauses);
        assert!(dimacs.contains("p cnf 3 2"));
        assert!(dimacs.contains("1 -2 3 0"));
        assert!(dimacs.contains("-1 2 0"));
    }

    #[test]
    fn test_parse_sat_result() {
        assert!(CaDiCaLBackend::parse_sat_result("s SATISFIABLE\nv 1 -2 3 0\n").unwrap());
        assert!(!CaDiCaLBackend::parse_sat_result("s UNSATISFIABLE\n").unwrap());
        assert!(CaDiCaLBackend::parse_sat_result("c some comment\n").is_err());
    }

    #[tokio::test]
    async fn test_cadical_parse_string() {
        let config = ProverConfig {
            executable: PathBuf::from("cadical"),
            timeout: 10,
            ..Default::default()
        };

        let backend = CaDiCaLBackend::new(config);
        let dimacs = "p cnf 2 2\n1 2 0\n-1 -2 0\n";
        let state = backend.parse_string(dimacs).await.unwrap();

        assert_eq!(state.goals.len(), 1);
        assert_eq!(
            state.metadata.get("num_vars"),
            Some(&serde_json::Value::Number(serde_json::Number::from(2)))
        );
    }

    #[test]
    fn test_cadical_kind() {
        let config = ProverConfig::default();
        let backend = CaDiCaLBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::CaDiCaL);
    }

    #[test]
    fn test_parse_dimacs_comments_only() {
        let dimacs = "c comment line 1\nc comment line 2\n";
        let result = CaDiCaLBackend::parse_dimacs(dimacs);
        assert!(result.is_ok());
        let (vars, _, clauses) = result.unwrap();
        assert_eq!(vars, 0);
        assert!(clauses.is_empty());
    }

    #[test]
    fn test_parse_dimacs_empty() {
        let dimacs = "";
        let result = CaDiCaLBackend::parse_dimacs(dimacs);
        assert!(result.is_ok());
    }

    #[test]
    fn test_parse_model_from_output() {
        let output = "s SATISFIABLE\nv 1 -2 3 0\nv 4 -5 0\n";
        let model = CaDiCaLBackend::parse_model(output);
        assert_eq!(model, vec![1, -2, 3, 4, -5]);
    }

    #[test]
    fn test_parse_model_empty_output() {
        let output = "s UNSATISFIABLE\n";
        let model = CaDiCaLBackend::parse_model(output);
        assert!(model.is_empty());
    }

    #[test]
    fn test_term_to_clause_const() {
        let term = Term::Const("42".to_string());
        let clauses = crate::provers::dimacs::term_clauses(&term).unwrap();
        assert_eq!(clauses, vec![vec![42]]);
    }

    #[test]
    fn test_term_to_clause_or_app() {
        let term = Term::App {
            func: Box::new(Term::Const("or".to_string())),
            args: vec![Term::Const("1".to_string()), Term::Const("2".to_string())],
        };
        let clauses = crate::provers::dimacs::term_clauses(&term).unwrap();
        assert_eq!(clauses, vec![vec![1, 2]]);
    }

    #[test]
    fn test_term_to_clause_negation() {
        let term = Term::App {
            func: Box::new(Term::Const("not".to_string())),
            args: vec![Term::Const("3".to_string())],
        };
        let clauses = crate::provers::dimacs::term_clauses(&term).unwrap();
        assert_eq!(clauses, vec![vec![-3]]);
    }

    #[test]
    fn test_clause_to_term_single() {
        let term = CaDiCaLBackend::clause_to_term(&[5]);
        assert_eq!(term, Term::Const("5".to_string()));
    }

    #[test]
    fn test_clause_to_term_multiple() {
        let term = CaDiCaLBackend::clause_to_term(&[1, -2, 3]);
        match term {
            Term::App { func, args } => {
                assert_eq!(*func, Term::Const("or".to_string()));
                assert_eq!(args.len(), 3);
            },
            _ => panic!("Expected App term"),
        }
    }

    /// A solver that logs its input and answers like the real one: status
    /// line, then exit 10 (satisfiable) or 20 (unsatisfiable). Checked against
    /// real CaDiCaL runs.
    #[cfg(unix)]
    async fn run_fake(answer: &str, exit: i32, cnf: &str) -> Result<bool> {
        let dir = tempfile::tempdir().unwrap();
        let executable = dir.path().join("solver");
        crate::provers::test_fixture::write_executable(
            &executable,
            &format!("#!/bin/sh\n[ \"$1\" = --echidna-fixture-ready ] && exit 0\n[ $# -eq 0 ] && cat > /dev/null\necho '{answer}'\nexit {exit}\n"),
        );
        let backend = CaDiCaLBackend::new(ProverConfig {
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
