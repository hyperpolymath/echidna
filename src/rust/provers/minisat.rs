// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath)

//! MiniSat Classic DPLL SAT Solver Backend
//!
//! MiniSat is a minimalistic, open-source SAT solver based on the DPLL
//! algorithm with conflict-driven clause learning (CDCL). It is widely
//! used as a reference implementation and embedded SAT engine.
//!
//! Input format: DIMACS CNF (`p cnf <vars> <clauses>`, clause lines ending with 0).
//! Output: `SATISFIABLE` or `UNSATISFIABLE`, optional model on a second line.
//!
//! MiniSat is ECHIDNA's lightweight SAT backend in the Tier 9 SAT solver
//! category, suitable for smaller instances and rapid prototyping.

#![allow(dead_code)]

use super::process::{version_limit, OutputWithin};
use anyhow::{anyhow, Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

use super::{ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

/// MiniSat DPLL/CDCL SAT solver backend
pub struct MiniSatBackend {
    config: ProverConfig,
}

impl MiniSatBackend {
    /// Create a new MiniSat backend with configuration
    pub fn new(config: ProverConfig) -> Self {
        MiniSatBackend { config }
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
        output.push_str("c ECHIDNA MiniSat Export\n");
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

    /// Parse MiniSat output to determine satisfiability result.
    ///
    /// MiniSat outputs "SATISFIABLE" or "UNSATISFIABLE" (without "s " prefix,
    /// unlike CaDiCaL/Kissat). Returns Ok(true) for SAT, Ok(false) for UNSAT.
    fn parse_sat_result(output: &str) -> Result<bool> {
        for line in output.lines() {
            let line = line.trim();
            if matches!(line, "SAT" | "SATISFIABLE" | "s SATISFIABLE") {
                return Ok(true);
            }
            if matches!(line, "UNSAT" | "UNSATISFIABLE" | "s UNSATISFIABLE") {
                return Ok(false);
            }
        }
        Err(anyhow!(
            "MiniSat output inconclusive: no SATISFIABLE/UNSATISFIABLE line found"
        ))
    }

    /// Extract model (variable assignments) from MiniSat output.
    ///
    /// MiniSat outputs the model on the line following "SATISFIABLE",
    /// or via `v` lines. Returns signed integers (positive=true, negative=false).
    fn parse_model(output: &str) -> Vec<i64> {
        let mut model = Vec::new();
        let mut found_sat = false;

        for line in output.lines() {
            let line = line.trim();

            // MiniSat: model follows SATISFIABLE on the next line
            if line == "SATISFIABLE" || line == "s SATISFIABLE" {
                found_sat = true;
                continue;
            }

            // Parse model line (either v-prefixed or bare assignments)
            if found_sat || line.starts_with("v ") {
                let data = if let Some(rest) = line.strip_prefix("v ") {
                    rest
                } else {
                    line
                };
                for token in data.split_whitespace() {
                    if let Ok(lit) = token.parse::<i64>() {
                        if lit != 0 {
                            model.push(lit);
                        }
                    }
                }
                if found_sat && !line.starts_with("v ") {
                    found_sat = false; // Only parse one line after SATISFIABLE
                }
            }
        }
        model
    }
}

#[async_trait]
impl ProverBackend for MiniSatBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::MiniSat
    }

    async fn version(&self) -> Result<String> {
        // MiniSat prints version when invoked with --help or no arguments
        let output = Command::new(&self.config.executable)
            .arg("--help")
            .output_within(version_limit(self.config.timeout))
            .await
            .context("Failed to run minisat --help")?;

        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);

        let combined = format!("{}\n{}", stdout, stderr);
        let version = combined
            .lines()
            .find(|l| l.contains("MiniSat") || l.contains("minisat") || l.contains("version"))
            .unwrap_or("unknown")
            .to_string();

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
            } if prover == "minisat" => match command.as_str() {
                "add-clause" => {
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
                    let mut new_state = state.clone();
                    new_state.proof_script.push(tactic.clone());
                    Ok(TacticResult::Success(new_state))
                },

                "resolution" => {
                    let mut new_state = state.clone();
                    new_state.proof_script.push(tactic.clone());
                    Ok(TacticResult::Success(new_state))
                },

                _ => Ok(TacticResult::Error(format!(
                    "Unknown MiniSat tactic: {}",
                    command
                ))),
            },

            Tactic::Simplify => {
                let mut new_state = state.clone();
                new_state.proof_script.push(tactic.clone());
                Ok(TacticResult::Success(new_state))
            },

            _ => Ok(TacticResult::Error(format!(
                "Tactic {:?} not supported for MiniSat",
                tactic
            ))),
        }
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // Build DIMACS CNF from state
        let (num_vars, clauses) = super::dimacs::state_clauses("MiniSat", state)?;

        let dimacs = Self::to_dimacs(num_vars, &clauses);

        // Write to temporary file (MiniSat typically takes file arguments)
        let tmp_dir =
            tempfile::tempdir().context("Failed to create temporary directory for MiniSat")?;
        let input_file = tmp_dir.path().join("input.cnf");
        let output_file = tmp_dir.path().join("output.txt");

        tokio::fs::write(&input_file, &dimacs)
            .await
            .context("Failed to write temporary DIMACS file")?;

        // Run MiniSat: minisat <input> <output>
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout),
            Command::new(&self.config.executable)
                .arg(&input_file)
                .arg(&output_file)
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .kill_on_drop(true)
                .output(),
        )
        .await
        .map_err(|_| anyhow!("MiniSat timed out after {} seconds", self.config.timeout))?
        .context("Failed to spawn MiniSat process")?;

        // MiniSat writes result to stdout and optionally to the output file
        let stdout = String::from_utf8_lossy(&output.stdout);

        // Try output file first, then stdout
        let result_text =
            if let Ok(file_content) = super::bounded_read_proof_file(&output_file).await {
                file_content
            } else {
                stdout.to_string()
            };

        super::dimacs::verdict("MiniSat", &result_text, &output, Self::parse_sat_result)
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        let (num_vars, clauses) = super::dimacs::state_clauses("MiniSat", state)?;
        Ok(Self::to_dimacs(num_vars, &clauses))
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        let tactics = vec![
            Tactic::Custom {
                prover: "minisat".to_string(),
                command: "add-clause".to_string(),
                args: vec!["1".to_string(), "2".to_string()],
            },
            Tactic::Custom {
                prover: "minisat".to_string(),
                command: "unit-propagate".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "minisat".to_string(),
                command: "resolution".to_string(),
                args: vec![],
            },
            Tactic::Simplify,
        ];

        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "minisat", tactics, limit)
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
        let dimacs = "c test\np cnf 3 2\n1 -3 0\n2 3 0\n";
        let (vars, clauses_count, clauses) = MiniSatBackend::parse_dimacs(dimacs).unwrap();
        assert_eq!(vars, 3);
        assert_eq!(clauses_count, 2);
        assert_eq!(clauses.len(), 2);
        assert_eq!(clauses[0], vec![1, -3]);
        assert_eq!(clauses[1], vec![2, 3]);
    }

    #[test]
    fn test_to_dimacs_roundtrip() {
        let clauses = vec![vec![1, -2, 3], vec![-1, 2]];
        let dimacs = MiniSatBackend::to_dimacs(3, &clauses);
        assert!(dimacs.contains("p cnf 3 2"));
        assert!(dimacs.contains("1 -2 3 0"));
        assert!(dimacs.contains("-1 2 0"));
    }

    #[test]
    fn test_parse_sat_result() {
        assert!(MiniSatBackend::parse_sat_result("SATISFIABLE\n1 -2 3 0\n").unwrap());
        assert!(!MiniSatBackend::parse_sat_result("UNSATISFIABLE\n").unwrap());
        assert!(MiniSatBackend::parse_sat_result("c solving...\n").is_err());
    }

    /// The result file of a real MiniSat 2.2.1 run says `SAT` or `UNSAT`;
    /// only its standard output uses the long words.
    #[test]
    fn verdict_reads_the_result_file() {
        assert!(MiniSatBackend::parse_sat_result("SAT\n-1 2 0\n").unwrap());
        assert!(!MiniSatBackend::parse_sat_result("UNSAT\n").unwrap());
        assert!(MiniSatBackend::parse_sat_result("INDET\n").is_err());
    }

    #[test]
    fn test_parse_model() {
        let output = "SATISFIABLE\n1 -2 3 0\n";
        let model = MiniSatBackend::parse_model(output);
        assert_eq!(model, vec![1, -2, 3]);
    }

    #[tokio::test]
    async fn test_minisat_parse_string() {
        let config = ProverConfig {
            executable: PathBuf::from("minisat"),
            timeout: 10,
            ..Default::default()
        };

        let backend = MiniSatBackend::new(config);
        let dimacs = "p cnf 2 2\n1 2 0\n-1 -2 0\n";
        let state = backend.parse_string(dimacs).await.unwrap();

        assert_eq!(state.goals.len(), 1);
        assert_eq!(
            state.metadata.get("num_vars"),
            Some(&serde_json::Value::Number(serde_json::Number::from(2)))
        );
    }

    /// A solver that logs its input and answers like the real one: status
    /// line, then exit 10 (satisfiable) or 20 (unsatisfiable). Checked against
    /// real MiniSat runs.
    #[cfg(unix)]
    async fn run_fake(answer: &str, exit: i32, cnf: &str) -> Result<bool> {
        let dir = tempfile::tempdir().unwrap();
        let executable = dir.path().join("solver");
        crate::provers::test_fixture::write_executable(
            &executable,
            &format!("#!/bin/sh\n[ \"$1\" = --echidna-fixture-ready ] && exit 0\n[ $# -eq 0 ] && cat > /dev/null\necho '{answer}'\nexit {exit}\n"),
        );
        let backend = MiniSatBackend::new(ProverConfig {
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
        assert!(!run_fake("UNSATISFIABLE", 20, contradiction).await.unwrap());
        let sat = "p cnf 2 2\n1 2 0\n-1 0\n";
        let yes = "UNSATISFIABLE".replace("UNSAT", "SAT");
        assert!(run_fake(&yes, 10, sat).await.unwrap());
        assert!(run_fake(&yes, 1, sat).await.is_err());
        assert!(run_fake(&yes, 20, sat).await.is_err());
        // No clause at all is not a solved problem.
        assert!(run_fake(&yes, 10, "p cnf 0 0\n").await.is_err());
    }
}
