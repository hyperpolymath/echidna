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

use super::{ProverBackend, ProverConfig, ProverKind};
use crate::core::{ProofState, Tactic, TacticResult, Term};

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
        super::dimacs::write("Kissat", num_vars, clauses)
    }

    /// Convert a clause (`Vec<i64>`) into a Term representation
    fn clause_to_term(clause: &[i64]) -> Term {
        super::dimacs::clause_term(clause)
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

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .with_context(|| format!("Failed to read DIMACS file: {:?}", path))?;
        self.parse_string(&content).await
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        super::dimacs::refutation(content)
    }

    async fn apply_tactic(&self, state: &ProofState, tactic: &Tactic) -> Result<TacticResult> {
        Ok(super::dimacs::apply_tactic("Kissat", state, tactic))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // Build DIMACS CNF from state
        let (num_vars, clauses) = super::dimacs::negated_claim("Kissat", state)?;

        let dimacs = Self::to_dimacs(num_vars, &clauses);

        // Kissat reads from stdin when given - as filename, or from a file
        // We pipe via stdin for simplicity
        super::dimacs::solve("Kissat", &self.config, &dimacs, Self::parse_sat_result).await
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        let (num_vars, clauses) = super::dimacs::negated_claim("Kissat", state)?;
        Ok(Self::to_dimacs(num_vars, &clauses))
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        let tactics = super::dimacs::tactics("kissat");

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
        // The clauses negate the claim: with a contradiction it is proved.
        let contradiction = "p cnf 1 2\n1 0\n-1 0\n";
        assert!(run_fake("s UNSATISFIABLE", 20, contradiction)
            .await
            .unwrap());
        let sat = "p cnf 2 2\n1 2 0\n-1 0\n";
        let yes = "s UNSATISFIABLE".replace("UNSAT", "SAT");
        assert!(!run_fake(&yes, 10, sat).await.unwrap());
        assert!(run_fake(&yes, 1, sat).await.is_err());
        assert!(run_fake(&yes, 20, sat).await.is_err());
        // No clause at all is not a solved problem.
        assert!(run_fake(&yes, 10, "p cnf 0 0\n").await.is_err());
    }
}
