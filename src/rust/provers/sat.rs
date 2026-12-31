// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath)

//! The SAT solvers MiniSat, CaDiCaL and Kissat.
//!
//! They read a DIMACS CNF file and answer whether its clauses can be satisfied.
//! What that says about a claim is in `dimacs`. CaDiCaL and Kissat read standard
//! input and print `s SATISFIABLE` or `s UNSATISFIABLE`. MiniSat reads a file and
//! writes `SAT` or `UNSAT` to another; the long words go to its standard output.

use anyhow::{anyhow, Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;

use super::{dimacs, process, ProverBackend, ProverConfig, ProverKind};
use crate::core::{ProofState, Tactic, TacticResult};

/// One of the SAT solvers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Solver {
    MiniSat,
    CaDiCaL,
    Kissat,
}

impl Solver {
    fn kind(self) -> ProverKind {
        match self {
            Self::MiniSat => ProverKind::MiniSat,
            Self::CaDiCaL => ProverKind::CaDiCaL,
            Self::Kissat => ProverKind::Kissat,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::MiniSat => "MiniSat",
            Self::CaDiCaL => "CaDiCaL",
            Self::Kissat => "Kissat",
        }
    }

    /// Whether the solver says that the clauses can be satisfied.
    fn satisfiable(self, output: &str) -> Result<bool> {
        let answer = |line: &str| match line.trim() {
            "s SATISFIABLE" => Some(true),
            "s UNSATISFIABLE" => Some(false),
            "SAT" | "SATISFIABLE" if self == Self::MiniSat => Some(true),
            "UNSAT" | "UNSATISFIABLE" if self == Self::MiniSat => Some(false),
            _ => None,
        };
        output
            .lines()
            .find_map(answer)
            .ok_or_else(|| anyhow!("{} gave no answer", self.name()))
    }
}

/// A SAT solver as a prover.
pub struct SatBackend {
    solver: Solver,
    config: ProverConfig,
}

impl SatBackend {
    pub fn new(solver: Solver, config: ProverConfig) -> Self {
        Self { solver, config }
    }

    /// Give the solver a DIMACS file. The output, and the text with the answer.
    async fn run(&self, file: &str) -> Result<(std::process::Output, String)> {
        let (name, limit) = (self.solver.name(), self.config.timeout);
        let mut command = self.config.command(&self.config.executable);
        if self.solver != Solver::MiniSat {
            let output = process::run(name, &mut command, file, limit).await?;
            let text = String::from_utf8_lossy(&output.stdout).into_owned();
            return Ok((output, text));
        }
        let dir = super::sandbox::Scratch::new().context("no temporary directory for MiniSat")?;
        let (input, answer) = (dir.path().join("input.cnf"), dir.path().join("answer"));
        tokio::fs::write(&input, file)
            .await
            .context("cannot write the input of MiniSat")?;
        command.arg(&input).arg(&answer);
        let output = process::run_without_input(name, &mut command, limit).await?;
        let text = match super::bounded_read_proof_file(&answer).await {
            Ok(text) => text,
            Err(_) => String::from_utf8_lossy(&output.stdout).into_owned(),
        };
        Ok((output, text))
    }
}

#[async_trait]
impl ProverBackend for SatBackend {
    fn kind(&self) -> ProverKind {
        self.solver.kind()
    }

    async fn version(&self) -> Result<String> {
        match self.solver {
            // It has no `--version`.
            Solver::MiniSat => {
                process::version_matching(&self.config, &["--help"], "minisat").await
            },
            _ => process::version_line(&self.config, "--version").await,
        }
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .with_context(|| format!("Failed to read DIMACS file: {path:?}"))?;
        self.parse_string(&content).await
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        dimacs::refutation(content)
    }

    async fn apply_tactic(&self, state: &ProofState, tactic: &Tactic) -> Result<TacticResult> {
        Ok(dimacs::apply_tactic(self.solver.name(), state, tactic))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let (output, text) = self.run(&self.export(state).await?).await?;
        let satisfiable = self.solver.satisfiable(&text)?;
        dimacs::verdict(self.solver.name(), satisfiable, &output)
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        let name = self.solver.name();
        let (vars, clauses) = dimacs::negated_claim(name, state)?;
        Ok(dimacs::write(name, vars, &clauses))
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        let name = self.solver.name().to_lowercase();
        let tactics = dimacs::tactics(&name);
        Ok(super::gnn_augment_tactics(&self.config, state, &name, tactics, limit).await)
    }

    /// SAT solvers have no library of theorems.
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

    const ALL: [Solver; 3] = [Solver::MiniSat, Solver::CaDiCaL, Solver::Kissat];

    #[test]
    fn each_solver_answers_in_its_own_words() {
        for solver in ALL {
            assert!(solver.satisfiable("c x\ns SATISFIABLE\nv 1 0\n").unwrap());
            assert!(!solver.satisfiable("s UNSATISFIABLE\n").unwrap());
            assert!(solver.satisfiable("c s UNSATISFIABLE\n").is_err());
            assert!(solver.satisfiable("INDET\n").is_err());
            let short = solver.satisfiable("UNSAT\n");
            assert_eq!(short.is_ok_and(|sat| !sat), solver == Solver::MiniSat);
        }
        // What MiniSat 2.2.1 prints, and what it writes to its file.
        for (text, satisfiable) in [
            ("SATISFIABLE\n", true),
            ("SAT\n-1 2 0\n", true),
            ("UNSATISFIABLE\n", false),
            ("UNSAT\n", false),
        ] {
            assert_eq!(Solver::MiniSat.satisfiable(text).unwrap(), satisfiable);
        }
    }

    #[tokio::test]
    async fn a_file_comes_back_as_it_was() {
        for solver in ALL {
            let backend = SatBackend::new(solver, ProverConfig::default());
            let state = backend.parse_string("p cnf 2 2\n1 2 0\n-1 -2 0\n").await;
            let state = state.unwrap();
            assert_eq!(state.goals.len(), 1);
            assert_eq!(state.metadata["num_vars"], 2);
            let file = backend.export(&state).await.unwrap();
            assert!(file.ends_with("p cnf 2 2\n1 2 0\n-1 -2 0\n"), "{file}");
            assert_eq!(backend.kind().default_executable(), file_name(solver));
        }
    }

    fn file_name(solver: Solver) -> String {
        solver.name().to_lowercase()
    }

    /// A solver that takes its input and answers as the real one does: a status
    /// line, then exit 10 (satisfiable) or 20 (unsatisfiable). Checked against
    /// runs of the real three.
    #[cfg(unix)]
    async fn run_fake(solver: Solver, answer: &str, exit: i32, cnf: &str) -> Result<bool> {
        let dir = tempfile::tempdir().unwrap();
        let executable = dir.path().join("solver");
        crate::provers::test_fixture::write_executable(
            &executable,
            &format!("#!/bin/sh\n[ \"$1\" = --echidna-fixture-ready ] && exit 0\n[ $# -eq 0 ] && cat > /dev/null\necho 's {answer}'\nexit {exit}\n"),
        );
        let config = ProverConfig {
            executable,
            timeout: 10,
            ..Default::default()
        };
        let backend = SatBackend::new(solver, config);
        let state = backend.parse_string(cnf).await?;
        backend.verify_proof(&state).await
    }

    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_comes_from_the_solver_and_its_exit_status() {
        // The clauses negate the claim: with a contradiction it is proved.
        let contradiction = "p cnf 1 2\n1 0\n-1 0\n";
        let open = "p cnf 2 2\n1 2 0\n-1 0\n";
        for solver in ALL {
            let run = |answer, exit, cnf| run_fake(solver, answer, exit, cnf);
            assert!(run("UNSATISFIABLE", 20, contradiction).await.unwrap());
            assert!(!run("SATISFIABLE", 10, open).await.unwrap());
            for (answer, exit) in [
                ("SATISFIABLE", 1),
                ("SATISFIABLE", 20),
                ("UNSATISFIABLE", 0),
                ("UNSATISFIABLE", 10),
            ] {
                assert!(run(answer, exit, open).await.is_err(), "{answer} {exit}");
            }
            // No clause at all is not a solved problem.
            assert!(run("UNSATISFIABLE", 20, "p cnf 0 0\n").await.is_err());
        }
    }
}
