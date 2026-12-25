// SPDX-License-Identifier: MPL-2.0
//! OR-Tools constraint and optimization solver backend
#![allow(dead_code)]
use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;
pub struct ORToolsBackend {
    config: ProverConfig,
}
impl ORToolsBackend {
    pub fn new(config: ProverConfig) -> Self {
        ORToolsBackend { config }
    }
    fn to_input_format(&self, state: &ProofState) -> Result<String> {
        let mut s = String::new();
        if let Some(g) = state.goals.first() {
            s.push_str(&format!("// goal: {}\n", g.target));
        }
        Ok(s)
    }
    /// Proved when the solver's status line says it has a solution. Knows the
    /// `Status : MPSOLVER_...` line of `solve`, the `status: ...` line of
    /// `solve` and `sat_runner`, and the FlatZinc markers of `fzn-cp-sat`.
    fn parse_result(&self, output: &str) -> Result<bool> {
        let statuses: Vec<&str> = output
            .lines()
            .filter_map(|l| l.split_once(':'))
            .filter(|(key, _)| key.trim().eq_ignore_ascii_case("status"))
            .map(|(_, status)| status.trim())
            .collect();
        if statuses.is_empty() {
            return verdict::flatzinc_verdict("OR-Tools", output);
        }
        Ok(statuses.iter().all(|s| {
            matches!(
                *s,
                "OPTIMAL" | "FEASIBLE" | "MPSOLVER_OPTIMAL" | "MPSOLVER_FEASIBLE"
            )
        }))
    }
}
#[async_trait]
impl ProverBackend for ORToolsBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::ORTools
    }
    async fn version(&self) -> Result<String> {
        Ok("or-tools".to_string())
    }
    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path).await?;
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
            "ortools_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        for line in content.lines() {
            let l = line.trim();
            if !l.is_empty() && !l.starts_with("//") {
                state.goals.push(Goal {
                    id: format!("goal_{}", state.goals.len()),
                    target: Term::Const(l.to_string()),
                    hypotheses: vec![],
                });
            }
        }
        if state.goals.is_empty() {
            state.goals.push(Goal {
                id: "goal_0".to_string(),
                target: Term::Const("feasible".to_string()),
                hypotheses: vec![],
            });
        }
        Ok(state)
    }
    async fn apply_tactic(&self, _: &ProofState, _: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!(
            "OR-Tools: optimization solver, not interactive"
        ))
    }
    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let (path, _guard) = verdict::source_file("OR-Tools", state, "ortools_source", ".fzn")?;
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout + 5),
            Command::new(&self.config.executable)
                .arg(path)
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .output(),
        )
        .await
        .context("OR-Tools timed out")?
        .context("Failed to run OR-Tools")?;
        let answer = self.parse_result(&String::from_utf8_lossy(&output.stdout));
        verdict::confirmed("OR-Tools", &output, answer)
    }
    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_input_format(state)
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // OR-Tools is Google's combinatorial optimisation suite (CP-SAT, LP, routing).
        // Suggestions are solver-selection and search-strategy hints.
        let tactics = vec![
            Tactic::Simplify,
            Tactic::Custom {
                prover: "ortools".to_string(),
                command: "solver".to_string(),
                args: vec!["CP-SAT".to_string()],
            },
            Tactic::Custom {
                prover: "ortools".to_string(),
                command: "set-parameter".to_string(),
                args: vec!["num_search_workers:8".to_string()],
            },
            Tactic::Custom {
                prover: "ortools".to_string(),
                command: "set-parameter".to_string(),
                args: vec!["max_time_in_seconds:60.0".to_string()],
            },
            Tactic::Custom {
                prover: "ortools".to_string(),
                command: "hint".to_string(),
                args: vec![],
            },
        ];
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "ortools", tactics, limit)
                .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Combinatorial-optimisation solvers have no theorem libraries.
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
    #[tokio::test]
    async fn test_ortools_export() {
        let b = ORToolsBackend::new(ProverConfig {
            executable: PathBuf::from("ortools_solve"),
            timeout: 10,
            ..Default::default()
        });
        let mut s = ProofState::default();
        s.goals.push(Goal {
            id: "g".to_string(),
            target: Term::Const("minimize".to_string()),
            hypotheses: vec![],
        });
        assert!(b.to_input_format(&s).unwrap().contains("goal"));
    }
    #[tokio::test]
    async fn test_ortools_parse() {
        let b = ORToolsBackend::new(ProverConfig {
            executable: PathBuf::from("ortools_solve"),
            timeout: 10,
            ..Default::default()
        });
        let s = b.parse_string("minimize x").await.unwrap();
        assert!(!s.goals.is_empty());
    }
    #[test]
    fn test_ortools_result() {
        let b = ORToolsBackend::new(ProverConfig {
            executable: PathBuf::from("ortools_solve"),
            timeout: 10,
            ..Default::default()
        });
        assert!(b.parse_result("status: OPTIMAL").unwrap());
        assert!(!b.parse_result("status: INFEASIBLE").unwrap());
    }

    /// Lines from real OR-Tools 9.11 `solve`, `sat_runner` and `fzn-cp-sat`
    /// runs; `MPSOLVER_NOT_SOLVED` is from its sources.
    #[test]
    fn verdict_is_the_status_line() {
        let b = ORToolsBackend::new(ProverConfig::default());
        for (proved, output) in [
            (
                Some(true),
                "status: OPTIMAL\nobjective: 5\n\nStatus      : MPSOLVER_OPTIMAL\n",
            ),
            (Some(true), "x = 2;\n\n----------\n==========\n"),
            (Some(false), "status: INFEASIBLE\n"),
            (
                Some(false),
                "status: PRIMAL_INFEASIBLE\n\nStatus      : MPSOLVER_INFEASIBLE\n",
            ),
            (Some(false), "Status      : MPSOLVER_NOT_SOLVED\n"),
            (Some(false), "=====UNSATISFIABLE=====\n"),
            (None, "no solution yet\n"),
            (None, "Reading optimal.mps\n"),
        ] {
            assert_eq!(b.parse_result(output).ok(), proved, "{output}");
        }
    }
}
