// SPDX-License-Identifier: MPL-2.0
//! SCIP mixed-integer nonlinear programming backend
#![allow(dead_code)]
use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;
pub struct SCIPBackend {
    config: ProverConfig,
}
impl SCIPBackend {
    pub fn new(config: ProverConfig) -> Self {
        SCIPBackend { config }
    }
    fn to_input_format(&self, state: &ProofState) -> Result<String> {
        let mut s = String::new();
        if let Some(g) = state.goals.first() {
            s.push_str(&format!("/* goal: {} */\n", g.target));
        }
        Ok(s)
    }
    /// Proved when SCIP's status line says it found an optimum, which shows
    /// that the constraints have a solution. SCIP reads a file it cannot make
    /// sense of as an empty problem and "solves" it, so a problem without
    /// variables is an error.
    fn parse_result(&self, output: &str) -> Result<bool> {
        if output
            .lines()
            .any(|l| l.starts_with("original problem has 0 variables"))
        {
            return Err(anyhow::anyhow!("SCIP read an empty problem"));
        }
        let statuses: Vec<&str> = output
            .lines()
            .filter_map(|l| l.strip_prefix("SCIP Status")?.trim().strip_prefix(':'))
            .map(str::trim)
            .collect();
        if statuses.is_empty() {
            return Err(anyhow::anyhow!(
                "SCIP inconclusive: {}",
                verdict::excerpt(output)
            ));
        }
        Ok(statuses
            .iter()
            .all(|s| *s == "problem is solved [optimal solution found]"))
    }
}
#[async_trait]
impl ProverBackend for SCIPBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::SCIP
    }
    async fn version(&self) -> Result<String> {
        let o = Command::new(&self.config.executable)
            .arg("--version")
            .output()
            .await?;
        Ok(String::from_utf8_lossy(&o.stdout)
            .lines()
            .next()
            .unwrap_or("unknown")
            .to_string())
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
            "scip_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        for line in content.lines() {
            let l = line.trim();
            if !l.is_empty() && !l.starts_with("\\") {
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
        Err(anyhow::anyhow!("SCIP: not an interactive prover"))
    }
    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let (path, _guard) = verdict::source_file("SCIP", state, "scip_source", ".lp")?;
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout + 5),
            Command::new(&self.config.executable)
                .arg("-f")
                .arg(path)
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .output(),
        )
        .await
        .context("SCIP timed out")?
        .context("Failed to run SCIP")?;
        let answer = self.parse_result(&String::from_utf8_lossy(&output.stdout));
        verdict::confirmed("SCIP", &output, answer)
    }
    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_input_format(state)
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // SCIP is a mixed-integer programming / constraint solver.
        // Suggestions are parameter settings and solving strategy hints.
        let tactics = vec![
            Tactic::Simplify,
            Tactic::Custom {
                prover: "scip".to_string(),
                command: "set".to_string(),
                args: vec!["limits/time 60".to_string()],
            },
            Tactic::Custom {
                prover: "scip".to_string(),
                command: "set".to_string(),
                args: vec!["presolving/maxrounds 10".to_string()],
            },
            Tactic::Custom {
                prover: "scip".to_string(),
                command: "set".to_string(),
                args: vec!["separating/maxroundsroot 5".to_string()],
            },
            Tactic::Custom {
                prover: "scip".to_string(),
                command: "optimize".to_string(),
                args: vec![],
            },
        ];
        Ok(crate::provers::gnn_augment_tactics(&self.config, state, "scip", tactics, limit).await)
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Constraint/optimisation solvers have no theorem libraries.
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
    async fn test_scip_export() {
        let b = SCIPBackend::new(ProverConfig {
            executable: PathBuf::from("scip"),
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
    async fn test_scip_parse() {
        let b = SCIPBackend::new(ProverConfig {
            executable: PathBuf::from("scip"),
            timeout: 10,
            ..Default::default()
        });
        let s = b.parse_string("minimize x").await.unwrap();
        assert!(!s.goals.is_empty());
    }
    #[test]
    fn test_scip_result() {
        let b = SCIPBackend::new(ProverConfig {
            executable: PathBuf::from("scip"),
            timeout: 10,
            ..Default::default()
        });
        assert!(b
            .parse_result("SCIP Status        : problem is solved [optimal solution found]")
            .unwrap());
        assert!(!b
            .parse_result("SCIP Status        : problem is solved [infeasible]")
            .unwrap());
    }

    /// Lines from real SCIP 9 runs, except the time limit, which is from the
    /// SCIP sources.
    #[test]
    fn verdict_is_the_status_line() {
        let b = SCIPBackend::new(ProverConfig::default());
        let run = |vars: u8, status: &str| {
            format!(
                "original problem has {vars} variables (0 bin, 0 int, 0 impl, 1 cont) and 1 constraints\n\
                 feasible solution found by trivial heuristic after 0.0 seconds\n\n\
                 SCIP Status        : {status}\n"
            )
        };
        let solved = "problem is solved [optimal solution found]";
        assert!(b.parse_result(&run(1, solved)).unwrap());
        for status in [
            "problem is solved [infeasible]",
            "problem is solved [unbounded]",
            "solving was interrupted [time limit reached]",
        ] {
            assert!(!b.parse_result(&run(1, status)).unwrap(), "{status}");
        }
        // What SCIP prints for a file holding just the word `bad`.
        assert!(b.parse_result(&run(0, solved)).is_err());
        assert!(b
            .parse_result("[reader_lp.c:2432] ERROR: cannot open file <optimal.lp> for reading\n")
            .is_err());
    }
}
