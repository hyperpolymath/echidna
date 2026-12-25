// SPDX-License-Identifier: MPL-2.0
//! GLPK linear programming (LP/MIP) backend
#![allow(dead_code)]
use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;
pub struct GLPKBackend {
    config: ProverConfig,
}
impl GLPKBackend {
    pub fn new(config: ProverConfig) -> Self {
        GLPKBackend { config }
    }
    fn to_input_format(&self, state: &ProofState) -> Result<String> {
        let mut s = String::new();
        if let Some(g) = state.goals.first() {
            s.push_str(&format!("/* goal: {} */\n", g.target));
        }
        Ok(s)
    }
    /// Proved when `glpsol` found an optimum, which shows that the constraints
    /// have a solution. `PROBLEM HAS NO PRIMAL FEASIBLE SOLUTION` and an
    /// unfinished or unbounded run are not proofs. For an integer problem the
    /// optimum of the LP relaxation says nothing, so only the integer line
    /// counts there.
    fn parse_result(&self, output: &str) -> Result<bool> {
        let line_starts = |prefix| output.lines().any(|l| l.trim().starts_with(prefix));
        if line_starts("PROBLEM HAS NO ") || line_starts("LP HAS NO ") {
            return Ok(false);
        }
        let solved = if line_starts("GLPK Integer Optimizer") {
            verdict::has_line(output, "INTEGER OPTIMAL SOLUTION FOUND")
                || verdict::has_line(output, "INTEGER OPTIMAL SOLUTION FOUND BY MIP PREPROCESSOR")
        } else {
            verdict::has_line(output, "OPTIMAL LP SOLUTION FOUND")
                || verdict::has_line(output, "OPTIMAL SOLUTION FOUND BY LP PREPROCESSOR")
        };
        if solved {
            Ok(true)
        } else {
            Err(anyhow::anyhow!(
                "GLPK inconclusive: {}",
                verdict::excerpt(output)
            ))
        }
    }
}
#[async_trait]
impl ProverBackend for GLPKBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::GLPK
    }
    async fn version(&self) -> Result<String> {
        let o = super::version_probe::run(&self.config, &["--version"]).await?;
        if !o.status.success() {
            anyhow::bail!("GLPK version probe failed: {}", o.status);
        }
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
            "glpk_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        for line in content.lines() {
            let l = line.trim();
            if !l.is_empty() && !l.starts_with("/*") {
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
        Err(anyhow::anyhow!("GLPK: not an interactive prover"))
    }
    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let (path, _guard) = verdict::source_file("GLPK", state, "glpk_source", ".lp")?;
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout + 5),
            Command::new(&self.config.executable)
                .arg("--lp")
                .arg(path)
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .output(),
        )
        .await
        .context("GLPK timed out")?
        .context("Failed to run GLPK")?;
        let answer = self.parse_result(&String::from_utf8_lossy(&output.stdout));
        verdict::confirmed("GLPK", &output, answer)
    }
    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_input_format(state)
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // GLPK is a linear programming solver. Suggestions are parameter
        // and method hints that guide the simplex / interior-point algorithm.
        let tactics = vec![
            Tactic::Simplify,
            Tactic::Custom {
                prover: "glpk".to_string(),
                command: "method".to_string(),
                args: vec!["simplex".to_string()],
            },
            Tactic::Custom {
                prover: "glpk".to_string(),
                command: "method".to_string(),
                args: vec!["interior-point".to_string()],
            },
            Tactic::Custom {
                prover: "glpk".to_string(),
                command: "set-option".to_string(),
                args: vec!["--mipgap 0.01".to_string()],
            },
            Tactic::Custom {
                prover: "glpk".to_string(),
                command: "set-option".to_string(),
                args: vec!["--tmlim 60".to_string()],
            },
        ];
        Ok(crate::provers::gnn_augment_tactics(&self.config, state, "glpk", tactics, limit).await)
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Linear programming solvers have no theorem libraries.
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
    async fn test_glpk_export() {
        let b = GLPKBackend::new(ProverConfig {
            executable: PathBuf::from("glpsol"),
            timeout: 10,
            ..Default::default()
        });
        let mut s = ProofState::default();
        s.goals.push(Goal {
            id: "g".to_string(),
            target: Term::Const("min x".to_string()),
            hypotheses: vec![],
        });
        assert!(b.to_input_format(&s).unwrap().contains("goal"));
    }
    #[tokio::test]
    async fn test_glpk_parse() {
        let b = GLPKBackend::new(ProverConfig {
            executable: PathBuf::from("glpsol"),
            timeout: 10,
            ..Default::default()
        });
        let s = b.parse_string("min: x;").await.unwrap();
        assert!(!s.goals.is_empty());
    }
    #[test]
    fn test_glpk_result() {
        let b = GLPKBackend::new(ProverConfig {
            executable: PathBuf::from("glpsol"),
            timeout: 10,
            ..Default::default()
        });
        assert!(b
            .parse_result("OPTIMAL SOLUTION FOUND BY LP PREPROCESSOR")
            .unwrap());
        assert!(!b
            .parse_result("PROBLEM HAS NO PRIMAL FEASIBLE SOLUTION")
            .unwrap());
    }

    /// Lines from real `glpsol` 5.0 runs, except the interior and simplex
    /// variants, which are from the GLPK sources.
    #[test]
    fn verdict_is_the_status_line() {
        let b = GLPKBackend::new(ProverConfig::default());
        for (proved, output) in [
            (Some(true), "OPTIMAL SOLUTION FOUND BY LP PREPROCESSOR\n"),
            (Some(true), "OPTIMAL LP SOLUTION FOUND\n"),
            (
                Some(true),
                "GLPK Integer Optimizer 5.0\nOPTIMAL LP SOLUTION FOUND\nINTEGER OPTIMAL SOLUTION FOUND\n",
            ),
            (Some(false), "PROBLEM HAS NO PRIMAL FEASIBLE SOLUTION\n"),
            (Some(false), "PROBLEM HAS NO DUAL FEASIBLE SOLUTION\n"),
            (Some(false), "LP HAS NO PRIMAL FEASIBLE SOLUTION\n"),
            (
                Some(false),
                "GLPK Integer Optimizer 5.0\nOPTIMAL LP SOLUTION FOUND\nPROBLEM HAS NO INTEGER FEASIBLE SOLUTION\n",
            ),
            // The relaxation has an optimum; the integer problem is open.
            (None, "GLPK Integer Optimizer 5.0\nOPTIMAL LP SOLUTION FOUND\nTIME LIMIT EXCEEDED; SEARCH TERMINATED\n"),
            // The input path is echoed.
            (None, "Reading problem data from '/tmp/OPTIMAL LP SOLUTION FOUND'...\n"),
            (None, ""),
        ] {
            assert_eq!(b.parse_result(output).ok(), proved, "{output}");
        }
    }

    /// The exporter can only write the goal as a comment, so a state without
    /// a source has nothing `glpsol` could decide.
    #[tokio::test]
    async fn verdict_needs_a_model() {
        let b = GLPKBackend::new(ProverConfig {
            executable: PathBuf::from("true"),
            timeout: 10,
            ..Default::default()
        });
        let blank = b.parse_string(" \n").await.unwrap();
        assert!(b.verify_proof(&blank).await.is_err());
    }
}
