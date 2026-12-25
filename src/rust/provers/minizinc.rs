// SPDX-License-Identifier: MPL-2.0
//! MiniZinc constraint modelling backend
#![allow(dead_code)]
use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;
pub struct MiniZincBackend {
    config: ProverConfig,
}
impl MiniZincBackend {
    pub fn new(config: ProverConfig) -> Self {
        MiniZincBackend { config }
    }
    fn to_input_format(&self, state: &ProofState) -> Result<String> {
        let mut s = String::new();
        if let Some(g) = state.goals.first() {
            s.push_str(&format!(
                "% goal: {}\nconstraint true;\nsolve satisfy;\n",
                g.target
            ));
        }
        Ok(s)
    }
    fn parse_result(&self, output: &str) -> Result<bool> {
        verdict::flatzinc_verdict("MiniZinc", output)
    }
}
#[async_trait]
impl ProverBackend for MiniZincBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::MiniZinc
    }
    async fn version(&self) -> Result<String> {
        let o = super::version_probe::run(&self.config, &["--version"]).await?;
        if !o.status.success() {
            anyhow::bail!("MiniZinc version probe failed: {}", o.status);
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
            "minizinc_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        for line in content.lines() {
            let l = line.trim();
            if !l.is_empty() && !l.starts_with("%") {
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
                target: Term::Const("satisfy".to_string()),
                hypotheses: vec![],
            });
        }
        Ok(state)
    }
    async fn apply_tactic(&self, _: &ProofState, _: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!(
            "MiniZinc: constraint solving, not interactive proving"
        ))
    }
    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let (path, _guard) = verdict::source_file("MiniZinc", state, "minizinc_source", ".mzn")?;
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout + 5),
            Command::new(&self.config.executable)
                .arg("--solver")
                .arg("gecode")
                .arg(path)
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .output(),
        )
        .await
        .context("MiniZinc timed out")?
        .context("Failed to run MiniZinc")?;
        let answer = self.parse_result(&String::from_utf8_lossy(&output.stdout));
        verdict::confirmed("MiniZinc", &output, answer)
    }
    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_input_format(state)
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // MiniZinc is a high-level constraint modelling language. Suggestions
        // are solve annotations and search strategies that guide the underlying
        // solver (Gecode, Chuffed, OR-Tools, etc.).
        let tactics = vec![
            Tactic::Custom {
                prover: "minizinc".to_string(),
                command: "solve".to_string(),
                args: vec!["satisfy".to_string()],
            },
            Tactic::Custom {
                prover: "minizinc".to_string(),
                command: "solve".to_string(),
                args: vec!["minimize objective".to_string()],
            },
            Tactic::Custom {
                prover: "minizinc".to_string(),
                command: "annotation".to_string(),
                args: vec!["int_search(vars, first_fail, indomain_min, complete)".to_string()],
            },
            Tactic::Custom {
                prover: "minizinc".to_string(),
                command: "output".to_string(),
                args: vec!["[ show(vars) ]".to_string()],
            },
            Tactic::Simplify,
        ];
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "minizinc", tactics, limit)
                .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Constraint modelling languages have no theorem libraries.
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
    async fn test_minizinc_export() {
        let b = MiniZincBackend::new(ProverConfig {
            executable: PathBuf::from("minizinc"),
            timeout: 10,
            ..Default::default()
        });
        let mut s = ProofState::default();
        s.goals.push(Goal {
            id: "g".to_string(),
            target: Term::Const("x > 0".to_string()),
            hypotheses: vec![],
        });
        assert!(b.to_input_format(&s).unwrap().contains("constraint"));
    }
    #[tokio::test]
    async fn test_minizinc_parse() {
        let b = MiniZincBackend::new(ProverConfig {
            executable: PathBuf::from("minizinc"),
            timeout: 10,
            ..Default::default()
        });
        let s = b
            .parse_string("var 1..10: x;\nsolve satisfy;")
            .await
            .unwrap();
        assert!(!s.goals.is_empty());
    }
    #[test]
    fn test_minizinc_result() {
        let b = MiniZincBackend::new(ProverConfig {
            executable: PathBuf::from("minizinc"),
            timeout: 10,
            ..Default::default()
        });
        assert!(b.parse_result("----------\nx = 5").unwrap());
        assert!(!b.parse_result("=====UNSATISFIABLE=====").unwrap());
    }

    /// Real MiniZinc 2.8 output for `trace("----------\n", true)` in a model
    /// with no solution.
    #[test]
    fn verdict_ignores_a_traced_separator() {
        let b = MiniZincBackend::new(ProverConfig::default());
        assert!(!b
            .parse_result("----------\n=====UNSATISFIABLE=====\n")
            .unwrap());
        assert!(!b.parse_result("=====UNKNOWN=====\n").unwrap());
        assert!(b.parse_result("satisfied = 3;\n").is_err());
    }

    /// The exporter writes the goal as a comment above `solve satisfy`, which
    /// every solver satisfies, so a state without a model must be refused.
    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_needs_a_model() {
        let dir = tempfile::tempdir().unwrap();
        let executable = dir.path().join("minizinc");
        crate::provers::test_fixture::write_executable(&executable, "#!/bin/sh\necho ----------\n");
        let b = MiniZincBackend::new(ProverConfig {
            executable,
            timeout: 10,
            ..Default::default()
        });
        let mut state = ProofState::default();
        state.goals.push(Goal {
            id: "g".to_string(),
            target: Term::Const("false".to_string()),
            hypotheses: vec![],
        });
        assert!(b.verify_proof(&state).await.is_err());
        let model = b.parse_string("solve satisfy;").await.unwrap();
        assert!(b.verify_proof(&model).await.unwrap());
    }
}
