// SPDX-License-Identifier: MPL-2.0
//! Why3 multi-prover orchestration backend
#![allow(dead_code)]
use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

pub struct Why3Backend {
    config: ProverConfig,
}
impl Why3Backend {
    pub fn new(config: ProverConfig) -> Self {
        Why3Backend { config }
    }
    fn to_input_format(&self, state: &ProofState) -> Result<String> {
        if state.goals.is_empty() {
            return Err(anyhow::anyhow!("Why3: the proof state has no goal"));
        }
        let mut s = String::from("module Export\n");
        for (i, ax) in state.context.axioms.iter().enumerate() {
            s.push_str(&format!("  axiom ax_{} : {}\n", i, ax));
        }
        // Why3 checks every goal of a module on its own, so all of them can be
        // stated; `parse_result` then wants each one valid.
        for (i, g) in state.goals.iter().enumerate() {
            s.push_str(&format!("  goal g_{} : ", i));
            for h in &g.hypotheses {
                s.push_str(&format!("({}) -> ", h.ty));
            }
            s.push_str(&format!("({})\n", g.target));
        }
        s.push_str("end\n");
        Ok(s)
    }
    /// Proved when Why3 printed `Prover result is: Valid` for every goal.
    /// `why3 prove` prints one `Prover result is:` line per goal; a file with
    /// no goal prints none, which is an error here.
    fn parse_result(&self, output: &str) -> Result<bool> {
        let results: Vec<&str> = output
            .lines()
            .filter_map(|l| l.trim().strip_prefix("Prover result is: "))
            .collect();
        if results.is_empty() {
            return Err(anyhow::anyhow!(
                "Why3 inconclusive: {}",
                verdict::excerpt(output)
            ));
        }
        Ok(results
            .iter()
            .all(|r| *r == "Valid" || r.starts_with("Valid (")))
    }
}
#[async_trait]
impl ProverBackend for Why3Backend {
    fn kind(&self) -> ProverKind {
        ProverKind::Why3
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
            "why3_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        for line in content.lines() {
            let l = line.trim();
            if l.is_empty() || l.starts_with("(*") {
                continue;
            }
            if l.starts_with("goal ") {
                state.goals.push(Goal {
                    id: format!("goal_{}", state.goals.len()),
                    target: Term::Const(l.to_string()),
                    hypotheses: vec![],
                });
            } else if l.starts_with("axiom ") {
                state.context.axioms.push(l.to_string());
            }
        }
        if state.goals.is_empty() {
            state.goals.push(Goal {
                id: "goal_0".to_string(),
                target: Term::Const("true".to_string()),
                hypotheses: vec![],
            });
        }
        Ok(state)
    }
    async fn apply_tactic(&self, _: &ProofState, _: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!("Why3: use built-in transformations"))
    }
    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // A state built without a source is stated through the exporter.
        let mut state = state.clone();
        if !state.metadata.contains_key("why3_source") {
            let export = self.to_input_format(&state)?;
            state.metadata.insert("why3_source".into(), export.into());
        }
        let (path, _guard) = verdict::source_file("Why3", &state, "why3_source", ".mlw")?;
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout + 5),
            Command::new(&self.config.executable)
                .arg("prove")
                .arg("-P")
                .arg("z3")
                .arg(path)
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .output(),
        )
        .await
        .context("Why3 timed out")?
        .context("Failed to run Why3")?;
        let answer = self.parse_result(&String::from_utf8_lossy(&output.stdout));
        verdict::confirmed("Why3", &output, answer)
    }
    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_input_format(state)
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // Why3 is a deductive verification platform that dispatches goals to
        // multiple provers. Suggestions are prover-dispatch and transformation hints.
        let tactics = vec![
            Tactic::Custom {
                prover: "why3".to_string(),
                command: "auto".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "why3".to_string(),
                command: "split_vc".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "why3".to_string(),
                command: "inline_goal".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "why3".to_string(),
                command: "introduce_premises".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "why3".to_string(),
                command: "prover".to_string(),
                args: vec!["Z3".to_string()],
            },
            Tactic::Simplify,
        ];
        Ok(crate::provers::gnn_augment_tactics(&self.config, state, "why3", tactics, limit).await)
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Why3 delegates to external provers; no native theorem-search interface.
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
    async fn test_why3_export() {
        let b = Why3Backend::new(ProverConfig {
            executable: PathBuf::from("why3"),
            timeout: 10,
            ..Default::default()
        });
        let mut s = ProofState::default();
        s.goals.push(Goal {
            id: "g".to_string(),
            target: Term::Const("true".to_string()),
            hypotheses: vec![],
        });
        assert!(b.to_input_format(&s).unwrap().contains("module Export"));
    }
    #[tokio::test]
    async fn test_why3_parse() {
        let b = Why3Backend::new(ProverConfig {
            executable: PathBuf::from("why3"),
            timeout: 10,
            ..Default::default()
        });
        let s = b.parse_string("goal g : true").await.unwrap();
        assert!(!s.goals.is_empty());
    }
    #[test]
    fn test_why3_result() {
        let b = Why3Backend::new(ProverConfig {
            executable: PathBuf::from("why3"),
            timeout: 10,
            ..Default::default()
        });
        assert!(b
            .parse_result("Prover result is: Valid (0.02s, 18 steps).")
            .unwrap());
        assert!(!b
            .parse_result("Prover result is: Unknown (sat) (0.01s, 81 steps).")
            .unwrap());
    }

    /// Output of real Why3 1.6.0 runs with Z3.
    #[test]
    fn verdict_needs_every_goal_valid() {
        let b = Why3Backend::new(ProverConfig::default());
        let goal = |name: &str, result: &str| {
            format!("File \"t.why\", line 3, characters 12-35:\nGoal {name}.\nProver result is: {result}\n\n")
        };
        let valid = goal("g1", "Valid (0.02s, 18 steps).");
        assert!(b.parse_result(&valid).unwrap());
        assert!(!b
            .parse_result(&goal("proved_valid", "Unknown (sat) (0.01s, 81 steps)."))
            .unwrap());
        for refuted in [
            "Invalid (0.01s).",
            "Timeout (5.00s).",
            "Unknown (sat) (0.01s).",
        ] {
            let both = format!("{valid}{}", goal("g2", refuted));
            assert!(!b.parse_result(&both).unwrap(), "{refuted}");
        }
        // A file with no goal, and a name that looks like a verdict.
        assert!(b.parse_result("").is_err());
        assert!(b.parse_result("Goal proved_valid.\n").is_err());
    }

    /// A state built without a source states every goal, not just the first.
    #[test]
    fn verdict_export_states_every_goal() {
        let b = Why3Backend::new(ProverConfig::default());
        let mut state = ProofState::default();
        assert!(b.to_input_format(&state).is_err());
        for target in ["true", "false"] {
            state.goals.push(Goal {
                id: target.to_string(),
                target: Term::Const(target.to_string()),
                hypotheses: vec![],
            });
        }
        let module = b.to_input_format(&state).unwrap();
        assert!(module.contains("goal g_0 : (true)"), "{module}");
        assert!(module.contains("goal g_1 : (false)"), "{module}");
    }
}
