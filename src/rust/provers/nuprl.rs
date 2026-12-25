// SPDX-License-Identifier: MPL-2.0
//! Nuprl constructive type theory backend
#![allow(dead_code)]
use super::{ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::io::AsyncWriteExt;
use tokio::process::Command;
pub struct NuprlBackend {
    config: ProverConfig,
}
impl NuprlBackend {
    pub fn new(config: ProverConfig) -> Self {
        NuprlBackend { config }
    }
    fn to_input_format(&self, state: &ProofState) -> Result<String> {
        let mut s = String::new();
        if let Some(g) = state.goals.first() {
            s.push_str(&format!("(* goal: {} *)\n", g.target));
        }
        Ok(s)
    }
    fn parse_result(&self, output: &str) -> Result<bool> {
        // Nuprl documents no batch verdict, so only a line that is nothing
        // but the verdict counts, and any reported error outweighs it.
        let l = output.to_lowercase();
        if l.contains("error") {
            Ok(false)
        } else if l
            .lines()
            .any(|line| matches!(line.trim().trim_end_matches('.'), "proved" | "qed"))
        {
            Ok(true)
        } else {
            Err(anyhow::anyhow!("Nuprl inconclusive"))
        }
    }
}
#[async_trait]
impl ProverBackend for NuprlBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Nuprl
    }
    async fn version(&self) -> Result<String> {
        Ok("nuprl".to_string())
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
            "nuprl_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        for line in content.lines() {
            let l = line.trim();
            if !l.is_empty() && !l.starts_with("(*") {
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
                target: Term::Const("True".to_string()),
                hypotheses: vec![],
            });
        }
        Ok(state)
    }
    async fn apply_tactic(&self, _: &ProofState, _: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!("Nuprl: use refinement tactics"))
    }
    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
            let output = tokio::time::timeout(
                tokio::time::Duration::from_secs(self.config.timeout + 5),
                Command::new(&self.config.executable)
                    .arg(path)
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped())
                    .output(),
            )
            .await
            .context("Nuprl timed out")??;
            super::verdict::require_success("Nuprl", &output)?;
            return self.parse_result(&format!(
                "{}\n{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        let input = super::verdict::required_source("Nuprl", state, "nuprl_source")?;
        let mut child = Command::new(&self.config.executable)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .context("Failed to spawn Nuprl")?;
        if let Some(mut stdin) = child.stdin.take() {
            stdin.write_all(input.as_bytes()).await?;
            drop(stdin);
        }
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout + 5),
            child.wait_with_output(),
        )
        .await
        .context("Nuprl timed out")??;
        super::verdict::require_success("Nuprl", &output)?;
        self.parse_result(&format!(
            "{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ))
    }
    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_input_format(state)
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // Nuprl is a constructive type-theory proof assistant (Martin-Löf TT
        // extended with type refinements). Its canonical tactic steps follow.
        let tactics = vec![
            Tactic::Custom {
                prover: "nuprl".to_string(),
                command: "intro".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "nuprl".to_string(),
                command: "elim".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "nuprl".to_string(),
                command: "auto".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "nuprl".to_string(),
                command: "decision".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "nuprl".to_string(),
                command: "reduce".to_string(),
                args: vec![],
            },
            Tactic::Reflexivity,
            Tactic::Assumption,
            Tactic::Simplify,
        ];
        Ok(crate::provers::gnn_augment_tactics(&self.config, state, "nuprl", tactics, limit).await)
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Nuprl library search requires a running Nuprl session;
        // return empty as fallback until the batch-query bridge is wired.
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
    async fn test_nuprl_export() {
        let b = NuprlBackend::new(ProverConfig {
            executable: PathBuf::from("nuprl"),
            timeout: 10,
            ..Default::default()
        });
        let mut s = ProofState::default();
        s.goals.push(Goal {
            id: "g".to_string(),
            target: Term::Const("True".to_string()),
            hypotheses: vec![],
        });
        assert!(b.to_input_format(&s).unwrap().contains("goal"));
    }
    #[tokio::test]
    async fn test_nuprl_parse() {
        let b = NuprlBackend::new(ProverConfig {
            executable: PathBuf::from("nuprl"),
            timeout: 10,
            ..Default::default()
        });
        let s = b.parse_string("True").await.unwrap();
        assert!(!s.goals.is_empty());
    }
    #[test]
    fn test_nuprl_result() {
        let b = NuprlBackend::new(ProverConfig {
            executable: PathBuf::from("nuprl"),
            timeout: 10,
            ..Default::default()
        });
        assert!(b.parse_result("proved").unwrap());
    }
    /// `(source, output, exit status, proved)`. Nuprl documents no batch
    /// output; these rows pin the rule, not a real run.
    const VERDICT_RUNS: &[(&str, &str, i32, bool)] = &[
        ("THM t", "Proved\n", 0, true),
        ("THM t", "not proved\n", 0, false),
        ("THM proved_lemma", "proved_lemma: incomplete\n", 0, false),
        ("THM t", "error: no rule\nQED\n", 0, false),
        ("THM t", "Proved\n", 1, false),
        ("", "Proved\n", 0, false),
    ];

    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_end_to_end() {
        let dir = tempfile::tempdir().unwrap();
        for (i, (source, stdout, exit, want)) in VERDICT_RUNS.iter().enumerate() {
            let text = dir.path().join(format!("{i}.out"));
            std::fs::write(&text, stdout).unwrap();
            let exe = dir.path().join(format!("prover-{i}"));
            super::super::test_fixture::write_executable(
                &exe,
                &format!(
                    "#!/bin/sh\ncat >/dev/null\ncat '{}'\nexit {exit}\n",
                    text.display()
                ),
            );
            let backend = NuprlBackend::new(ProverConfig {
                executable: exe,
                timeout: 10,
                ..ProverConfig::default()
            });
            let state = backend.parse_string(source).await.unwrap();
            let got = backend.verify_proof(&state).await.unwrap_or(false);
            assert_eq!(
                got, *want,
                "source {source:?}, output {stdout:?}, exit {exit}"
            );
        }
        // A state without source states no obligation.
        let backend = NuprlBackend::new(ProverConfig::default());
        assert!(!backend
            .verify_proof(&ProofState::default())
            .await
            .unwrap_or(false));
    }
}
