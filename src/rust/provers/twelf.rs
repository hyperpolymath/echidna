// SPDX-License-Identifier: MPL-2.0
//! Twelf logical framework (LF) backend for metatheory verification
#![allow(dead_code)]
use super::{ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::io::AsyncWriteExt;
use tokio::process::Command;
pub struct TwelfBackend {
    config: ProverConfig,
}
impl TwelfBackend {
    pub fn new(config: ProverConfig) -> Self {
        TwelfBackend { config }
    }
    fn to_input_format(&self, state: &ProofState) -> Result<String> {
        let mut s = String::new();
        if let Some(g) = state.goals.first() {
            s.push_str(&format!("%% goal: {}\n", g.target));
        }
        Ok(s)
    }
    /// The server answers its start-up and then each command with a line
    /// `%% OK %%` or `%% ABORT %%`, start-up included (Twelf source,
    /// `src/server/server.sml`). The start-up answer says nothing about the
    /// signature, so loading it must add a second `%% OK %%`.
    fn parse_result(&self, output: &str) -> Result<bool> {
        if super::verdict::has_line(output, "%% ABORT %%") {
            return Ok(false);
        }
        let ok = output.lines().filter(|l| l.trim() == "%% OK %%").count();
        if ok >= 2 {
            Ok(true)
        } else {
            Err(anyhow::anyhow!(
                "Twelf inconclusive: {}",
                super::verdict::excerpt(output)
            ))
        }
    }
}
#[async_trait]
impl ProverBackend for TwelfBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Twelf
    }
    async fn version(&self) -> Result<String> {
        Ok("twelf".to_string())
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
            "twelf_source".to_string(),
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
                target: Term::Const("type".to_string()),
                hypotheses: vec![],
            });
        }
        Ok(state)
    }
    async fn apply_tactic(&self, _: &ProofState, _: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!("Twelf: use LF declarations"))
    }
    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // `twelf-server` ignores its arguments and reads commands, not a
        // signature, from standard input: give it a file and `loadFile`.
        let dir = tempfile::Builder::new()
            .prefix("echidna-twelf-")
            .tempdir()
            .context("Twelf: tempdir")?;
        let path = match state.metadata.get("source_path").and_then(|v| v.as_str()) {
            Some(path) => std::path::absolute(path).context("Twelf: source path")?,
            None => {
                let source = super::verdict::required_source("Twelf", state, "twelf_source")?;
                let path = dir.path().join("check.elf");
                tokio::fs::write(&path, source)
                    .await
                    .context("Twelf: writing input")?;
                path
            },
        };
        let path = path.to_string_lossy();
        if path.contains('\n') {
            return Err(anyhow::anyhow!("Twelf: the source path has a line break"));
        }
        let mut child = Command::new(&self.config.executable)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .kill_on_drop(true)
            .spawn()
            .context("Failed to spawn Twelf")?;
        if let Some(mut stdin) = child.stdin.take() {
            stdin
                .write_all(format!("loadFile {path}\nOS.exit\n").as_bytes())
                .await?;
        }
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout + 5),
            child.wait_with_output(),
        )
        .await
        .context("Twelf timed out")??;
        super::verdict::require_success("Twelf", &output)?;
        self.parse_result(&super::verdict::combined(&output))
    }
    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_input_format(state)
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // Twelf is a meta-logical framework (LF) used primarily for
        // mechanising programming-language metatheory. Proofs are
        // totality/coverage declarations; these are the key constructs.
        let tactics = vec![
            Tactic::Custom {
                prover: "twelf".to_string(),
                command: "%total".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "twelf".to_string(),
                command: "%worlds".to_string(),
                args: vec!["()".to_string()],
            },
            Tactic::Custom {
                prover: "twelf".to_string(),
                command: "%reduces".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "twelf".to_string(),
                command: "%theorem".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "twelf".to_string(),
                command: "%prove".to_string(),
                args: vec!["5 _ _".to_string()],
            },
        ];
        Ok(crate::provers::gnn_augment_tactics(&self.config, state, "twelf", tactics, limit).await)
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Twelf has no built-in theorem-search interface.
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
    async fn test_twelf_export() {
        let b = TwelfBackend::new(ProverConfig {
            executable: PathBuf::from("twelf-server"),
            timeout: 10,
            ..Default::default()
        });
        let mut s = ProofState::default();
        s.goals.push(Goal {
            id: "g".to_string(),
            target: Term::Const("type".to_string()),
            hypotheses: vec![],
        });
        assert!(b.to_input_format(&s).unwrap().contains("goal"));
    }
    #[tokio::test]
    async fn test_twelf_parse() {
        let b = TwelfBackend::new(ProverConfig {
            executable: PathBuf::from("twelf-server"),
            timeout: 10,
            ..Default::default()
        });
        let s = b.parse_string("nat : type.").await.unwrap();
        assert!(!s.goals.is_empty());
    }
    #[test]
    fn test_twelf_result() {
        let b = TwelfBackend::new(ProverConfig {
            executable: PathBuf::from("twelf-server"),
            timeout: 10,
            ..Default::default()
        });
        assert!(b
            .parse_result("Twelf 1.7.1\n%% OK %%\n[Opening file x.elf]\n%% OK %%\n")
            .unwrap());
    }
    /// `(source, output, exit status, proved)`; the server answers come from
    /// Twelf's `server.sml`, not a real run. The first `OK` is the one for
    /// start-up.
    const VERDICT_RUNS: &[(&str, &str, i32, bool)] = &[
        (
            "nat : type.",
            "Twelf 1.7.1\n%% OK %%\n[Opening file x]\nnat : type.\n%% OK %%\n",
            0,
            true,
        ),
        (
            "nat : typo.",
            "Twelf 1.7.1\n%% OK %%\nx:1.7-1.11 Error: \n%% ABORT %%\n",
            0,
            false,
        ),
        (
            "ok : type.",
            "Twelf 1.7.1\n%% OK %%\nok : type.\n%% ABORT %%\n",
            0,
            false,
        ),
        ("nat : type.", "Twelf 1.7.1\n%% OK %%\n", 0, false),
        ("nat : type.", "Twelf 1.7.1\n%% OK %%\n%% OK %%\n", 1, false),
        ("", "Twelf 1.7.1\n%% OK %%\n%% OK %%\n", 0, false),
    ];

    #[test]
    fn verdict_start_up_ok_is_not_a_proof() {
        let b = TwelfBackend::new(ProverConfig::default());
        for output in [
            "Twelf 1.7.1\n%% OK %%\n",
            "%% OK %%\nError: token\n%% ABORT %%\n",
        ] {
            assert!(!b.parse_result(output).unwrap_or(false), "{output:?}");
        }
    }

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
            let backend = TwelfBackend::new(ProverConfig {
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
        let backend = TwelfBackend::new(ProverConfig::default());
        assert!(!backend
            .verify_proof(&ProofState::default())
            .await
            .unwrap_or(false));
    }
}
