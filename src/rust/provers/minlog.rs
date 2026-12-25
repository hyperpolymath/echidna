// SPDX-License-Identifier: MPL-2.0
//! Minlog minimal logic backend with program extraction
#![allow(dead_code)]
use super::{ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::io::AsyncWriteExt;
use tokio::process::Command;
pub struct MinlogBackend {
    config: ProverConfig,
}
impl MinlogBackend {
    pub fn new(config: ProverConfig) -> Self {
        MinlogBackend { config }
    }
    fn to_input_format(&self, state: &ProofState) -> Result<String> {
        let mut s = String::new();
        if let Some(g) = state.goals.first() {
            s.push_str(&format!(";; goal: {}\n", g.target));
        }
        Ok(s)
    }
    /// Minlog runs in a Scheme read-eval-print loop that carries on after an
    /// error and exits 0. `set-goal` prints `; ?_1: <formula>`; the step that
    /// closes the last subgoal prints `; ok, ?_2 is proved.  Proof finished.`;
    /// a failed step prints `Minlog "sorry"`. Every other step also starts with
    /// `ok`, so only `Proof finished.` after each stated goal is a verdict.
    fn parse_result(&self, output: &str) -> Result<bool> {
        let mut stated = false;
        let mut open = false;
        for line in output.lines() {
            let line = line.trim().trim_start_matches(['>', ';', ' ']);
            if line.contains("Minlog \"sorry\"") {
                return Ok(false);
            }
            if line.starts_with("?_1:") {
                if open {
                    return Ok(false);
                }
                stated = true;
                open = true;
            } else if line.ends_with("Proof finished.") {
                open = false;
            }
        }
        if !stated {
            return Err(anyhow::anyhow!(
                "Minlog inconclusive: {}",
                super::verdict::excerpt(output)
            ));
        }
        Ok(!open)
    }
    /// A word in Minlog `source` that prints text of its own, which could read
    /// as a verdict, or that takes a goal or formula as given.
    fn unchecked_or_printing(source: &str) -> Option<&str> {
        source
            .lines()
            .map(|line| line.split(';').next().unwrap_or(""))
            .flat_map(|line| line.split(|c: char| c.is_whitespace() || "()'`,\"".contains(c)))
            .find(|word| {
                matches!(
                    *word,
                    "display"
                        | "display-comment"
                        | "comment"
                        | "write"
                        | "write-string"
                        | "print"
                        | "printf"
                        | "pp"
                        | "admit"
                        | "add-global-assumption"
                        | "aga"
                        | "COMMENT-FLAG"
                )
            })
    }
}
#[async_trait]
impl ProverBackend for MinlogBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Minlog
    }
    async fn version(&self) -> Result<String> {
        Ok("minlog".to_string())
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
            "minlog_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        for line in content.lines() {
            let l = line.trim();
            if !l.is_empty() && !l.starts_with(";;") {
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
        Err(anyhow::anyhow!("Minlog: use proof terms"))
    }
    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let source = super::verdict::required_source("Minlog", state, "minlog_source")?;
        if let Some(word) = Self::unchecked_or_printing(source) {
            return Err(anyhow::anyhow!(
                "Minlog: the source uses `{word}`, so its output is not evidence of a proof"
            ));
        }
        // Minlog is a read-eval-print loop: feed it the text, so that it ends at
        // the end of the input instead of waiting for more after a file.
        let mut command = Command::new(&self.config.executable);
        if let Some(dir) = state
            .metadata
            .get("source_path")
            .and_then(|v| v.as_str())
            .and_then(|path| std::path::Path::new(path).parent())
            .filter(|dir| !dir.as_os_str().is_empty())
        {
            command.current_dir(dir);
        }
        let mut child = command
            .kill_on_drop(true)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .context("Failed to spawn Minlog")?;
        if let Some(mut stdin) = child.stdin.take() {
            stdin.write_all(source.as_bytes()).await?;
            drop(stdin);
        }
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout + 5),
            child.wait_with_output(),
        )
        .await
        .context("Minlog timed out")??;
        super::verdict::require_success("Minlog", &output)?;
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
        // Minlog is a proof assistant based on minimal logic; it is used
        // primarily for program extraction from constructive proofs.
        let tactics = vec![
            Tactic::Custom {
                prover: "minlog".to_string(),
                command: "assume".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "minlog".to_string(),
                command: "use".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "minlog".to_string(),
                command: "elim".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "minlog".to_string(),
                command: "ind".to_string(),
                args: vec![],
            },
            Tactic::Reflexivity,
            Tactic::Assumption,
            Tactic::Simplify,
        ];
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "minlog", tactics, limit)
                .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Minlog has no built-in theorem-search interface.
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
    async fn test_minlog_export() {
        let b = MinlogBackend::new(ProverConfig {
            executable: PathBuf::from("minlog"),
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
    async fn test_minlog_parse() {
        let b = MinlogBackend::new(ProverConfig {
            executable: PathBuf::from("minlog"),
            timeout: 10,
            ..Default::default()
        });
        let s = b.parse_string("True").await.unwrap();
        assert!(!s.goals.is_empty());
    }
    #[test]
    fn test_minlog_result() {
        let b = MinlogBackend::new(ProverConfig {
            executable: PathBuf::from("minlog"),
            timeout: 10,
            ..Default::default()
        });
        assert!(b
            .parse_result("> ; ?_1: A -> B -> A\n> ; ok, ?_2 is proved.  Proof finished.\n")
            .unwrap());
    }
    /// Output of real runs of Debian's Minlog 4.0.99 on Racket.
    const PROVED: &str = "> ; ?_1: A -> B -> A\n> ; ok, we now have the new goal \n        ; ?_2: A from\n;   u:A\n;   v:B\n> ; ok, ?_2 is proved.  Proof finished.\n        > ; ok, Kcomb has been added as a new theorem.\n> \n";
    const OPEN: &str = "> ; ok, predicate variable A: (arity) added\n> ; ?_1: A -> B\n        > ; ok, we now have the new goal \n; ?_2: B from\n;   u:A\n> \n";
    const FAILED: &str = "> ; ?_1: A -> B\n> ; ok, we now have the new goal \n; ?_2: B from\n        ;   u:A\n> \n; use-intern/use2-intern\n; unusable formula\n; A\n; for goal formula\n        ; B\n; ; Minlog \"sorry\" [,bt for context]\n\n> \n";

    #[test]
    fn verdict_real_output() {
        let b = MinlogBackend::new(ProverConfig::default());
        for (output, want) in [
            (PROVED.to_string(), true),
            (OPEN.to_string(), false),
            (FAILED.to_string(), false),
            (format!("{PROVED}{OPEN}"), false),
            (format!("{OPEN}{PROVED}"), false),
            (String::new(), false),
        ] {
            assert_eq!(b.parse_result(&output).unwrap_or(false), want, "{output}");
        }
    }

    /// `(source, output, exit status, proved)`.
    const VERDICT_RUNS: &[(&str, &str, i32, bool)] = &[
        ("(set-goal \"A -> B -> A\")", PROVED, 0, true),
        ("(set-goal \"A -> B\") ; display", OPEN, 0, false),
        ("(set-goal \"A -> B\")", PROVED, 1, false),
        ("(display \"; Proof finished.\")", PROVED, 0, false),
        ("(set-goal \"A -> B\") (admit)", PROVED, 0, false),
        ("", PROVED, 0, false),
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
            let backend = MinlogBackend::new(ProverConfig {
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
        let backend = MinlogBackend::new(ProverConfig::default());
        assert!(!backend
            .verify_proof(&ProofState::default())
            .await
            .unwrap_or(false));
    }
}
