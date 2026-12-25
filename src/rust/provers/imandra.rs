// SPDX-License-Identifier: MPL-2.0
//! Imandra ML-based reasoning backend for industrial verification
#![allow(dead_code)]
use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::io::AsyncWriteExt;
use tokio::process::Command;
pub struct ImandraBackend {
    config: ProverConfig,
}
impl ImandraBackend {
    pub fn new(config: ProverConfig) -> Self {
        ImandraBackend { config }
    }
    fn to_input_format(&self, state: &ProofState) -> Result<String> {
        let mut s = String::new();
        for g in &state.goals {
            s.push_str(&format!("verify (fun () -> {})\n", g.target));
        }
        Ok(s)
    }
    /// Imandra prints `Theorem proved` or `Proved` for each `verify`, alone on
    /// a line but for a tick, a full stop or comment marks. `Proved up to 25
    /// steps` and `Unknown` are bounded checks; every `verify` also echoes its
    /// type, which contains `bool`.
    fn parse_result(&self, output: &str) -> Result<bool> {
        let lower = output.to_lowercase();
        if ["counterexample", "refuted", "proved up to", "unknown"]
            .iter()
            .any(|m| lower.contains(m))
        {
            return Ok(false);
        }
        if lower.contains("error") {
            return Ok(false);
        }
        if proved_lines(output) > 0 {
            return Ok(true);
        }
        Err(anyhow::anyhow!(
            "Imandra inconclusive: {}",
            verdict::excerpt(output)
        ))
    }

    /// Require a clean run that proved every claim of `source`.
    fn verdict_for(&self, source: &str, output: &std::process::Output) -> Result<bool> {
        if source.contains("print") || source.contains("output_") {
            anyhow::bail!("Imandra: a source that prints can print its own verdict");
        }
        let text = verdict::combined(output);
        if !self.parse_result(&text)? {
            return Ok(false);
        }
        verdict::require_success("Imandra", output)?;
        let claims = source
            .split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .filter(|w| matches!(*w, "verify" | "theorem" | "lemma"))
            .count();
        let proved = proved_lines(&text);
        if proved < claims {
            anyhow::bail!("Imandra proved {proved} of {claims} claims");
        }
        Ok(true)
    }
}
/// Number of output lines that say a claim was proved, and nothing else.
fn proved_lines(output: &str) -> usize {
    output
        .lines()
        .map(|l| l.trim_matches(|c: char| !c.is_alphanumeric()))
        .filter(|l| l.eq_ignore_ascii_case("theorem proved") || l.eq_ignore_ascii_case("proved"))
        .count()
}

#[async_trait]
impl ProverBackend for ImandraBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Imandra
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
            "imandra_source".to_string(),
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
                target: Term::Const("true".to_string()),
                hypotheses: vec![],
            });
        }
        Ok(state)
    }
    async fn apply_tactic(&self, _: &ProofState, _: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!("Imandra: use verify/instance"))
    }
    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
            let source = super::bounded_read_proof_file(path).await?;
            let output = tokio::time::timeout(
                tokio::time::Duration::from_secs(self.config.timeout + 5),
                Command::new(&self.config.executable)
                    .arg(path)
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped())
                    .output(),
            )
            .await
            .context("Imandra timed out")??;
            return self.verdict_for(&source, &output);
        }
        let input = if state.metadata.contains_key("imandra_source") {
            verdict::required_source("Imandra", state, "imandra_source")?.to_string()
        } else {
            // One `verify` per goal, each of which must be proved.
            verdict::single_goal_states("Imandra", state)?;
            self.to_input_format(state)?
        };
        let mut child = Command::new(&self.config.executable)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .context("Failed to spawn Imandra")?;
        if let Some(mut stdin) = child.stdin.take() {
            stdin.write_all(input.as_bytes()).await?;
            drop(stdin);
        }
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout + 5),
            child.wait_with_output(),
        )
        .await
        .context("Imandra timed out")??;
        self.verdict_for(&input, &output)
    }
    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_input_format(state)
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // Imandra is an industrial theorem prover and model checker for OCaml.
        // Its proof library is inspired by HOL and LCF; canonical tactics follow.
        let tactics = vec![
            Tactic::Custom {
                prover: "imandra".to_string(),
                command: "verify".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "imandra".to_string(),
                command: "instance".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "imandra".to_string(),
                command: "simp".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "imandra".to_string(),
                command: "induct".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "imandra".to_string(),
                command: "blast".to_string(),
                args: vec![],
            },
            Tactic::Simplify,
            Tactic::Assumption,
        ];
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "imandra", tactics, limit)
                .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Imandra does not expose a programmatic theorem-search interface.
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
    async fn test_imandra_export() {
        let b = ImandraBackend::new(ProverConfig {
            executable: PathBuf::from("imandra"),
            timeout: 10,
            ..Default::default()
        });
        let mut s = ProofState::default();
        s.goals.push(Goal {
            id: "g".to_string(),
            target: Term::Const("true".to_string()),
            hypotheses: vec![],
        });
        assert!(b.to_input_format(&s).unwrap().contains("verify"));
    }
    #[tokio::test]
    async fn test_imandra_parse() {
        let b = ImandraBackend::new(ProverConfig {
            executable: PathBuf::from("imandra"),
            timeout: 10,
            ..Default::default()
        });
        let s = b.parse_string("let f x = x + 1").await.unwrap();
        assert!(!s.goals.is_empty());
    }
    #[test]
    fn test_imandra_result() {
        let b = ImandraBackend::new(ProverConfig {
            executable: PathBuf::from("imandra"),
            timeout: 10,
            ..Default::default()
        });
        assert!(b.parse_result("proved").unwrap());
    }

    /// Outcomes from the ImandraX documentation ("Unrolling") and the Imandra
    /// system description (IJCAR 2020). Imandra itself was not available.
    #[test]
    fn verdict_reads_imandra_outcomes() {
        let b = ImandraBackend::new(ProverConfig::default());
        for (out, want) in [
            (
                "- : nn_input -> bool = <fun>\n[✓] Theorem proved.\n",
                Some(true),
            ),
            ("Theorem proved\n", Some(true)),
            ("Counterexample (after 2 steps): x = 12\n", Some(false)),
            (
                "Theorem proved\nCounterexample (after 0 steps, 0.116s):\n[✗] Conjecture refuted.",
                Some(false),
            ),
            ("Proved up to 25 steps\n", Some(false)),
            ("Unknown: verified up to depth 100\n", Some(false)),
            ("- : bool = true\n", None),
            ("val unproved : int\n", None),
        ] {
            assert_eq!(b.parse_result(out).ok(), want, "{out}");
        }
    }

    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_covers_every_claim_and_the_exit_status() {
        for (exit, goals, want) in [
            (0, "verify (fun x -> x = x)", Some(true)),
            (1, "verify (fun x -> x = x)", None),
            (0, "verify (fun x -> x = x)\nverify (fun x -> x = 1)", None),
            (0, "let () = print_endline \"Theorem proved\"", None),
            (0, " ", None),
        ] {
            let dir = tempfile::tempdir().unwrap();
            let exe = dir.path().join("imandra");
            super::super::test_fixture::write_executable(
                &exe,
                &format!("#!/bin/sh\n[ $# = 0 ] || exit 9\ncat > /dev/null\necho 'Theorem proved'\nexit {exit}\n"),
            );
            let b = ImandraBackend::new(ProverConfig {
                executable: exe,
                timeout: 10,
                ..Default::default()
            });
            let s = b.parse_string(goals).await.unwrap();
            assert_eq!(b.verify_proof(&s).await.ok(), want, "{exit} {goals}");
        }
    }
}
