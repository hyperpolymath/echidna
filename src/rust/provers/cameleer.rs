// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>

//! Cameleer — OCaml front-end for Why3.
//!
//! Cameleer lets OCaml programs be annotated with GOSPEL (Generic
//! OCaml Specification Language) contracts and transpiled to WhyML
//! for verification via Why3. Conceptually it is a thin pipeline
//! wrapper: the real proof obligations land in Why3's solver fleet.
//! Worth exposing as its own `ProverKind` because:
//!   - the source format (.ml with GOSPEL comments) is distinct
//!     from every other prover's input
//!   - the OCaml-proofs niche is a domain none of the other backends
//!     cover directly
//!   - port-pairs between Cameleer-verified OCaml and F* or Dafny
//!     proofs of the same property give the Phase 5 Arbiter more
//!     cross-language evidence

#![allow(dead_code)]

use super::process::{version_limit, OutputWithin};
use anyhow::{anyhow, Context as AnyhowContext, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Context as ProofContext, Goal, ProofState, Tactic, TacticResult, Term};

pub struct CameleerBackend {
    config: ProverConfig,
}

impl CameleerBackend {
    pub fn new(config: ProverConfig) -> Self {
        CameleerBackend { config }
    }

    fn binary(&self) -> PathBuf {
        if self.config.executable.as_os_str().is_empty() {
            PathBuf::from("cameleer")
        } else {
            self.config.executable.clone()
        }
    }
}

#[async_trait]
impl ProverBackend for CameleerBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Cameleer
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(self.binary())
            .arg("--version")
            .output_within(version_limit(self.config.timeout))
            .await;
        match output {
            Ok(out) if out.status.success() => {
                Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
            },
            Ok(_) => Ok("cameleer@unavailable".to_string()),
            Err(_) => Ok("cameleer@not-installed".to_string()),
        }
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .with_context(|| format!("Cameleer: reading {}", path.display()))?;
        self.parse_string(&content).await
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut state = ProofState {
            goals: vec![Goal {
                id: "cameleer-file".to_string(),
                target: Term::Const(content.to_string()),
                hypotheses: vec![],
            }],
            context: ProofContext::default(),
            proof_script: vec![],
            metadata: Default::default(),
        };
        state.metadata.insert(
            "cameleer_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        Ok(state)
    }

    async fn apply_tactic(&self, state: &ProofState, tactic: &Tactic) -> Result<TacticResult> {
        let mut new_state = state.clone();
        new_state.proof_script.push(tactic.clone());
        Ok(TacticResult::Success(new_state))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let source = verdict::required_source("Cameleer", state, "cameleer_source")?;
        let tmp_dir = tempfile::Builder::new()
            .prefix("echidna-cameleer-")
            .tempdir()
            .context("Cameleer: tempdir")?;
        let input = tmp_dir.path().join("check.ml");
        tokio::fs::write(&input, source.as_bytes())
            .await
            .context("Cameleer: writing input")?;
        let mut cmd = Command::new(self.binary());
        // Without `--batch` Cameleer opens the Why3 IDE, and closing that
        // window exits 0 whatever was proved.
        cmd.arg("--batch");
        if !self.config.args.iter().any(|a| a == "--prover") {
            cmd.args(["--prover", "alt-ergo"]);
        }
        cmd.args(&self.config.args)
            .arg(&input)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let output = cmd
            .output_within(self.config.timeout)
            .await
            .map_err(|e| anyhow!("Cameleer: binary not runnable: {}", e))?;
        // Batch mode runs `why3 prove`, which prints one result per goal.
        let text = verdict::combined(&output);
        let results: Vec<&str> = text
            .lines()
            .filter_map(|l| l.trim().strip_prefix("Prover result is: "))
            .collect();
        if results.is_empty() {
            return Err(anyhow!(
                "Cameleer gave no verdict: {}",
                verdict::excerpt(&text)
            ));
        }
        if !results.iter().all(|r| r.starts_with("Valid (")) {
            return Ok(false);
        }
        verdict::require_success("Cameleer", &output)?;
        Ok(true)
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        Ok(state
            .metadata
            .get("cameleer_source")
            .and_then(|v| v.as_str())
            .map(ToOwned::to_owned)
            .unwrap_or_default())
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // Cameleer is a deductive verification tool for OCaml programs; it
        // lowers to Why3. Suggestions are Gospel contract annotations and
        // Why3 proof hints rather than interactive proof tactics.
        let tactics = vec![
            Tactic::Simplify,
            Tactic::Custom {
                prover: "cameleer".to_string(),
                command: "add_requires".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "cameleer".to_string(),
                command: "add_ensures".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "cameleer".to_string(),
                command: "add_invariant".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "cameleer".to_string(),
                command: "why3_tactic".to_string(),
                args: vec!["auto".to_string()],
            },
            Tactic::Custom {
                prover: "cameleer".to_string(),
                command: "why3_tactic".to_string(),
                args: vec!["split_vc".to_string()],
            },
        ];
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "cameleer", tactics, limit)
                .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Cameleer delegates theorem search to Why3; no native search interface.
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

    #[test]
    fn kind_is_cameleer() {
        let backend = CameleerBackend::new(ProverConfig::default());
        assert_eq!(backend.kind(), ProverKind::Cameleer);
    }

    #[tokio::test]
    async fn parse_string_stashes_source() {
        let backend = CameleerBackend::new(ProverConfig::default());
        let src = "let id x = x\n(*@ ensures result = x *)\n";
        let state = backend.parse_string(src).await.unwrap();
        assert_eq!(
            state
                .metadata
                .get("cameleer_source")
                .and_then(|v| v.as_str())
                .unwrap(),
            src
        );
    }

    /// Result lines from a real run of Why3 1.6.0, which Cameleer's batch
    /// mode calls (`bin/cli.ml`, `why3 prove ... -a split_vc`). Cameleer
    /// itself was not available to run.
    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_needs_every_goal_valid_in_batch_mode() {
        let valid = "Goal g.\nProver result is: Valid (0.01s, 14 steps).";
        let unknown = "Goal h.\nProver result is: Unknown (sat) (0.01s, 11 steps).";
        for (out, exit, want) in [
            (valid.to_string(), 0, Some(true)),
            (format!("{valid}\n{unknown}"), 2, Some(false)),
            (valid.to_string(), 2, None),
            (String::new(), 0, None),
        ] {
            let dir = tempfile::tempdir().unwrap();
            let exe = dir.path().join("cameleer");
            super::super::test_fixture::write_executable(
                &exe,
                &format!("#!/bin/sh\n[ \"$1\" = --batch ] || exit 0\necho '{out}'\nexit {exit}\n"),
            );
            let backend = CameleerBackend::new(ProverConfig {
                executable: exe,
                ..Default::default()
            });
            let state = backend.parse_string("let x = 1").await.unwrap();
            assert_eq!(backend.verify_proof(&state).await.ok(), want, "{out}");
        }
    }
}
