// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath)

//! Rocq Backend
//!
//! Rocq is the 2024 community-renamed version of Coq. It provides dependent
//! type theory with inductive families, tactics, and the Rocq Standard Library.
//! Fully compatible with Coq 8.19+ syntax and libraries.
//!
//! Input format: `.v` files (same as Coq).
//! Executable: `rocq` with `compile` subcommand.

#![allow(dead_code)]

use super::process::{version_limit, OutputWithin};
use anyhow::Context;
use anyhow::Result;
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

use super::{ProverBackend, ProverConfig, ProverKind};
use crate::core::{ProofState, Tactic, TacticResult, Term};

/// Rocq proof assistant backend
pub struct RocqBackend {
    /// Backend configuration (executable path, timeout, etc.)
    config: ProverConfig,
}

impl RocqBackend {
    /// Create a new Rocq backend with the given configuration
    pub fn new(config: ProverConfig) -> Self {
        RocqBackend { config }
    }

    /// Parse Rocq output to determine success or failure
    ///
    /// Success: exit status is success (0).
    /// Failure: exit status non-zero or "Error:" in output.
    fn parse_result(&self, exit_ok: bool, output: &str) -> Result<bool> {
        if !exit_ok {
            return Ok(false);
        }

        // Scan for error messages
        for line in output.lines() {
            if line.contains("Error:") {
                return Ok(false);
            }
        }

        Ok(true)
    }
}

#[async_trait]
impl ProverBackend for RocqBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Rocq
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("--version")
            .output_within(version_limit(self.config.timeout))
            .await
            .context("Failed to get Rocq version")?;

        Ok(String::from_utf8_lossy(&output.stdout).to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path).await?;
        self.parse_string(&content).await
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        Ok(ProofState {
            goals: vec![],
            context: crate::core::Context::default(),
            proof_script: vec![],
            metadata: std::collections::HashMap::from([(
                "rocq_source".to_string(),
                serde_json::Value::String(content.to_string()),
            )]),
        })
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Ok(TacticResult::Error(
            "Tactic application not supported for Rocq".to_string(),
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // Tactics applied to a state cannot be written back as Rocq text, so
        // only the original source is evidence. It gets a directory of its
        // own: a shared path let one run check another run's file.
        let source = super::verdict::required_source("Rocq", state, "rocq_source")?;
        if let Some(construct) = super::coq::coq_refusal(source) {
            tracing::warn!(%construct, "Rocq source closes a proof without proving it");
            return Ok(false);
        }
        let dir = tempfile::Builder::new()
            .prefix("echidna-rocq-")
            .tempdir()
            .context("Rocq: tempdir")?;
        let input = dir.path().join("Check.v");
        tokio::fs::write(&input, source)
            .await
            .context("Rocq: writing input")?;
        let output = Command::new(&self.config.executable)
            .arg("compile")
            .arg(&input)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .output_within(self.config.timeout)
            .await
            .context("Failed to run Rocq")?;
        self.parse_result(output.status.success(), &super::verdict::combined(&output))
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        Ok(state
            .goals
            .iter()
            .map(|g| format!("{}", g.target))
            .collect::<Vec<_>>()
            .join("\n"))
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // Rocq (the Coq proof assistant, renamed) uses the same tactic
        // language as Coq 8.x. Suggestions mirror the Coq backend's
        // heuristics so that callers receive consistent advice regardless
        // of which spelling they use for the prover.
        let mut suggestions = Vec::new();

        if state.goals.is_empty() {
            return Ok(suggestions);
        }

        let goal = &state.goals[0];

        // Shape-based heuristics matching the Coq backend
        match &goal.target {
            Term::Pi { .. } => {
                suggestions.push(Tactic::Intro(None));
            },
            Term::App { func, .. } => {
                if let Term::Const(name) = func.as_ref() {
                    match name.as_str() {
                        "and" => suggestions.push(Tactic::Custom {
                            prover: "rocq".to_string(),
                            command: "split".to_string(),
                            args: vec![],
                        }),
                        "or" => {
                            suggestions.push(Tactic::Custom {
                                prover: "rocq".to_string(),
                                command: "left".to_string(),
                                args: vec![],
                            });
                            suggestions.push(Tactic::Custom {
                                prover: "rocq".to_string(),
                                command: "right".to_string(),
                                args: vec![],
                            });
                        },
                        "eq" => suggestions.push(Tactic::Reflexivity),
                        _ => {},
                    }
                }
            },
            _ => {},
        }

        // Canonical general tactics
        suggestions.push(Tactic::Simplify);
        suggestions.push(Tactic::Assumption);
        suggestions.push(Tactic::Custom {
            prover: "rocq".to_string(),
            command: "auto".to_string(),
            args: vec![],
        });
        suggestions.push(Tactic::Custom {
            prover: "rocq".to_string(),
            command: "tauto".to_string(),
            args: vec![],
        });

        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "rocq", suggestions, limit)
                .await,
        )
    }

    async fn search_theorems(&self, pattern: &str) -> Result<Vec<String>> {
        // Rocq (formerly Coq) exposes a Search command that queries the loaded
        // environment. We wrap it in a minimal .v file and parse the output.
        let search_script = format!("From Coq Require Import Prelude.\nSearch {pattern}.\n");
        let temp_path = "/tmp/echidna_rocq_search.v";
        if tokio::fs::write(temp_path, search_script.as_bytes())
            .await
            .is_err()
        {
            return Ok(vec![]);
        }

        let output = Command::new(&self.config.executable)
            .arg(temp_path)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .output_within(self.config.timeout)
            .await;

        match output {
            Ok(out) => {
                let stdout = String::from_utf8_lossy(&out.stdout);
                let theorems: Vec<String> = stdout
                    .lines()
                    .filter(|line| !line.is_empty() && !line.starts_with("Error"))
                    .map(|s| s.to_string())
                    .collect();
                Ok(theorems)
            },
            Err(_) => Ok(vec![]),
        }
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
    fn test_rocq_backend_creation() {
        let config = ProverConfig::default();
        let backend = RocqBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::Rocq);
    }

    #[test]
    fn test_parse_result_success() {
        let config = ProverConfig::default();
        let backend = RocqBackend::new(config);
        let output = "Compiled successfully.\n";
        assert!(backend.parse_result(true, output).unwrap());
    }

    #[test]
    fn test_parse_result_error() {
        let config = ProverConfig::default();
        let backend = RocqBackend::new(config);
        let output = "Error: type mismatch\n";
        assert!(!backend.parse_result(true, output).unwrap());
    }
    /// `(source, output, exit status, proved)`; statuses of real `coqc` 8.18
    /// runs, which exits 0 on the `Admitted` and `Guard Checking` rows.
    const VERDICT_RUNS: &[(&str, &str, i32, bool)] = &[
        ("Theorem t : True.\nProof. exact I. Qed.\n", "", 0, true),
        ("Theorem t : 1 = 2.\nAdmitted.\n", "", 0, false),
        (
            "Unset  Guard Checking.\nFixpoint f (n:nat) : False := f n.\n",
            "",
            0,
            false,
        ),
        (
            "Theorem t : 1 = 2.\n",
            "Error: There are pending proofs in file ./cb.v: t.\n",
            1,
            false,
        ),
        ("", "", 0, false),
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
                &format!("#!/bin/sh\ncat '{}'\nexit {exit}\n", text.display()),
            );
            let backend = RocqBackend::new(ProverConfig {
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
        let backend = RocqBackend::new(ProverConfig::default());
        assert!(!backend
            .verify_proof(&ProofState::default())
            .await
            .unwrap_or(false));
    }
}
