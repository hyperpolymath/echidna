// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath)

//! Cubical Agda Backend
//!
//! Cubical Agda extends Agda with cubical HoTT features: path types,
//! univalence, higher inductive types, and interval-based computations.
//! Complements classical Agda with synthetic homotopy theory and univalence.
//!
//! Input format: `.agda` files with cubical HoTT content (--cubical mode).
//! Executable: `agda` with `--cubical` flag.

#![allow(dead_code)]

use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

use super::{ProverBackend, ProverConfig, ProverKind};
use crate::core::{ProofState, Tactic, TacticResult};
use crate::verification::axiom_tracker::{AxiomTracker, DangerLevel};

/// Cubical Agda proof assistant backend
pub struct CubicalAgdaBackend {
    /// Backend configuration (executable path, timeout, etc.)
    config: ProverConfig,
}

impl CubicalAgdaBackend {
    /// Create a new Cubical Agda backend with the given configuration
    pub fn new(config: ProverConfig) -> Self {
        CubicalAgdaBackend { config }
    }

    /// Parse Cubical Agda output to determine success or failure
    ///
    /// Agda outputs "Finished" on successful compilation; any line containing "error"
    /// (case-insensitive) indicates failure.
    fn parse_result(&self, output: &str) -> Result<bool> {
        Ok(!output.lines().any(|line| {
            let line = line.trim().to_lowercase();
            !line.starts_with("checking ")
                && (line.contains("error") || line.starts_with("unsolved "))
        }))
    }
}

#[async_trait]
impl ProverBackend for CubicalAgdaBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::CubicalAgda
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("--version")
            .output()
            .await
            .context("Failed to get Cubical Agda version")?;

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
                "cubical_agda_source".to_string(),
                serde_json::Value::String(content.to_string()),
            )]),
        })
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Ok(TacticResult::Error(
            "Tactic application not supported for Cubical Agda".to_string(),
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // Tactics applied to a state cannot be written back as Agda text, so
        // only the original source is evidence.
        let source = super::verdict::required_source("Cubical Agda", state, "cubical_agda_source")?;
        if let Some(construct) = super::agda::agda_refusal(source) {
            tracing::warn!(construct, "Cubical Agda source is not checked in full");
            return Ok(false);
        }
        // The axiom tracker has no rules for this prover kind, so what it rates
        // `Warning` or worse for Agda (`postulate`) is refused here.
        if let Some(usage) = AxiomTracker::new()
            .scan(ProverKind::Agda, source)
            .into_iter()
            .find(|u| u.danger_level >= DangerLevel::Warning)
        {
            tracing::warn!(construct = %usage.construct, "Cubical Agda source assumes a claim");
            return Ok(false);
        }
        // Agda wants the file name to match the top-level module name.
        let module = super::agda::module_name(source).unwrap_or("Check");
        let dir = tempfile::Builder::new()
            .prefix("echidna-cubical-agda-")
            .tempdir()
            .context("Cubical Agda: tempdir")?;
        let file = format!("{}.agda", module.replace('.', "/"));
        let input = dir.path().join(&file);
        if let Some(parent) = input.parent() {
            tokio::fs::create_dir_all(parent).await?;
        }
        tokio::fs::write(&input, source).await?;
        let output = Command::new(&self.config.executable)
            .current_dir(dir.path())
            .arg("--cubical")
            .arg(&file)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .output()
            .await
            .context("Failed to run Cubical Agda")?;
        Ok(output.status.success() && self.parse_result(&super::verdict::combined(&output))?)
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
        // Cubical Agda is an extension of Agda with Cubical Type Theory (CTT)
        // primitives: interval type, path types, and hcomp/transp operations.
        // Proof steps are term-mode; the most useful automation helpers follow.
        let tactics = vec![
            Tactic::Reflexivity,
            Tactic::Custom {
                prover: "cubical_agda".to_string(),
                command: "refl".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "cubical_agda".to_string(),
                command: "sym".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "cubical_agda".to_string(),
                command: "cong".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "cubical_agda".to_string(),
                command: "funExt".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "cubical_agda".to_string(),
                command: "transport".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "cubical_agda".to_string(),
                command: "hcomp".to_string(),
                args: vec![],
            },
            Tactic::Assumption,
        ];
        Ok(
            crate::provers::gnn_augment_tactics(
                &self.config,
                state,
                "cubical_agda",
                tactics,
                limit,
            )
            .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Cubical Agda has no programmatic theorem-search interface.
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
    fn test_cubical_agda_backend_creation() {
        let config = ProverConfig::default();
        let backend = CubicalAgdaBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::CubicalAgda);
    }

    #[test]
    fn test_parse_result_success() {
        let config = ProverConfig::default();
        let backend = CubicalAgdaBackend::new(config);
        let output = "Compiling...\nFinished\n";
        assert!(backend.parse_result(output).unwrap());
    }

    #[test]
    fn test_parse_result_error() {
        let config = ProverConfig::default();
        let backend = CubicalAgdaBackend::new(config);
        let output = "error: type mismatch\n";
        assert!(!backend.parse_result(output).unwrap());
    }
    /// `(source, output, exit status, proved)`; real runs of Agda 2.6.3,
    /// which prints no success marker of its own.
    const VERDICT_RUNS: &[(&str, &str, i32, bool)] = &[
        ("module A where\n", "Checking A (/tmp/A.agda).\n", 0, true),
        (
            "module Finished where\ny : Set\ny = ?\n",
            "Checking Finished (/tmp/Finished.agda).\n             Unsolved interaction metas at the following locations:\n  /tmp/Finished.agda:3,5-6\n",
            42,
            false,
        ),
        (
            "{-# OPTIONS --allow-unsolved-metas #-}\nmodule A where\ndata F : Set where\ny : F\ny = ?\n",
            "Checking A (/tmp/A.agda).\n",
            0,
            false,
        ),
        ("", "Checking A (/tmp/A.agda).\n", 0, false),
    ];

    #[test]
    fn verdict_module_name_is_not_a_success_marker() {
        let b = CubicalAgdaBackend::new(ProverConfig::default());
        let output = "Checking Finished (/tmp/Finished.agda).\nUnsolved interaction metas at                       the following locations:\n  /tmp/Finished.agda:3,5-6\n";
        assert!(!b.parse_result(output).unwrap());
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
                &format!("#!/bin/sh\ncat '{}'\nexit {exit}\n", text.display()),
            );
            let backend = CubicalAgdaBackend::new(ProverConfig {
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
        let backend = CubicalAgdaBackend::new(ProverConfig::default());
        assert!(!backend
            .verify_proof(&ProofState::default())
            .await
            .unwrap_or(false));
    }

    #[tokio::test]
    async fn verdict_a_postulate_is_not_a_proof() {
        // `true` accepts anything, as Agda accepts a postulate.
        let backend = CubicalAgdaBackend::new(ProverConfig {
            executable: PathBuf::from("true"),
            ..ProverConfig::default()
        });
        let source = "module M where\ndata Empty : Set where\npostulate bad : Empty\n";
        let state = backend.parse_string(source).await.unwrap();
        assert!(!backend.verify_proof(&state).await.unwrap());
        let clean = backend
            .parse_string("module M where\n-- postulate\n")
            .await
            .unwrap();
        assert!(backend.verify_proof(&clean).await.unwrap());
    }
}
