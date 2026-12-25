// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath)

//! MizAR Backend
//!
//! MizAR is Mizar integrated with automated theorem proving assistance.
//! Combines the Mizar system's formal article checker with ATP backend
//! solvers (E prover, Vampire) for automated lemma discharge.
//!
//! Input format: Mizar `.miz` article files.
//! Executable: `mizar-atp` (Mizar ATP bridge) with `-atp` flag.

#![allow(dead_code)]

use super::process::{version_limit, OutputWithin};
use anyhow::Context;
use anyhow::Result;
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{ProofState, Tactic, TacticResult};

/// MizAR automated reasoning backend
pub struct MizARBackend {
    /// Backend configuration (executable path, timeout, etc.)
    config: ProverConfig,
}

impl MizARBackend {
    /// Create a new MizAR backend with the given configuration
    pub fn new(config: ProverConfig) -> Self {
        MizARBackend { config }
    }

    /// Parse MizAR output to determine success or failure
    ///
    /// Success: the line `Verified Successfully` and no error. An error
    /// ("Error" or "failed") anywhere wins over a success line.
    fn parse_result(&self, output: &str) -> Result<bool> {
        let lower = output.to_lowercase();
        if lower.contains("error") || lower.contains("failed") {
            return Ok(false);
        }
        Ok(verdict::has_line(output, "Verified Successfully"))
    }
}

#[async_trait]
impl ProverBackend for MizARBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::MizAR
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("--version")
            .output_within(version_limit(self.config.timeout))
            .await
            .context("Failed to get MizAR version")?;

        Ok(String::from_utf8_lossy(&output.stdout).to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path).await?;
        self.parse_string(&content).await
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut state = ProofState::default();
        state.metadata.insert(
            "mizar_ar_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        Ok(state)
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Ok(TacticResult::Error(
            "Tactic application not supported for MizAR".to_string(),
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // The article itself: a proof script in echidna's own tactic notation
        // is not Mizar, and MizAR's answer about it would mean nothing.
        let article = verdict::required_source("MizAR", state, "mizar_ar_source")?;
        let dir = tempfile::tempdir().context("MizAR: tempdir")?;
        let path = dir.path().join("article.miz");
        tokio::fs::write(&path, article).await?;

        let output = Command::new(&self.config.executable)
            .arg("-atp")
            .arg(&path)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .output_within(self.config.timeout)
            .await
            .context("Failed to run MizAR")?;
        let proved = self.parse_result(&verdict::combined(&output))?;
        if proved {
            verdict::require_success("MizAR", &output)?;
        }
        Ok(proved)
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
        // Mizar AR (Automated Reasoner) uses a natural-deduction style with
        // Mizar language proof steps. These cover the canonical constructs.
        let tactics = vec![
            Tactic::Custom {
                prover: "mizar_ar".to_string(),
                command: "thus".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "mizar_ar".to_string(),
                command: "hence".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "mizar_ar".to_string(),
                command: "by".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "mizar_ar".to_string(),
                command: "from".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "mizar_ar".to_string(),
                command: "consider".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "mizar_ar".to_string(),
                command: "per cases".to_string(),
                args: vec![],
            },
            Tactic::Assumption,
            Tactic::Reflexivity,
        ];
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "mizar_ar", tactics, limit)
                .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Mizar theorem search (MML Query) requires the full Mizar library;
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

    #[test]
    fn test_mizar_ar_backend_creation() {
        let config = ProverConfig::default();
        let backend = MizARBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::MizAR);
    }

    #[test]
    fn test_parse_result_success() {
        let config = ProverConfig::default();
        let backend = MizARBackend::new(config);
        let output = "Verified Successfully\n";
        assert!(backend.parse_result(output).unwrap());
    }

    #[test]
    fn test_parse_result_error() {
        let config = ProverConfig::default();
        let backend = MizARBackend::new(config);
        let output = "Error: type mismatch\n";
        assert!(!backend.parse_result(output).unwrap());
    }

    /// MizAR is a web service with no documented command-line output; the
    /// success line is the one this backend has always expected.
    #[test]
    fn verdict_an_error_beats_the_success_line() {
        let b = MizARBackend::new(ProverConfig::default());
        for (out, want) in [
            ("Verified Successfully\n", true),
            (
                "Verified Successfully\nError: *4 inference not accepted\n",
                false,
            ),
            ("theorem Not_Verified Successfully\n", false),
            ("", false),
        ] {
            assert_eq!(b.parse_result(out).unwrap(), want, "{out}");
        }
    }

    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_is_about_the_parsed_article() {
        let dir = tempfile::tempdir().unwrap();
        let exe = dir.path().join("mizar");
        super::super::test_fixture::write_executable(
            &exe,
            "#!/bin/sh\n[ \"$1\" = -atp ] || exit 9\n\
             if grep -q contradiction \"$2\"; then echo 'Error: *4'; else echo 'Verified Successfully'; fi\n",
        );
        let b = MizARBackend::new(ProverConfig {
            executable: exe,
            ..Default::default()
        });
        let good = b.parse_string("theorem 1 = 1;").await.unwrap();
        let bad = b.parse_string("theorem contradiction;").await.unwrap();
        assert!(b.verify_proof(&good).await.unwrap());
        assert!(!b.verify_proof(&bad).await.unwrap());
        assert!(b.verify_proof(&ProofState::default()).await.is_err());
    }
}
