// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! CSI (Confluence and Termination Solver) backend
//!
//! CSI is an automated solver for confluence and termination properties of
//! term rewriting systems (TRS). It outputs Certification Problem Format (CPF)
//! certificates which enable independent verification of results.
//!
//! Features:
//! - Confluence checking for TRS/CTRS
//! - Termination analysis for TRS/CTRS
//! - CPF certificate output for independent verification
//! - Support for conditional rewriting

#![allow(dead_code)]

use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::io::AsyncWriteExt;
use tokio::process::Command;

use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{ProofState, Tactic, TacticResult};

/// CSI confluence/termination solver backend
pub struct CSIBackend {
    config: ProverConfig,
}

impl CSIBackend {
    pub fn new(config: ProverConfig) -> Self {
        CSIBackend { config }
    }

    /// Convert proof state to TRS format
    fn to_trs(&self, state: &ProofState) -> Result<String> {
        let mut trs = String::new();
        trs.push_str("(TRS\n");

        for (i, rule) in state.context.axioms.iter().enumerate() {
            trs.push_str(&format!("  (rule {} \"{}\")\n", i, rule));
        }

        trs.push_str(")\n");
        Ok(trs)
    }

    /// The answer is the first non-blank output line, `YES` or `NO`, as the
    /// termination and confluence competitions fix it. The proof text after it
    /// is free prose and may well contain either word.
    fn parse_result(&self, output: &str) -> Result<bool> {
        match output.lines().map(str::trim).find(|l| !l.is_empty()) {
            Some("YES") => Ok(true),
            Some("NO") => Ok(false),
            _ => Err(anyhow::anyhow!(
                "CSI inconclusive or error: {}",
                verdict::excerpt(output)
            )),
        }
    }
}

#[async_trait]
impl ProverBackend for CSIBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::CSI
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("--version")
            .output()
            .await
            .context("Failed to run csi --version")?;

        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);

        let version = if !stderr.is_empty() {
            stderr.lines().next().unwrap_or("unknown").to_string()
        } else {
            stdout.lines().next().unwrap_or("unknown").to_string()
        };

        Ok(version.trim().to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .context("Failed to read proof file")?;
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
            "csi_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );

        for line in content.lines() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('%') || line.starts_with(';') {
                continue;
            }

            if line.starts_with("(rule") {
                state.context.axioms.push(line.to_string());
            }
        }

        Ok(state)
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!(
            "CSI is a fully automated solver - interactive tactics not supported"
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // The tool decides confluence of the rewrite system it is given and nothing
        // else, so check the system as written and refuse any other goal.
        if !state.goals.is_empty() {
            return Err(anyhow::anyhow!(
                "CSI decides only confluence; a goal is not supported"
            ));
        }
        let trs = verdict::required_source("CSI", state, "csi_source")?;
        let mut child = Command::new(&self.config.executable)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .context("Failed to spawn csi")?;

        {
            let stdin = child
                .stdin
                .as_mut()
                .ok_or_else(|| anyhow::anyhow!("Failed to open csi stdin"))?;
            stdin
                .write_all(trs.as_bytes())
                .await
                .context("Failed to write to csi stdin")?;
        }

        let output = child
            .wait_with_output()
            .await
            .context("Failed to wait for csi")?;

        let answer = self.parse_result(&String::from_utf8_lossy(&output.stdout));
        verdict::confirmed("CSI", &output, answer)
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_trs(state)
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // CSI is a fully automated TRS confluence/termination solver.
        // It has no user-facing tactic language — correctness certificates
        // are produced internally. GNN-ranked premises (when enabled) are
        // still surfaced as apply hints; otherwise the result is empty.
        Ok(crate::provers::gnn_augment_tactics(&self.config, state, "csi", vec![], limit).await)
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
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
    fn test_csi_kind() {
        let config = ProverConfig::default();
        let backend = CSIBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::CSI);
    }

    #[test]
    fn test_csi_to_trs() {
        let config = ProverConfig::default();
        let backend = CSIBackend::new(config);

        let state = ProofState::default();
        let trs = backend.to_trs(&state).expect("to_trs failed");
        assert!(trs.contains("(TRS"));
        assert!(trs.contains(")"));
    }

    #[test]
    fn test_csi_parse_result_yes() {
        let config = ProverConfig::default();
        let backend = CSIBackend::new(config);

        let output = "YES\nTerminating";
        let result = backend.parse_result(output).expect("parse_result failed");
        assert!(result);
    }

    #[test]
    fn test_csi_parse_result_no() {
        let config = ProverConfig::default();
        let backend = CSIBackend::new(config);

        let output = "NO\nNot terminating";
        let result = backend.parse_result(output).expect("parse_result failed");
        assert!(!result);
    }

    /// The answer line is the competition format (documented, not a real run);
    /// the prose below it names the property either way.
    #[test]
    fn verdict_is_the_first_line() {
        let b = CSIBackend::new(ProverConfig::default());
        for (proved, output) in [
            (Some(true), "\nYES\nProof:\n NONE of the rules overlap\n"),
            (
                Some(false),
                "NO\nProof:\n not shown Confluent, YES would need a new order\n",
            ),
            (None, "MAYBE\nConfluent for ground terms: YES\n"),
            (None, "ERROR: NOTHING PARSED, EYES open\n"),
            (None, ""),
        ] {
            assert_eq!(b.parse_result(output).ok(), proved, "{output}");
        }
    }

    /// An empty system is trivially confluent, so a state without a source or
    /// with a goal the tool never sees must not pass.
    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_is_about_the_given_system() {
        let dir = tempfile::tempdir().unwrap();
        let executable = dir.path().join("tool");
        crate::provers::test_fixture::write_executable(
            &executable,
            "#!/bin/sh\n[ $# -eq 0 ] && cat > /dev/null\necho YES\n",
        );
        let b = CSIBackend::new(ProverConfig {
            executable,
            ..Default::default()
        });
        assert!(b.verify_proof(&ProofState::default()).await.is_err());
        let mut state = b.parse_string("(RULES f(x) -> x)").await.unwrap();
        assert!(b.verify_proof(&state).await.unwrap());
        state.goals.push(crate::core::Goal {
            id: "g".to_string(),
            target: crate::core::Term::Const("false".to_string()),
            hypotheses: vec![],
        });
        assert!(b.verify_proof(&state).await.is_err());
    }
}
