// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath)

//! UPPAAL Stratego Backend
//!
//! UPPAAL Stratego extends UPPAAL with strategy synthesis and stochastic
//! model checking. Synthesises controllers satisfying safety and optimality
//! properties on timed automata with randomness.
//!
//! Input format: UPPAAL XML `.xml` files with strategy queries.
//! Executable: `stratego` (from UPPAAL package).

#![allow(dead_code)]

use super::process::{version_limit, OutputWithin};
use anyhow::{anyhow, Context, Result};
use async_trait::async_trait;
use std::path::{Path, PathBuf};
use tokio::process::Command;

use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{ProofState, Tactic, TacticResult};

/// UPPAAL Stratego strategy synthesis backend
pub struct UppaalStrategoBackend {
    /// Backend configuration (executable path, timeout, etc.)
    config: ProverConfig,
}

impl UppaalStrategoBackend {
    /// Create a new UPPAAL Stratego backend with the given configuration
    pub fn new(config: ProverConfig) -> Self {
        UppaalStrategoBackend { config }
    }

    /// Parse UPPAAL Stratego output: every formula must be satisfied (or a
    /// strategy found) and none refuted.
    fn parse_result(&self, output: &str) -> Result<bool> {
        super::uppaal::verifyta_verdict(output, &["Strategy found"])
    }

    /// Run Stratego on a model and read the verdict.
    async fn run_model(&self, model: &Path) -> Result<bool> {
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout),
            Command::new(&self.config.executable)
                .arg("-q")
                .arg(model)
                .kill_on_drop(true)
                .output(),
        )
        .await
        .map_err(|_| {
            anyhow!(
                "UPPAAL Stratego timed out after {} seconds",
                self.config.timeout
            )
        })?
        .context("Failed to run UPPAAL Stratego")?;
        let proved = self.parse_result(&verdict::combined(&output))?;
        if proved {
            verdict::require_success("UPPAAL Stratego", &output)?;
        }
        Ok(proved)
    }
}

#[async_trait]
impl ProverBackend for UppaalStrategoBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::UppaalStratego
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("--version")
            .output_within(version_limit(self.config.timeout))
            .await
            .context("Failed to get UPPAAL Stratego version")?;

        Ok(String::from_utf8_lossy(&output.stdout).to_string())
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
            "stratego_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        Ok(state)
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Ok(TacticResult::Error(
            "Tactic application not supported for UPPAAL Stratego".to_string(),
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
            return self.run_model(Path::new(path)).await;
        }
        // There is no export from the generic IR: only the original model,
        // with its queries, can be checked.
        let source = verdict::required_source("UPPAAL Stratego", state, "stratego_source")?;
        let tmp_dir = tempfile::tempdir().context("UPPAAL Stratego: temporary directory")?;
        let model = tmp_dir.path().join("model.xml");
        tokio::fs::write(&model, source)
            .await
            .context("UPPAAL Stratego: writing model")?;
        self.run_model(&model).await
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
        // UPPAAL Stratego extends UPPAAL with strategy synthesis for
        // stochastic timed automata. Suggestions are query patterns and
        // strategy-learning configuration hints.
        let tactics = vec![
            Tactic::Custom {
                prover: "uppaal_stratego".to_string(),
                command: "add_query".to_string(),
                args: vec!["A[] not deadlock".to_string()],
            },
            Tactic::Custom {
                prover: "uppaal_stratego".to_string(),
                command: "synthesize_strategy".to_string(),
                args: vec!["minimize E[<=100; 1000](max: cost)".to_string()],
            },
            Tactic::Custom {
                prover: "uppaal_stratego".to_string(),
                command: "add_clock".to_string(),
                args: vec!["timer".to_string()],
            },
            Tactic::Custom {
                prover: "uppaal_stratego".to_string(),
                command: "set-learning-rate".to_string(),
                args: vec!["0.1".to_string()],
            },
        ];
        Ok(crate::provers::gnn_augment_tactics(
            &self.config,
            state,
            "uppaal_stratego",
            tactics,
            limit,
        )
        .await)
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // UPPAAL Stratego is a model checker/strategy synthesiser;
        // it has no theorem library to search.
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
    fn test_uppaal_stratego_backend_creation() {
        let config = ProverConfig::default();
        let backend = UppaalStrategoBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::UppaalStratego);
    }

    #[test]
    fn test_parse_result_success() {
        let config = ProverConfig::default();
        let backend = UppaalStrategoBackend::new(config);
        let output = "Strategy found\n";
        assert!(backend.parse_result(output).unwrap());
    }

    #[test]
    fn test_parse_result_unrealizable() {
        let config = ProverConfig::default();
        let backend = UppaalStrategoBackend::new(config);
        let output = "Unrealizable\n";
        assert!(!backend.parse_result(output).unwrap());
    }

    /// Per-query verdict lines as `verifyta` documents them; not run against
    /// the real prover.
    #[test]
    fn verdict_one_strategy_does_not_settle_the_other_queries() {
        let backend = UppaalStrategoBackend::new(ProverConfig::default());
        let proved = |out: &str| backend.parse_result(out).unwrap_or(false);
        assert!(proved(
            "Verifying formula 1 at line 1\n -- Formula is satisfied.\n"
        ));
        for refuted in [
            "Verifying formula 1 at line 1\n -- Formula is satisfied.\nVerifying formula 2 at line 2\n -- Formula is NOT satisfied.\n",
            "Strategy found\nUnrealizable\n",
            "No Strategy found\n",
        ] {
            assert!(!proved(refuted), "{refuted}");
        }
    }

    /// The model given is the model checked, and a failed run is no proof.
    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_checks_the_given_model_and_exit_code() {
        let dir = tempfile::tempdir().unwrap();
        let executable = dir.path().join("verifyta");
        crate::provers::test_fixture::write_executable(
            &executable,
            "#!/bin/sh\n[ \"$1\" = -q ] || exit 64\necho ' -- Formula is satisfied.'\ngrep -q good \"$2\"\n",
        );
        let backend = UppaalStrategoBackend::new(ProverConfig {
            executable,
            timeout: 10,
            ..Default::default()
        });
        let good = backend.parse_string("<nta>good</nta>").await.unwrap();
        assert!(backend.verify_proof(&good).await.unwrap());
        let bad = backend.parse_string("<nta>bad</nta>").await.unwrap();
        assert!(backend.verify_proof(&bad).await.is_err());
        assert!(backend.verify_proof(&ProofState::default()).await.is_err());
    }
}
