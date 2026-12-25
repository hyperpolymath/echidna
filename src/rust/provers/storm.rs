// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! STORM backend — high-performance probabilistic model checker.
//!
//! STORM is the modern successor to PRISM in research benchmarks: a
//! C++ rewrite with better symbolic engines (DD-, sparse-, hybrid-),
//! tight integration with JANI, and SOTA performance on probabilistic
//! and statistical model checking.
//!
//! ## Why this backend exists
//!
//! ECHIDNA already has PRISM as a probabilistic model-checker
//! frontend.  STORM is preferred for:
//!
//! - JANI input (interoperable with mcsta, modest-checker, EPMC, …)
//! - DFT (Dynamic Fault Tree) analysis
//! - Conditional probability queries
//! - Counterexample generation
//!
//! STORM and PRISM are kept distinct so the corpus tracker sees them
//! as separate solvers — their result distributions diverge enough
//! to be useful as an internal cross-check.
//!
//! ## Input format
//!
//! - PRISM `.pm` model files (legacy, supported)
//! - JANI `.jani` model files (preferred)
//! - DFT `.dft` files (Storm-only)
//!
//! Property files use either PRISM property syntax or PCTL/CSL embedded
//! in JANI.
//!
//! ## CLI invocation
//!
//! `storm --jani <model> --prop <pctl-file>` (JANI workflow).
//! `storm --prism <model> --prop <prop>` (PRISM workflow).
//!
//! ## Output parsing
//!
//! STORM writes verdict lines like:
//!
//! - `Result (for initial states): true|false`
//! - `Result (for initial states): 0.0234`
//! - `Property satisfied`
//!
//! For probabilistic results, the goal-side comparator (e.g.
//! `P>=0.95 [F goal]`) is responsible for the boolean reduction —
//! Storm itself reports the numerical value.  We treat any reported
//! value as "the model has been checked" and rely on the goal text
//! being a boolean property.
//!
//! ## Integration tier
//!
//! Tier-5i / Phase-4.  Trust tier 2 (DD/symbolic engines, no
//! certificate output).  Complexity 3 (numerical fixed-point
//! computation; well-understood).

#![allow(dead_code)]

use super::process::{version_limit, OutputWithin};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::{Path, PathBuf};
use tokio::process::Command;

use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

/// STORM backend for probabilistic model checking.
pub struct StormBackend {
    config: ProverConfig,
}

impl StormBackend {
    pub fn new(config: ProverConfig) -> Self {
        StormBackend { config }
    }

    /// Render a `ProofState` into a JANI-shaped placeholder for STORM
    /// to ingest via stdin.
    ///
    /// The serializer emits a minimal JANI envelope wrapping each
    /// declared axiom as a model snippet and the goal as the property
    /// query.  Real STORM workloads should use `parse_file` against an
    /// existing `.jani` / `.pm` source — `to_jani` is for round-trip
    /// regression only.
    fn to_jani(state: &ProofState) -> String {
        let mut jani = String::new();
        jani.push_str("{\n");
        jani.push_str("  \"jani-version\": 1,\n");
        jani.push_str("  \"name\": \"echidna_problem\",\n");
        jani.push_str("  \"type\": \"dtmc\",\n");
        jani.push_str("  \"actions\": [],\n");
        jani.push_str("  \"variables\": [],\n");
        jani.push_str("  \"properties\": [\n");
        if let Some(goal) = state.goals.first() {
            jani.push_str(&format!(
                "    {{ \"name\": \"goal\", \"expression\": \"{}\" }}\n",
                goal.target.to_string().replace('"', "\\\"")
            ));
        }
        jani.push_str("  ],\n");
        jani.push_str("  \"automata\": [\n    { \"name\": \"main\", \"locations\": [{\"name\":\"loc\"}], \"initial-locations\": [\"loc\"], \"edges\": [] }\n");
        jani.push_str("  ],\n");
        jani.push_str("  \"system\": { \"elements\": [{\"automaton\": \"main\"}] },\n");
        jani.push_str("  \"axioms\": [\n");
        for (i, axiom) in state.context.axioms.iter().enumerate() {
            let comma = if i + 1 < state.context.axioms.len() {
                ","
            } else {
                ""
            };
            jani.push_str(&format!(
                "    \"{}\"{}\n",
                axiom.replace('"', "\\\""),
                comma
            ));
        }
        jani.push_str("  ]\n");
        jani.push_str("}\n");
        jani
    }

    /// Verdict of a STORM run: every `Result (for initial states):` line must
    /// say `true`. A number answers a `P=?` query, which claims nothing.
    fn parse_result(output: &str) -> Result<bool> {
        let values: Vec<&str> = output
            .lines()
            .filter_map(|l| l.trim().strip_prefix("Result (for initial states):"))
            .map(str::trim)
            .collect();
        if values.contains(&"false") {
            return Ok(false);
        }
        if values.is_empty() || values.iter().any(|v| *v != "true") {
            return Err(anyhow::anyhow!(
                "STORM output inconclusive: {}",
                verdict::excerpt(output)
            ));
        }
        Ok(true)
    }

    /// The model part of a source, without the property lines that
    /// `parse_string` turned into goals.
    fn model_text(source: &str, state: &ProofState) -> String {
        let goals: Vec<String> = state.goals.iter().map(|g| g.target.to_string()).collect();
        source
            .lines()
            .filter(|l| !goals.iter().any(|g| g == l.trim()))
            .collect::<Vec<_>>()
            .join("\n")
    }

    /// Check one property of a model file and read the verdict.
    async fn check_property(&self, model: &Path, jani: bool, property: &str) -> Result<bool> {
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout),
            Command::new(&self.config.executable)
                .arg(if jani { "--jani" } else { "--prism" })
                .arg(model)
                .arg("--prop")
                .arg(property)
                .kill_on_drop(true)
                .output(),
        )
        .await
        .map_err(|_| anyhow::anyhow!("STORM timed out after {} seconds", self.config.timeout))?
        .context("Failed to run storm")?;
        let proved = Self::parse_result(&verdict::combined(&output))?;
        if proved {
            verdict::require_success("STORM", &output)?;
        }
        Ok(proved)
    }
}

#[async_trait]
impl ProverBackend for StormBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Storm
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("--version")
            .output_within(version_limit(self.config.timeout))
            .await
            .context("Failed to run storm --version")?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        Ok(stdout.lines().next().unwrap_or("storm").trim().to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .context("Failed to read STORM input")?;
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
            "storm_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        // PRISM-format extraction: lines starting with `//`, `module`,
        // or property prefixes `P=?` / `Pmin=?` / `Pmax=?` / `R=?` /
        // `S=?` are captured.  This is intentionally simple — STORM
        // re-parses the source itself.
        for line in content.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() || trimmed.starts_with("//") {
                continue;
            }
            if trimmed.starts_with("P=?")
                || trimmed.starts_with("Pmin=?")
                || trimmed.starts_with("Pmax=?")
                || trimmed.starts_with("R=?")
                || trimmed.starts_with("S=?")
                || trimmed.starts_with("P>=")
                || trimmed.starts_with("P<=")
            {
                state.goals.push(Goal {
                    id: format!("goal_{}", state.goals.len()),
                    target: Term::Const(trimmed.to_string()),
                    hypotheses: vec![],
                });
            } else if trimmed.starts_with("module ")
                || trimmed.starts_with("formula ")
                || trimmed.starts_with("dtmc")
                || trimmed.starts_with("ctmc")
                || trimmed.starts_with("mdp")
            {
                state.context.axioms.push(trimmed.to_string());
            }
        }
        Ok(state)
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!(
            "STORM is fully automated — interactive tactics not supported"
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let tmp_dir = tempfile::tempdir().context("STORM: temporary directory")?;
        let model_file = tmp_dir.path().join("model");
        // Check the model that was given. The JANI export carries the goals
        // but not the model, so its verdict would be about an empty system.
        let has_source = state.metadata.contains_key("storm_source");
        if !has_source && !state.context.axioms.is_empty() {
            return Err(anyhow::anyhow!(
                "STORM: the model cannot be rebuilt from its axioms; supply the source"
            ));
        }
        for single in verdict::single_goal_states("STORM", state)? {
            let (model, jani) = if has_source {
                let source = verdict::required_source("STORM", state, "storm_source")?;
                (
                    Self::model_text(source, state),
                    source.trim_start().starts_with('{'),
                )
            } else {
                (Self::to_jani(&single), true)
            };
            tokio::fs::write(&model_file, model)
                .await
                .context("STORM: writing model")?;
            let property = single.goals[0].target.to_string();
            if !self.check_property(&model_file, jani, &property).await? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        Ok(Self::to_jani(state))
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        Ok(crate::provers::gnn_augment_tactics(&self.config, state, "storm", vec![], limit).await)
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
    fn test_storm_kind() {
        let config = ProverConfig::default();
        let backend = StormBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::Storm);
    }

    #[test]
    fn test_storm_to_jani_emits_minimal_envelope() {
        let mut state = ProofState::default();
        state.goals.push(Goal {
            id: "goal_0".to_string(),
            target: Term::Const("P>=0.95 [F done]".to_string()),
            hypotheses: vec![],
        });
        let jani = StormBackend::to_jani(&state);
        assert!(jani.contains("\"jani-version\": 1"));
        assert!(jani.contains("\"properties\""));
        assert!(jani.contains("P>=0.95 [F done]"));
    }

    #[test]
    fn test_storm_parse_result_satisfied() {
        assert!(StormBackend::parse_result(
            "Result (for initial states): true\nTime for model checking: 0.01s",
        )
        .expect("parse"));
    }

    #[test]
    fn test_storm_parse_result_violated() {
        assert!(
            !StormBackend::parse_result("Result (for initial states): false\n",).expect("parse")
        );
    }

    #[test]
    fn test_storm_parse_result_unknown_errors() {
        assert!(StormBackend::parse_result("ERROR: parser failed").is_err());
    }

    #[tokio::test]
    async fn test_storm_parse_string_extracts_prism_module_and_property() {
        let config = ProverConfig::default();
        let backend = StormBackend::new(config);
        let prism = "dtmc\nmodule foo end\nP>=0.5 [F done]\n";
        let state = backend.parse_string(prism).await.expect("parse_string");
        assert!(!state.context.axioms.is_empty());
        assert_eq!(state.goals.len(), 1);
    }

    /// `Result (for initial states): <value>` is the line the "Running Storm"
    /// page of stormchecker.org shows. Not run against the real prover.
    #[test]
    fn verdict_only_the_result_line_counts() {
        let proved = |out: &str| StormBackend::parse_result(out).unwrap_or(false);
        assert!(proved("Result (for initial states): true\n"));
        for refuted in [
            "Result (for initial states): true\nResult (for initial states): false\n",
            "Result (for initial states): 0.6099104835\n",
            "Loading model bayes.pm\n",
            "Model checking property \"yes\" ...\n",
            "Property satisfied: unknown\n",
        ] {
            assert!(!proved(refuted), "{refuted}");
        }
    }

    /// Every goal is checked, on the model that was given.
    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_every_goal_on_the_given_model() {
        let dir = tempfile::tempdir().unwrap();
        let executable = dir.path().join("storm");
        crate::provers::test_fixture::write_executable(
            &executable,
            "#!/bin/sh\n[ \"$1\" = --prism ] || exit 64\ngrep -q 'module m' \"$2\" || exit 65\ncase \"$4\" in *good*) r=true;; *) r=false;; esac\necho \"Result (for initial states): $r\"\n",
        );
        let backend = StormBackend::new(ProverConfig {
            executable,
            timeout: 10,
            ..Default::default()
        });
        let check = |props: &str| format!("dtmc\nmodule m\nendmodule\n{props}");
        let good = backend
            .parse_string(&check("P>=1 [F \"good\"]"))
            .await
            .unwrap();
        assert!(backend.verify_proof(&good).await.unwrap());
        let mixed = backend
            .parse_string(&check("P>=1 [F \"good\"]\nP>=1 [F \"other\"]"))
            .await
            .unwrap();
        assert!(!backend.verify_proof(&mixed).await.unwrap());
        assert!(backend.verify_proof(&ProofState::default()).await.is_err());
    }
}
