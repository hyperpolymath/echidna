// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! ProB backend — animator and constraint-based model checker for B,
//! Event-B, Z, TLA+, and Alloy.
//!
//! ProB is the de-facto reference tool for the B-method ecosystem.
//! It performs:
//!
//! - Constraint-based static / dynamic checking (deadlock, invariant)
//! - Bounded model checking via SAT
//! - Refinement checking against an abstract spec
//! - Animation / simulation for spec validation
//!
//! ## Why this backend exists
//!
//! Event-B and the B-method are the lingua franca of formal-methods
//! work in railway / metro signalling, satellite control, and
//! safety-critical software in regulated industries.  No other prover
//! in ECHIDNA's roster covers the B-method directly — Atelier B is
//! commercial; the open-source ProB complements ECHIDNA's free-tooling
//! posture.  TLA+ already has TLAPS / TLC; ProB adds a constraint
//! engine perspective on the same TLA+ specs.
//!
//! ## Input format
//!
//! - `.mch` / `.imp` / `.ref` — classical-B machines, implementations, refinements
//! - `.bcm` / `.eventb` — Event-B model files (Rodin output)
//! - `.tla` — TLA+ specifications (delegates to ProB's TLC subsumption)
//! - `.als` — Alloy specifications
//!
//! ## CLI invocation
//!
//! `probcli <model> -mc -p MAX_INITIALISATIONS 1` for model-check.
//! `probcli <model> -model_check` for simple model-check.
//!
//! ## Output parsing
//!
//! ProB emits status lines:
//!
//! - `Model checking complete: no error nodes found`
//! - `Counter-example found`
//! - `Deadlock found`
//! - `Result: ok | counter-example | timeout`
//!
//! See `parse_result` for the full classifier.
//!
//! ## Integration tier
//!
//! Tier-5j / Phase-4.  Trust tier 2 (constraint-based BMC; widely
//! validated against Atelier-B for railway certification).
//! Complexity 3 (B-method semantics + constraint engine).

#![allow(dead_code)]

use super::process::{version_limit, OutputWithin};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::{Path, PathBuf};
use tokio::process::Command;

use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

/// ProB backend for B / Event-B model checking.
pub struct ProBBackend {
    config: ProverConfig,
}

impl ProBBackend {
    pub fn new(config: ProverConfig) -> Self {
        ProBBackend { config }
    }

    /// Render a `ProofState` into a minimal classical-B machine
    /// definition.  ProB is happy to ingest classical-B even when the
    /// underlying model is Event-B; we use B as the lowest-common
    /// denominator.
    fn to_b_machine(state: &ProofState) -> String {
        let mut b = String::new();
        b.push_str("MACHINE EchidnaProblem\n");
        if !state.context.axioms.is_empty() {
            b.push_str("PROPERTIES\n  ");
            let joined = state.context.axioms.to_vec().join(" &\n  ");
            b.push_str(&joined);
            b.push('\n');
        }
        if let Some(goal) = state.goals.first() {
            b.push_str("ASSERTIONS\n  ");
            b.push_str(&goal.target.to_string());
            b.push('\n');
        }
        b.push_str("END\n");
        b
    }

    /// Verdict of a `probcli` model-checking run.
    ///
    /// ProB answers `No counter example Found, not all states visited` when it
    /// stops at a limit; only a complete search is a proof. It exits 0 even
    /// when it finds a counterexample.
    fn parse_result(output: &str) -> Result<bool> {
        // probcli colours its verdicts even when the output is not a terminal.
        let plain = output
            .replace("\u{1b}[31m", "")
            .replace("\u{1b}[32m", "")
            .replace("\u{1b}[0m", "");
        let refuted = [
            "*** counter example found ***",
            "counter-example found",
            "counterexample found",
            "deadlock found",
            "invariant violated",
            "assertion violation",
        ];
        if plain.lines().any(|l| {
            let line = l.trim().to_ascii_lowercase();
            refuted.iter().any(|m| line.starts_with(m))
        }) {
            return Ok(false);
        }
        let failed =
            plain.contains("*** error occurred ***") || plain.contains("! model_check_incomplete");
        if !failed
            && (verdict::has_line(&plain, "No counter example found. ALL states visited.")
                || verdict::has_line(&plain, "Model checking complete: no error nodes found"))
        {
            return Ok(true);
        }
        Err(anyhow::anyhow!(
            "ProB output inconclusive: {}",
            verdict::excerpt(&plain)
        ))
    }

    /// Model-check a B machine without a limit on states and read the verdict.
    async fn run_probcli(&self, machine: &Path, text: &str) -> Result<bool> {
        let mut cmd = Command::new(&self.config.executable);
        cmd.arg(machine).arg("-model_check");
        // A machine without operations stops after initialisation by design.
        if !text.contains("OPERATIONS") && !text.contains("EVENTS") {
            cmd.arg("-nodead");
        }
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout),
            cmd.kill_on_drop(true).output(),
        )
        .await
        .map_err(|_| anyhow::anyhow!("ProB timed out after {} seconds", self.config.timeout))?
        .context("Failed to run probcli")?;
        let proved = Self::parse_result(&verdict::combined(&output))?;
        if proved {
            verdict::require_success("ProB", &output)?;
        }
        Ok(proved)
    }
}

#[async_trait]
impl ProverBackend for ProBBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::ProB
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("-version")
            .output_within(version_limit(self.config.timeout))
            .await
            .context("Failed to run probcli -version")?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let version = if !stdout.is_empty() {
            stdout.lines().next().unwrap_or("probcli").to_string()
        } else {
            stderr.lines().next().unwrap_or("probcli").to_string()
        };
        Ok(version.trim().to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .context("Failed to read ProB input")?;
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
            "prob_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );

        // Walk classical-B / Event-B section markers and capture
        // contents into either axioms (PROPERTIES, INVARIANT, AXIOMS)
        // or the goal (ASSERTIONS, THEOREMS).
        #[derive(PartialEq)]
        enum Section {
            None,
            Property,
            Goal,
        }
        let mut section = Section::None;
        for line in content.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            match trimmed.to_ascii_uppercase().as_str() {
                "PROPERTIES" | "INVARIANT" | "AXIOMS" => {
                    section = Section::Property;
                    continue;
                },
                "ASSERTIONS" | "THEOREMS" => {
                    section = Section::Goal;
                    continue;
                },
                "END" | "OPERATIONS" | "EVENTS" | "VARIABLES" | "MACHINE" | "MODEL" => {
                    section = Section::None;
                    continue;
                },
                _ => {},
            }
            if trimmed.starts_with("MACHINE") || trimmed.starts_with("MODEL") {
                section = Section::None;
                continue;
            }
            match section {
                Section::Property => state.context.axioms.push(trimmed.to_string()),
                Section::Goal => state.goals.push(Goal {
                    id: format!("goal_{}", state.goals.len()),
                    target: Term::Const(trimmed.to_string()),
                    hypotheses: vec![],
                }),
                Section::None => {},
            }
        }
        Ok(state)
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!(
            "ProB is fully automated — interactive tactics not supported"
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let tmp_dir = tempfile::tempdir().context("ProB: temporary directory")?;
        let machine = tmp_dir.path().join("EchidnaProblem.mch");
        if state.metadata.contains_key("prob_source") {
            let source = verdict::required_source("ProB", state, "prob_source")?;
            if !["ASSERTIONS", "THEOREMS", "INVARIANT", "INVARIANTS"]
                .iter()
                .any(|clause| source.split_whitespace().any(|word| word == *clause))
            {
                return Err(anyhow::anyhow!(
                    "ProB: the machine states no invariant and no assertion"
                ));
            }
            if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
                return self.run_probcli(Path::new(path), source).await;
            }
            tokio::fs::write(&machine, source)
                .await
                .context("ProB: writing machine")?;
            return self.run_probcli(&machine, source).await;
        }
        for single in verdict::single_goal_states("ProB", state)? {
            let text = Self::to_b_machine(&single);
            tokio::fs::write(&machine, &text)
                .await
                .context("ProB: writing machine")?;
            if !self.run_probcli(&machine, &text).await? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        Ok(Self::to_b_machine(state))
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        Ok(crate::provers::gnn_augment_tactics(&self.config, state, "prob", vec![], limit).await)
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
    fn test_prob_kind() {
        let config = ProverConfig::default();
        let backend = ProBBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::ProB);
    }

    #[test]
    fn test_prob_to_b_machine_includes_assertions() {
        let mut state = ProofState::default();
        state.context.axioms.push("x : NAT".to_string());
        state.goals.push(Goal {
            id: "goal_0".to_string(),
            target: Term::Const("x >= 0".to_string()),
            hypotheses: vec![],
        });
        let machine = ProBBackend::to_b_machine(&state);
        assert!(machine.contains("MACHINE EchidnaProblem"));
        assert!(machine.contains("PROPERTIES"));
        assert!(machine.contains("ASSERTIONS"));
        assert!(machine.contains("x >= 0"));
        assert!(machine.contains("END"));
    }

    #[test]
    fn test_prob_parse_result_no_errors() {
        assert!(
            ProBBackend::parse_result("Model checking complete: no error nodes found")
                .expect("parse")
        );
    }

    #[test]
    fn test_prob_parse_result_counterexample() {
        assert!(!ProBBackend::parse_result("Counter-example found at depth 3").expect("parse"));
    }

    #[test]
    fn test_prob_parse_result_deadlock() {
        assert!(!ProBBackend::parse_result("Deadlock found in state s_42").expect("parse"));
    }

    #[test]
    fn test_prob_parse_result_inconclusive_errors() {
        assert!(ProBBackend::parse_result("warning: nothing happened").is_err());
    }

    #[tokio::test]
    async fn test_prob_parse_string_extracts_b_sections() {
        let config = ProverConfig::default();
        let backend = ProBBackend::new(config);
        let b = "MACHINE Foo\nPROPERTIES\n  x : NAT\n  y : NAT\nASSERTIONS\n  x + y >= 0\nEND\n";
        let state = backend.parse_string(b).await.expect("parse_string");
        assert_eq!(state.context.axioms.len(), 2);
        assert_eq!(state.goals.len(), 1);
    }

    /// Output copied from real runs of probcli 1.15.0 (colour codes included).
    #[test]
    fn verdict_needs_a_complete_search() {
        let proved = |out: &str| ProBBackend::parse_result(out).unwrap_or(false);
        assert!(proved(
            "ALL OPERATIONS COVERED\nStates analysed: 3\nTransitions fired: 4\n\u{1b}[32mNo counter example found. ALL states visited.\u{1b}[0m\n"
        ));
        for refuted in [
            "States analysed: 20\nTransitions fired: 21\nNo counter example Found, not all states visited\n! *** warning occurred ***\n! model_check_incomplete\n",
            "\u{1b}[31m*** COUNTER EXAMPLE FOUND ***\u{1b}[0m\n\nassertion_violation\n! *** error occurred ***\n! assertion_violation\n",
            "No counterexample in the first 5 states\n",
        ] {
            assert!(!proved(refuted), "{refuted}");
        }
    }

    /// Against the real ProB; skipped where it is not installed.
    #[tokio::test]
    async fn verdict_real_prob() {
        let backend = ProBBackend::new(ProverConfig {
            executable: PathBuf::from("probcli"),
            timeout: 30,
            ..Default::default()
        });
        let goal = |target: &str| Goal {
            id: "g".to_string(),
            target: Term::Const(target.to_string()),
            hypotheses: vec![],
        };
        let mut state = ProofState::default();
        state.goals.push(goal("1 = 1"));
        match backend.verify_proof(&state).await {
            Err(e) if format!("{e:#}").contains("No such file") => {
                eprintln!("probcli not installed, skipping");
                return;
            },
            answer => assert!(answer.unwrap()),
        }
        state.goals.push(goal("1 = 2"));
        assert!(!backend.verify_proof(&state).await.unwrap());
        let source = "MACHINE M\nCONSTANTS c\nPROPERTIES c=1\nASSERTIONS\n  c=1; c=2\nEND\n";
        let state = backend.parse_string(source).await.unwrap();
        assert!(!backend.verify_proof(&state).await.unwrap());
        let state = backend.parse_string("MACHINE M\nEND\n").await.unwrap();
        assert!(backend.verify_proof(&state).await.is_err());
    }
}
