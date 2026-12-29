// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! MetTeL2 backend — tableau generator for arbitrary modal logics.
//!
//! MetTeL2 is a Java-based tableau-prover *generator*: it takes a
//! logic specification (axioms + connectives + modalities) and
//! synthesises a sound + complete tableau prover for that logic,
//! which it then runs against a goal formula.
//!
//! ## Why this backend exists
//!
//! ECHIDNA covers many specific modal/temporal logics through
//! dedicated backends (PRISM, Tamarin, ProVerif, Spin, NuSMV, etc.)
//! but no other backend handles *arbitrary* modal logics
//! parametrically.  MetTeL2 fills that niche: any modal logic
//! presentable in MetTeL's spec syntax becomes a usable target.
//!
//! ## Input format
//!
//! MetTeL2 takes two artefacts:
//!
//! 1. A **logic specification** (`<logic>.spec`) describing the
//!    syntax + axioms of the target logic.  The MetTeL2 distribution
//!    ships specs for K, KT, KD45, S4, S5, etc.
//! 2. An **input file** (`<input>.mt`) containing the formula(e) to
//!    decide.
//!
//! For v1 we accept the `mettel_logic` metadata key (defaults to
//! `S4`) as a logic-name selector pointing at one of the bundled
//! specs.  Custom-logic specs are out of scope for v1.
//!
//! ## Output parsing
//!
//! MetTeL2 emits one of:
//!
//! - `Provable.`  — formula provable
//! - `Not provable.`  — formula refuted (counter-model found)
//! - `Unknown.`  — tableau open at depth bound
//!
//! ## CLI invocation
//!
//! Default invocation: `java -jar mettel2.jar -s <logic>.spec -i
//! <input>.mt`.  We pipe the formula on stdin to avoid temp-file
//! plumbing.
//!
//! ## Integration tier
//!
//! Tier-5d / Phase-3.  Trust tier 2 (the *generated* tableau is
//! correct by construction, but we don't formally verify the spec).
//! Complexity 4 (JVM cold-start latency, configuration-heavy).

#![allow(dead_code)]

use super::process::{version_limit, OutputWithin};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;

use super::{tptp_output, verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

/// MetTeL2 backend (tableau generator for modal logics).
pub struct MetTeL2Backend {
    config: ProverConfig,
}

impl MetTeL2Backend {
    pub fn new(config: ProverConfig) -> Self {
        MetTeL2Backend { config }
    }

    /// Convert a `ProofState` into a MetTeL2 input.
    fn to_mettel(&self, state: &ProofState) -> Result<String> {
        let mut s = String::new();
        // Preamble: brief comment for diagnostics.
        s.push_str("// echidna -> mettel2 input\n");

        // Each axiom is a premise; the goal is the conjecture.
        // MetTeL2 input format uses formula-per-line with `.` terminator.
        for axiom in &state.context.axioms {
            s.push_str(&format!("{}.\n", axiom));
        }
        if let Some(goal) = state.goals.first() {
            s.push_str(&format!("{}.\n", goal.target));
        } else {
            s.push_str("true.\n");
        }
        Ok(s)
    }

    /// Determine the logic spec to load.
    fn logic_name(&self, state: &ProofState) -> String {
        state
            .metadata
            .get("mettel_logic")
            .and_then(|v| v.as_str())
            .unwrap_or("S4")
            .to_string()
    }

    /// Parse MetTeL2 stdout to determine proof success.
    fn parse_result(&self, output: &str) -> Result<bool> {
        self.parse_answers(output, None)
    }

    /// Verdict of a run over `formulas` formulas, or over any number when that
    /// is not known. The premises and the goal are separate formulas, so the
    /// goal is proved only when every formula got its own `Provable.` line.
    fn parse_answers(&self, output: &str, formulas: Option<usize>) -> Result<bool> {
        let count = |answer: &str| {
            output
                .lines()
                .filter(|line| line.trim().eq_ignore_ascii_case(answer))
                .count()
        };
        if count("not provable.") > 0 {
            return Ok(false);
        }
        let provable = count("provable.");
        let settled = provable > 0
            && count("unknown.") == 0
            && formulas.is_none_or(|expected| provable == expected);
        if settled {
            return Ok(true);
        }
        Err(anyhow::anyhow!(
            "MetTeL2 output inconclusive: {}",
            verdict::excerpt(output)
        ))
    }
}

#[async_trait]
impl ProverBackend for MetTeL2Backend {
    fn kind(&self) -> ProverKind {
        ProverKind::MetTeL2
    }

    async fn version(&self) -> Result<String> {
        let output = self
            .config
            .command(&self.config.executable)
            .arg("-version")
            .output_within(version_limit(self.config.timeout))
            .await
            .context("Failed to run mettel2 -version")?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let version = if !stdout.trim().is_empty() {
            stdout.lines().next().unwrap_or("mettel2").to_string()
        } else {
            stderr.lines().next().unwrap_or("mettel2").to_string()
        };
        Ok(version.trim().to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .context("Failed to read MetTeL2 input")?;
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
            "mettel_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        // Lightweight: every non-comment line becomes either an
        // axiom (all but the last) or the goal (the last).
        let mut formulas: Vec<String> = Vec::new();
        for line in content.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() || trimmed.starts_with("//") || trimmed.starts_with('#') {
                continue;
            }
            let stripped = trimmed.trim_end_matches('.').trim().to_string();
            if !stripped.is_empty() {
                formulas.push(stripped);
            }
        }
        if let Some(goal) = formulas.pop() {
            state.context.axioms.extend(formulas);
            state.goals.push(Goal {
                id: "goal_0".to_string(),
                target: Term::Const(goal),
                hypotheses: vec![],
            });
        }
        Ok(state)
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!(
            "MetTeL2 generates and runs tableau provers automatically — interactive tactics not supported"
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let logic = self.logic_name(state);
        for goal in &verdict::single_goal_states("MetTeL2", state)? {
            let output = super::process::run(
                "MetTeL2",
                self.config
                    .command(&self.config.executable)
                    .arg("-logic")
                    .arg(&logic),
                &self.to_mettel(goal)?,
                self.config.timeout + 5,
            )
            .await?;
            let formulas = goal.context.axioms.len() + 1;
            let proved = tptp_output::settle("MetTeL2", &output, |out| {
                self.parse_answers(out, Some(formulas))
            })?;
            if !proved {
                return Ok(false);
            }
        }
        Ok(true)
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_mettel(state)
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "mettel2", vec![], limit)
                .await,
        )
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
    fn test_mettel2_kind() {
        let config = ProverConfig::default();
        let backend = MetTeL2Backend::new(config);
        assert_eq!(backend.kind(), ProverKind::MetTeL2);
    }

    #[test]
    fn test_mettel2_to_mettel_basic() {
        let config = ProverConfig::default();
        let backend = MetTeL2Backend::new(config);
        let mut state = ProofState::default();
        state.context.axioms.push("[](p -> q)".to_string());
        state.goals.push(Goal {
            id: "g0".to_string(),
            target: Term::Const("[]p -> []q".to_string()),
            hypotheses: vec![],
        });
        let script = backend.to_mettel(&state).expect("to_mettel failed");
        assert!(script.contains("[](p -> q)"));
        assert!(script.contains("[]p -> []q."));
    }

    #[test]
    fn test_mettel2_to_mettel_no_goal_emits_true() {
        let config = ProverConfig::default();
        let backend = MetTeL2Backend::new(config);
        let state = ProofState::default();
        let script = backend.to_mettel(&state).expect("to_mettel failed");
        assert!(script.contains("true."));
    }

    #[test]
    fn test_mettel2_default_logic_s4() {
        let config = ProverConfig::default();
        let backend = MetTeL2Backend::new(config);
        let state = ProofState::default();
        assert_eq!(backend.logic_name(&state), "S4");
    }

    #[test]
    fn test_mettel2_logic_override() {
        let config = ProverConfig::default();
        let backend = MetTeL2Backend::new(config);
        let mut state = ProofState::default();
        state.metadata.insert(
            "mettel_logic".to_string(),
            serde_json::Value::String("KT".to_string()),
        );
        assert_eq!(backend.logic_name(&state), "KT");
    }

    #[test]
    fn test_mettel2_parse_result_provable() {
        let config = ProverConfig::default();
        let backend = MetTeL2Backend::new(config);
        let r = backend
            .parse_result("Tableau closed.\nProvable.")
            .expect("parse_result failed");
        assert!(r);
    }

    #[test]
    fn test_mettel2_parse_result_not_provable() {
        let config = ProverConfig::default();
        let backend = MetTeL2Backend::new(config);
        let r = backend
            .parse_result("Counter-model found.\nNot provable.")
            .expect("parse_result failed");
        assert!(!r);
    }

    #[test]
    fn test_mettel2_parse_result_unknown() {
        let config = ProverConfig::default();
        let backend = MetTeL2Backend::new(config);
        let r = backend.parse_result("Unknown.");
        assert!(r.is_err());
    }

    #[tokio::test]
    async fn test_mettel2_parse_string_extracts_goal_and_axioms() {
        let config = ProverConfig::default();
        let backend = MetTeL2Backend::new(config);
        let input = "[](p -> q).\n[]p.\n[]q.\n";
        let state = backend
            .parse_string(input)
            .await
            .expect("parse_string failed");
        assert_eq!(state.context.axioms.len(), 2);
        assert_eq!(state.goals.len(), 1);
    }

    #[test]
    fn verdict_whole_line() {
        let backend = MetTeL2Backend::new(ProverConfig::default());
        for (output, want) in [
            // The answers this module documents; not checked against a real run.
            ("Provable.", Some(true)),
            ("Unprovable.", None),
            ("Not provable.\nProvable.", Some(false)),
            ("Provable.\nUnknown.", None),
            ("Is it provable. or not?", None),
        ] {
            assert_eq!(backend.parse_result(output).ok(), want, "{output}");
        }
    }

    #[test]
    fn verdict_every_formula_needs_an_answer() {
        let backend = MetTeL2Backend::new(ProverConfig::default());
        assert!(backend
            .parse_answers("Provable.\nProvable.", Some(2))
            .unwrap());
        assert!(backend.parse_answers("Provable.", Some(2)).is_err());
    }

    #[tokio::test]
    async fn verdict_no_goal_is_not_a_proof() {
        let backend = MetTeL2Backend::new(ProverConfig::default());
        let error = backend.verify_proof(&ProofState::default()).await;
        assert!(error.unwrap_err().to_string().contains("no goal"));
    }
}
