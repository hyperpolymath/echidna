// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! Redlog backend — REDUCE-CAS frontend for real algebra
//!
//! Redlog is a logical extension of REDUCE that provides quantifier
//! elimination, optimisation, and decision procedures over real
//! and integer arithmetic, using CAD and virtual substitution.
//!
//! ## Why this backend exists
//!
//! Redlog is the second CAD-class backend (alongside QEPCAD-B).  It
//! has different strengths: virtual substitution beats CAD on
//! formulae with low-degree polynomials, and Redlog supports the
//! `ofsf` (ordered field standard form) and `dvfsf` (discretely
//! valued field) contexts that QEPCAD-B does not.  The pair gives
//! ECHIDNA a cross-checkable real-algebra portfolio.
//!
//! ## Input format
//!
//! Redlog runs inside REDUCE.  A typical session:
//!
//! ```text
//! load_package redlog;
//! rlset reals;
//! formula := all(x, x^2 + 1 > 0);
//! rlqe formula;
//! ;end;
//! ```
//!
//! Statements are terminated with `;` (echo) or `$` (silent).  We
//! always use `;` so the result lands on stdout.
//!
//! ## Output parsing
//!
//! `rlqe` returns either a boolean (`true` / `false`) or a
//! quantifier-free residual formula.  The Redlog/REDUCE printer
//! puts the result on its own line with a leading number:
//!
//! ```text
//! 4: true
//! ```
//!
//! We strip the "N: " prefix and classify the remainder.
//!
//! ## CLI invocation
//!
//! Either `redcsl` (CSL build) or `redpsl` (PSL build) accepts the
//! Redlog input on stdin.  Default config assumes `redcsl` is on
//! the path; override via `ProverConfig::executable`.
//!
//! ## Integration tier
//!
//! Tier-5d / Phase-3.  Trust tier 2 (parallel to QEPCAD).  Complexity
//! 3 (Redlog's virtual substitution is faster than CAD on many
//! inputs, but worst-case still doubly-exponential).

#![allow(dead_code)]

use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::io::AsyncWriteExt;
use tokio::process::Command;

use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

/// Redlog backend (REDUCE-CAS frontend for real algebra).
pub struct RedlogBackend {
    config: ProverConfig,
}

impl RedlogBackend {
    pub fn new(config: ProverConfig) -> Self {
        RedlogBackend { config }
    }

    /// Convert a `ProofState` into a Redlog session script.
    fn to_redlog(&self, state: &ProofState) -> Result<String> {
        let mut s = String::new();
        s.push_str("load_package redlog;\n");

        // Default to the reals context; override via metadata.
        let context = state
            .metadata
            .get("redlog_context")
            .and_then(|v| v.as_str())
            .unwrap_or("reals");
        s.push_str(&format!("rlset {};\n", context));

        // Build the formula: each axiom implies the goal.
        let mut formula = match state.goals.first() {
            Some(goal) => goal.target.to_string(),
            None => "true".to_string(),
        };
        // Bracket both sides: a goal with a looser connective (`equiv`) would
        // otherwise swallow the implication.
        for axiom in state.context.axioms.iter().rev() {
            formula = format!("({}) impl ({})", axiom, formula);
        }
        // These characters end the statement or comment out the rest of it, so
        // REDUCE would decide something else than the formula.
        if formula.contains([';', '$', '%', '\n']) {
            return Err(anyhow::anyhow!(
                "Redlog: `{formula}` is not a single REDUCE expression"
            ));
        }
        s.push_str(&format!("formula := {};\n", formula));

        // Apply quantifier elimination.
        s.push_str("rlqe formula;\n");
        s.push_str(";end;\n");
        Ok(s)
    }

    /// The answer is the one line that is just `true` or `false`, after an
    /// optional `N:` prompt. REDUCE reports an error and carries on, so any
    /// `*****` line makes the run an error, and so do two answers. No answer
    /// means a residual formula: not proved.
    fn parse_result(&self, output: &str) -> Result<bool> {
        if output.lines().any(|l| l.contains("*****")) {
            return Err(anyhow::anyhow!(
                "Redlog error: {}",
                verdict::excerpt(output)
            ));
        }
        let answers: Vec<&str> = output
            .lines()
            .map(|l| {
                l.trim_start_matches(|c: char| c.is_ascii_digit() || c.is_whitespace() || c == ':')
                    .trim()
            })
            .filter(|l| matches!(*l, "true" | "false"))
            .collect();
        match answers[..] {
            [] => Ok(false),
            [answer] => Ok(answer == "true"),
            _ => Err(anyhow::anyhow!("Redlog printed {} answers", answers.len())),
        }
    }

    /// Decide a state that holds exactly one goal.
    async fn verify_goal(&self, state: &ProofState) -> Result<bool> {
        let script = self.to_redlog(state)?;
        let mut child = Command::new(&self.config.executable)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .context("Failed to spawn redcsl/redpsl")?;
        {
            let stdin = child
                .stdin
                .as_mut()
                .ok_or_else(|| anyhow::anyhow!("Failed to open redcsl stdin"))?;
            stdin
                .write_all(script.as_bytes())
                .await
                .context("Failed to write Redlog script")?;
        }
        let output = child
            .wait_with_output()
            .await
            .context("Failed to wait for redcsl/redpsl")?;
        let answer = self.parse_result(&String::from_utf8_lossy(&output.stdout));
        verdict::confirmed("Redlog", &output, answer)
    }
}

#[async_trait]
impl ProverBackend for RedlogBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Redlog
    }

    async fn version(&self) -> Result<String> {
        // REDUCE prints its banner on startup; capture the first
        // non-empty stdout line.
        let mut child = Command::new(&self.config.executable)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .context("Failed to spawn redcsl/redpsl")?;
        if let Some(stdin) = child.stdin.as_mut() {
            let _ = stdin.write_all(b";end;\n").await;
        }
        let output = child
            .wait_with_output()
            .await
            .context("Failed to wait for redcsl/redpsl")?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        let first = stdout
            .lines()
            .find(|l| !l.trim().is_empty())
            .unwrap_or("redlog")
            .trim()
            .to_string();
        Ok(first)
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .context("Failed to read Redlog file")?;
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
            "redlog_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        // Read every statement. One that is not understood would change the
        // problem without the check noticing, so it is an error.
        let code = content
            .lines()
            .map(|l| l.split('%').next().unwrap_or(""))
            .collect::<Vec<_>>()
            .join(" ");
        for statement in code.split([';', '$']).map(str::trim) {
            if let Some(formula) = statement
                .strip_prefix("formula")
                .and_then(|rest| rest.trim_start().strip_prefix(":="))
            {
                state.goals.push(Goal {
                    id: format!("goal_{}", state.goals.len()),
                    target: Term::Const(formula.trim().to_string()),
                    hypotheses: vec![],
                });
            } else if let Some(context) = statement.strip_prefix("rlset ") {
                state.metadata.insert(
                    "redlog_context".to_string(),
                    serde_json::Value::String(context.trim().to_string()),
                );
            } else if !matches!(
                statement,
                "" | "end" | "load_package redlog" | "rlqe formula" | "rlqe(formula)"
            ) {
                return Err(anyhow::anyhow!(
                    "Redlog: statement `{statement}` is not supported"
                ));
            }
        }
        Ok(state)
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!(
            "Redlog is a fully automated decision procedure — interactive tactics not supported"
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // One goal per run; every one of them has to hold.
        for single in verdict::single_goal_states("Redlog", state)? {
            if !self.verify_goal(&single).await? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_redlog(state)
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        Ok(crate::provers::gnn_augment_tactics(&self.config, state, "redlog", vec![], limit).await)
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
    fn test_redlog_kind() {
        let config = ProverConfig::default();
        let backend = RedlogBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::Redlog);
    }

    #[test]
    fn test_redlog_to_redlog_basic() {
        let config = ProverConfig::default();
        let backend = RedlogBackend::new(config);
        let mut state = ProofState::default();
        state.goals.push(Goal {
            id: "g0".to_string(),
            target: Term::Const("all(x, x^2 + 1 > 0)".to_string()),
            hypotheses: vec![],
        });
        let script = backend.to_redlog(&state).expect("to_redlog failed");
        assert!(script.contains("load_package redlog"));
        assert!(script.contains("rlset reals"));
        assert!(script.contains("formula := all(x, x^2 + 1 > 0);"));
        assert!(script.contains("rlqe formula"));
    }

    #[test]
    fn test_redlog_to_redlog_no_goal_emits_true() {
        let config = ProverConfig::default();
        let backend = RedlogBackend::new(config);
        let state = ProofState::default();
        let script = backend.to_redlog(&state).expect("to_redlog failed");
        assert!(script.contains("formula := true;"));
    }

    #[test]
    fn test_redlog_parse_result_true() {
        let config = ProverConfig::default();
        let backend = RedlogBackend::new(config);
        let out = "1: rlqe loaded\n2: reals\n3: formula\n4: true\n";
        let r = backend.parse_result(out).expect("parse_result failed");
        assert!(r);
    }

    #[test]
    fn test_redlog_parse_result_false() {
        let config = ProverConfig::default();
        let backend = RedlogBackend::new(config);
        let out = "4: false\n";
        let r = backend.parse_result(out).expect("parse_result failed");
        assert!(!r);
    }

    #[test]
    fn test_redlog_parse_result_residual() {
        let config = ProverConfig::default();
        let backend = RedlogBackend::new(config);
        let out = "5: x > 0 and y > 0\n";
        let r = backend.parse_result(out).expect("parse_result failed");
        assert!(!r); // residual formula → not closed
    }

    #[test]
    fn test_redlog_parse_result_error() {
        let config = ProverConfig::default();
        let backend = RedlogBackend::new(config);
        let out = "***** Error: package not found\n";
        assert!(backend.parse_result(out).is_err());
    }

    #[tokio::test]
    async fn test_redlog_parse_string_extracts_formula() {
        let config = ProverConfig::default();
        let backend = RedlogBackend::new(config);
        let input = "load_package redlog;\nrlset reals;\nformula := x > 0;\nrlqe formula;\n";
        let state = backend
            .parse_string(input)
            .await
            .expect("parse_string failed");
        assert_eq!(state.goals.len(), 1);
    }

    /// Output of real REDUCE (CSL, rev 6657) runs.
    #[test]
    fn verdict_is_the_single_answer_line() {
        let b = RedlogBackend::new(ProverConfig::default());
        let run = |answer: &str| {
            format!("3: \nformula := true and ex x (x  + 1 < 0)\n\n4: \n{answer}\n\n5: \n")
        };
        assert!(b.parse_result(&run("true")).unwrap());
        assert!(!b.parse_result(&run("false")).unwrap());
        assert!(!b.parse_result(&run("y > 0")).unwrap());
        assert!(!b.parse_result("3: \nformula := true\n\n").unwrap());
        // REDUCE carries on after an error and answers for the old formula.
        assert!(b
            .parse_result("***** Too few right parentheses \n\n7: \ntrue\n")
            .is_err());
        assert!(b.parse_result("4: \ntrue\n\n5: \nfalse\n").is_err());
    }

    #[test]
    fn verdict_formula_reaches_reduce_whole() {
        let b = RedlogBackend::new(ProverConfig::default());
        let mut state = ProofState::default();
        state.context.axioms.push("x > 0".to_string());
        state.goals.push(Goal {
            id: "g".to_string(),
            target: Term::Const("a equiv b".to_string()),
            hypotheses: vec![],
        });
        let script = b.to_redlog(&state).unwrap();
        assert!(script.contains("formula := (x > 0) impl (a equiv b);"));
        for cut in ["true; false", "true % and false", "true $ false"] {
            state.goals[0].target = Term::Const(cut.to_string());
            assert!(b.to_redlog(&state).is_err(), "{cut}");
        }
    }

    #[tokio::test]
    async fn verdict_source_is_read_whole() {
        let b = RedlogBackend::new(ProverConfig::default());
        let source = "rlset integers;\nformula := true\n and false;\nformula := x > 0;\nend;\n";
        let state = b.parse_string(source).await.unwrap();
        assert_eq!(state.goals.len(), 2);
        assert_eq!(state.goals[0].target, Term::Const("true  and false".into()));
        assert!(b.to_redlog(&state).unwrap().contains("rlset integers;"));
        assert!(b
            .parse_string("let x = 1;\nformula := x > 0;")
            .await
            .is_err());
        assert!(b.verify_proof(&ProofState::default()).await.is_err());
    }
}
