// SPDX-License-Identifier: MPL-2.0
//! Stainless (Scala / Inox) refinement-types verification backend.
//!
//! Stainless verifies Scala programs against refinement-type contracts:
//! `require` (precondition), `ensuring` (postcondition), `decreases`
//! (termination measure), `@invariant` (class invariant).  Discharges
//! obligations via Inox + Z3/CVC5 backends.
//!
//! Trust tier: Tier 3 — auto-active verifier with SMT-backed proofs but
//! a much larger TCB than small-kernel ITPs.  The Scala/JVM toolchain is
//! itself a non-trivial dependency.
//!
//! Invocation: `stainless <file.scala>` (or `sbt stainlessCompile` for
//! larger projects).  Output contains "valid" / "invalid" / "unknown"
//! per verification condition.

#![allow(dead_code)]
use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

pub struct StainlessBackend {
    config: ProverConfig,
}

impl StainlessBackend {
    pub fn new(config: ProverConfig) -> Self {
        StainlessBackend { config }
    }

    fn to_input_format(&self, state: &ProofState) -> Result<String> {
        let mut s = String::from(
            "// SPDX-License-Identifier: MPL-2.0\n\
             import stainless.lang._\n\
             import stainless.annotation._\n\n\
             object EchidnaGoal {\n",
        );
        for (i, g) in state.goals.iter().enumerate() {
            let cond = self.term_to_scala_expr(&g.target)?;
            s.push_str(&format!(
                "  def goal{i}: Boolean = {{ {cond} }}.ensuring(_ == true)\n"
            ));
        }
        s.push_str("}\n");
        Ok(s)
    }

    /// Render a term as a Scala expression. A term with no Scala form is an
    /// error: writing `true` in its place would prove a different goal.
    fn term_to_scala_expr(&self, term: &Term) -> Result<String> {
        Ok(match term {
            Term::Const(name) | Term::Var(name) => match name.as_str() {
                "true" | "True" => "true".into(),
                "false" | "False" => "false".into(),
                _ => name.clone(),
            },
            Term::App { func, args } => {
                let f = self.term_to_scala_expr(func)?;
                let a = args
                    .iter()
                    .map(|x| self.term_to_scala_expr(x))
                    .collect::<Result<Vec<_>>>()?
                    .join(", ");
                format!("{}({})", f, a)
            },
            other => anyhow::bail!("Stainless: no translation for the term `{}`", other),
        })
    }

    /// Read the last row of the summary table, for example
    /// `║ total: 19   valid: 17   (3 from cache) invalid: 2    unknown: 0 ║`.
    /// Proved means at least one condition and every one of them valid.
    fn parse_result(&self, output: &str) -> Result<bool> {
        let l = output.to_lowercase();
        if l.contains("=> invalid") || l.contains("counter-example") || l.contains("counterexample")
        {
            return Ok(false);
        }
        let count = |line: &str, key: &str| -> Option<u64> {
            let mut words = line.split_whitespace();
            words.by_ref().find(|w| *w == key)?;
            words.next()?.parse().ok()
        };
        let mut totals = output.lines().filter(|line| {
            line.trim_start().starts_with('[')
                && line
                    .split_once('║')
                    .is_some_and(|(_, row)| row.trim_start().starts_with("total:"))
        });
        let (Some(row), None) = (totals.next(), totals.next()) else {
            return Err(anyhow::anyhow!(
                "Stainless inconclusive: {}",
                verdict::excerpt(output)
            ));
        };
        match (
            count(row, "total:"),
            count(row, "valid:"),
            count(row, "invalid:"),
            count(row, "unknown:"),
        ) {
            (Some(0), ..) => Err(anyhow::anyhow!("Stainless found nothing to verify")),
            (Some(total), Some(valid), Some(0), Some(0)) => Ok(total == valid),
            (Some(_), Some(_), Some(_), Some(_)) => Ok(false),
            _ => Err(anyhow::anyhow!("Stainless: unreadable summary `{}`", row)),
        }
    }

    /// Run Stainless on one file and read its verdict.
    async fn run_file(&self, path: &std::path::Path) -> Result<bool> {
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout + 30),
            Command::new(&self.config.executable)
                .arg(path)
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .output(),
        )
        .await
        .context("Stainless timed out")??;
        let proved = self.parse_result(&verdict::combined(&output))?;
        if proved {
            verdict::require_success("Stainless", &output)?;
        }
        Ok(proved)
    }
}

#[async_trait]
impl ProverBackend for StainlessBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Stainless
    }
    async fn version(&self) -> Result<String> {
        let o = Command::new(&self.config.executable)
            .arg("--version")
            .output()
            .await?;
        Ok(String::from_utf8_lossy(&o.stdout)
            .lines()
            .next()
            .unwrap_or("unknown")
            .to_string())
    }
    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path).await?;
        let mut state = self.parse_string(&content).await?;
        state.metadata.insert(
            "source_path".into(),
            serde_json::Value::String(path.to_string_lossy().into_owned()),
        );
        Ok(state)
    }
    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut state = ProofState::default();
        state.metadata.insert(
            "scala_source".into(),
            serde_json::Value::String(content.to_string()),
        );
        // Goal count = number of `def` declarations + number of explicit
        // `ensuring(` blocks (best-effort heuristic).
        let defs = content.matches("def ").count();
        let ensures = content.matches("ensuring(").count();
        let n = (defs + ensures).max(1);
        for i in 0..n {
            state.goals.push(Goal {
                id: format!("goal_{i}"),
                target: Term::Const("true".into()),
                hypotheses: vec![],
            });
        }
        Ok(state)
    }
    async fn apply_tactic(&self, _: &ProofState, _: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!(
            "Stainless: auto-active, no interactive tactics"
        ))
    }
    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
            return self.run_file(std::path::Path::new(path)).await;
        }
        let input = if state.metadata.contains_key("scala_source") {
            verdict::required_source("Stainless", state, "scala_source")?.to_string()
        } else {
            // One function per goal; the summary row covers them all.
            verdict::single_goal_states("Stainless", state)?;
            self.to_input_format(state)?
        };
        let temp = tempfile::Builder::new()
            .suffix(".scala")
            .tempfile()
            .context("temp scala")?;
        tokio::fs::write(temp.path(), input.as_bytes()).await?;
        self.run_file(temp.path()).await
    }
    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_input_format(state)
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        let suggestions = vec![
            Tactic::Custom {
                prover: "stainless".into(),
                command: "require".into(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "stainless".into(),
                command: "ensuring".into(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "stainless".into(),
                command: "decreases".into(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "stainless".into(),
                command: "invariant".into(),
                args: vec![],
            },
        ];
        Ok(crate::provers::gnn_augment_tactics(
            &self.config,
            state,
            "stainless",
            suggestions,
            limit,
        )
        .await)
    }
    async fn search_theorems(&self, _: &str) -> Result<Vec<String>> {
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

    fn b() -> StainlessBackend {
        StainlessBackend::new(ProverConfig::default())
    }

    #[test]
    fn parse_result_valid() {
        assert!(b()
            .parse_result("[  Info  ] ║ total: 1 valid: 1 (0 from cache) invalid: 0 unknown: 0 ║\n")
            .unwrap());
    }

    #[test]
    fn parse_result_invalid() {
        assert!(!b()
            .parse_result("VC invalid: counter-example found\n")
            .unwrap());
    }

    #[test]
    fn parse_result_unknown_returns_err() {
        assert!(b().parse_result("unknown — solver gave up").is_err());
    }

    #[test]
    fn input_format_includes_imports() {
        let mut state = ProofState::default();
        state.goals.push(Goal {
            id: "g".into(),
            target: Term::Const("true".into()),
            hypotheses: vec![],
        });
        let s = b().to_input_format(&state).unwrap();
        assert!(s.contains("import stainless.lang._"));
        assert!(s.contains("import stainless.annotation._"));
        assert!(s.contains("ensuring"));
    }

    #[tokio::test]
    async fn parse_string_counts_defs() {
        let src = "def foo = 1\ndef bar = 2\ndef baz = 3\n";
        let state = b().parse_string(src).await.unwrap();
        assert_eq!(state.goals.len(), 3);
    }

    /// Output format from the Stainless documentation, "Verifying and
    /// Compiling Examples". Stainless itself was not available to run.
    #[test]
    fn verdict_reads_the_summary_row() {
        let row = |s: &str| format!("[  Info  ] ║ {s}  time:    0,81   ║\n");
        for (out, want) in [
            (
                row("total: 19   valid: 19   (3 from cache, 6 trivial) invalid: 0    unknown: 0"),
                Some(true),
            ),
            (
                row("total: 19   valid: 17   (3 from cache, 6 trivial) invalid: 2    unknown: 0"),
                Some(false),
            ),
            (
                row("total: 2    valid: 1    invalid: 0    unknown: 1"),
                Some(false),
            ),
            (
                row("total: 0    valid: 0    invalid: 0    unknown: 0"),
                None,
            ),
            ("[  Info  ] Verified: 3 / 19\n".to_string(), None),
            (
                "[Warning ] test.scala:3:13:  => INVALID\n".to_string(),
                Some(false),
            ),
            (
                "[ Error  ] value verified is not a member of Int\n".to_string(),
                None,
            ),
        ] {
            assert_eq!(b().parse_result(&out).ok(), want, "{out}");
        }
    }

    #[test]
    fn verdict_states_every_goal_or_refuses() {
        let goal = |target| Goal {
            id: "g".to_string(),
            target,
            hypotheses: vec![],
        };
        let mut s = ProofState {
            goals: vec![
                goal(Term::Const("true".into())),
                goal(Term::Const("false".into())),
            ],
            ..Default::default()
        };
        let scala = b().to_input_format(&s).unwrap();
        assert!(scala.contains("goal0: Boolean = { true }"));
        assert!(scala.contains("goal1: Boolean = { false }"));
        s.goals = vec![goal(Term::Hole("h".into()))];
        assert!(b().to_input_format(&s).is_err());
    }
}
