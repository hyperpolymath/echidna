// SPDX-License-Identifier: MPL-2.0
//! GNATprove (SPARK/Ada) auto-active verification backend.
//!
//! GNATprove is the SPARK toolset's verifier — it discharges proof
//! obligations on Ada code annotated with SPARK contracts (Pre / Post /
//! Type_Invariant / Subtype_Predicate / Loop_Invariant / Loop_Variant /
//! Ghost) using a Why3-based pipeline that fans out to Z3, CVC5, Alt-Ergo.
//!
//! Pairs directly with the standing "Rust always means Rust/SPARK"
//! standard: the SPARK harness in `src/ada/spark/` already proves the
//! axiom-policy + coprocessor-tier invariants — this backend lets ECHIDNA
//! drive that toolchain (and any user SPARK project) as a regular prover.
//!
//! Trust tier: Tier 4 in the prover hierarchy — small-kernel verifier
//! with formal foundations (Why3 + Z3/CVC5/Alt-Ergo proof certificates).
//!
//! Invocation: `gnatprove -P <project.gpr> --mode=prove --report=fail`.
//! When the user passes raw SPARK source via `parse_string`, we generate
//! a minimal `.gpr` project file in a temp dir alongside the source.

#![allow(dead_code)]
use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

pub struct GNATproveBackend {
    config: ProverConfig,
}

impl GNATproveBackend {
    pub fn new(config: ProverConfig) -> Self {
        GNATproveBackend { config }
    }

    fn to_input_format(&self, state: &ProofState) -> Result<(String, String)> {
        let mut spec = String::from(
            "-- SPDX-License-Identifier: MPL-2.0\n\
             package Echidna_Goal with SPARK_Mode => On is\n",
        );
        let mut body = String::from(
            "-- SPDX-License-Identifier: MPL-2.0\n\
             package body Echidna_Goal with SPARK_Mode => On is\n",
        );
        for (i, g) in state.goals.iter().enumerate() {
            let post = self.term_to_ada_expr(&g.target)?;
            spec.push_str(&format!("   procedure Goal_{i}\n   with Post => {post};\n"));
            body.push_str(&format!(
                "   procedure Goal_{i} is\n   begin\n      null;\n   end Goal_{i};\n"
            ));
        }
        spec.push_str("end Echidna_Goal;\n");
        body.push_str("end Echidna_Goal;\n");
        Ok((spec, body))
    }

    /// Render a term as an Ada expression. A term with no Ada form is an
    /// error: writing `True` in its place would prove a different goal.
    fn term_to_ada_expr(&self, term: &Term) -> Result<String> {
        Ok(match term {
            Term::Const(name) | Term::Var(name) => name.clone(),
            Term::App { func, args } => {
                let f = self.term_to_ada_expr(func)?;
                let a = args
                    .iter()
                    .map(|x| self.term_to_ada_expr(x))
                    .collect::<Result<Vec<_>>>()?
                    .join(", ");
                format!("{}({})", f, a)
            },
            other => anyhow::bail!("GNATprove: no translation for the term `{}`", other),
        })
    }

    /// Read GNATprove's messages and its summary table (`gnatprove.out`).
    ///
    /// An unproved check is a message `file.adb:5:7: medium: ...`. The proof
    /// is complete when the table's `Total` row counts at least one check and
    /// its last column, `Unproved`, is `.`.
    fn parse_result(&self, output: &str) -> Result<bool> {
        let failed_check = |line: &str| {
            [": high: ", ": medium: ", ": low: "]
                .iter()
                .any(|severity| line.contains(severity))
        };
        if output.lines().any(failed_check) {
            return Ok(false);
        }
        if let Some(line) = output
            .lines()
            .find(|l| l.contains("error: ") || l.trim_start().starts_with("gprbuild: *** "))
        {
            anyhow::bail!("GNATprove reported an error: {}", line.trim());
        }
        let mut rows = output
            .lines()
            .skip_while(|l| !l.trim_start().starts_with("SPARK Analysis results"))
            .filter_map(|l| l.trim_start().strip_prefix("Total "));
        let (Some(total), None) = (rows.next(), rows.next()) else {
            anyhow::bail!("GNATprove inconclusive: {}", verdict::excerpt(output));
        };
        let mut cells = total.split_whitespace();
        let checks = cells.next().and_then(|c| c.parse::<u64>().ok());
        match (checks, cells.last()) {
            (Some(n), Some(unproved)) if n > 0 => Ok(unproved == "."),
            _ => anyhow::bail!("GNATprove found nothing to prove"),
        }
    }

    /// Run GNATprove on a project and read its messages and summary table.
    async fn run_project(&self, gpr: &std::path::Path) -> Result<bool> {
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout + 5),
            Command::new(&self.config.executable)
                .arg("-P")
                .arg(gpr)
                .arg("--mode=prove")
                .arg("--report=fail")
                .arg("--level=2")
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .output(),
        )
        .await
        .context("GNATprove timed out")??;
        let mut text = verdict::combined(&output);
        // `Summary logged in <dir>/gnatprove.out`
        let summary = text
            .lines()
            .filter_map(|l| l.trim().strip_prefix("Summary logged in "))
            .next_back()
            .map(PathBuf::from);
        if let Some(path) = summary {
            text.push_str(&super::bounded_read_proof_file(&path).await?);
        }
        let proved = self.parse_result(&text)?;
        if proved {
            verdict::require_success("GNATprove", &output)?;
        }
        Ok(proved)
    }
}

#[async_trait]
impl ProverBackend for GNATproveBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::GNATprove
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
            "source_path".to_string(),
            serde_json::Value::String(path.to_string_lossy().into_owned()),
        );
        Ok(state)
    }
    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut state = ProofState::default();
        state.metadata.insert(
            "spark_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        // Heuristic: scan for procedure / function declarations so the
        // count of goals reflects what GNATprove will discharge.
        let mut found = false;
        for line in content.lines() {
            let t = line.trim_start();
            for kw in &["procedure ", "function ", "package "] {
                if t.starts_with(kw) {
                    state.goals.push(Goal {
                        id: format!("goal_{}", state.goals.len()),
                        target: Term::Const("True".to_string()),
                        hypotheses: vec![],
                    });
                    found = true;
                }
            }
        }
        if !found {
            state.goals.push(Goal {
                id: "goal_0".to_string(),
                target: Term::Const("True".to_string()),
                hypotheses: vec![],
            });
        }
        Ok(state)
    }
    async fn apply_tactic(&self, _: &ProofState, _: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!(
            "GNATprove: auto-active, no interactive tactics"
        ))
    }
    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // If a project file was provided in metadata, use it.
        if let Some(gpr) = state.metadata.get("project_file").and_then(|v| v.as_str()) {
            return self.run_project(std::path::Path::new(gpr)).await;
        }
        // Otherwise: stage source + minimal .gpr in a temp dir.
        let (spec, body) = if state.metadata.contains_key("spark_source") {
            // Raw source — split into spec/body by package boundary if
            // possible, else treat the whole thing as a body.
            split_ada_source(verdict::required_source(
                "GNATprove",
                state,
                "spark_source",
            )?)
        } else {
            // One procedure per goal; the summary table covers them all.
            verdict::single_goal_states("GNATprove", state)?;
            self.to_input_format(state)?
        };
        let dir = tempfile::tempdir().context("tempdir")?;
        let gpr_path = dir.path().join("echidna_goal.gpr");
        tokio::fs::write(dir.path().join("echidna_goal.ads"), spec.as_bytes()).await?;
        tokio::fs::write(dir.path().join("echidna_goal.adb"), body.as_bytes()).await?;
        tokio::fs::write(&gpr_path, MIN_GPR.as_bytes()).await?;
        self.run_project(&gpr_path).await
    }
    async fn export(&self, state: &ProofState) -> Result<String> {
        let (spec, body) = self.to_input_format(state)?;
        Ok(format!("-- spec --\n{}\n-- body --\n{}", spec, body))
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        let suggestions = vec![
            Tactic::Custom {
                prover: "gnatprove".into(),
                command: "Pre".into(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "gnatprove".into(),
                command: "Post".into(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "gnatprove".into(),
                command: "Loop_Invariant".into(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "gnatprove".into(),
                command: "Loop_Variant".into(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "gnatprove".into(),
                command: "Type_Invariant".into(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "gnatprove".into(),
                command: "Ghost".into(),
                args: vec![],
            },
        ];
        Ok(crate::provers::gnn_augment_tactics(
            &self.config,
            state,
            "gnatprove",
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

fn split_ada_source(src: &str) -> (String, String) {
    // Split the input into a spec part (before "package body") and a body part.
    // If no body marker exists, treat the whole thing as the body and
    // synthesise a minimal spec.
    if let Some(idx) = src.find("package body") {
        (src[..idx].to_string(), src[idx..].to_string())
    } else {
        (
            "package Echidna_Goal with SPARK_Mode => On is\nend Echidna_Goal;\n".to_string(),
            src.to_string(),
        )
    }
}

const MIN_GPR: &str = "\
-- SPDX-License-Identifier: MPL-2.0
project Echidna_Goal is
   for Source_Dirs use (\".\");
   for Object_Dir  use \"obj\";
   package Compiler is
      for Default_Switches (\"Ada\") use (\"-gnat2022\", \"-gnatVa\", \"-gnateS\");
   end Compiler;
   package Prove is
      for Switches use (\"--mode=prove\", \"--level=2\", \"--report=fail\");
   end Prove;
end Echidna_Goal;
";

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_result_proved() {
        let b = GNATproveBackend::new(ProverConfig::default());
        let out = "SPARK Analysis results  Total  Flow  Provers  Justified  Unproved\n\
                   Total                       1     .  1 (100%)          .         .\n";
        assert!(b.parse_result(out).unwrap());
    }

    #[test]
    fn parse_result_unproved() {
        let b = GNATproveBackend::new(ProverConfig::default());
        let out = "echidna_goal.adb:5:7: medium: postcondition might fail\n1 unproved check(s)\n";
        assert!(!b.parse_result(out).unwrap());
    }

    #[test]
    fn parse_result_inconclusive_returns_err() {
        let b = GNATproveBackend::new(ProverConfig::default());
        assert!(b.parse_result("totally unrelated noise").is_err());
    }

    #[test]
    fn split_ada_source_with_body() {
        let src = "package Foo is\n   procedure Bar;\nend Foo;\n\
                   package body Foo is\n   procedure Bar is begin null; end Bar;\nend Foo;\n";
        let (spec, body) = split_ada_source(src);
        assert!(spec.contains("package Foo is"));
        assert!(body.starts_with("package body Foo"));
    }

    #[test]
    fn split_ada_source_body_only() {
        let (spec, body) = split_ada_source("procedure Bar is begin null; end Bar;\n");
        assert!(spec.contains("Echidna_Goal"));
        assert!(body.contains("procedure Bar"));
    }

    /// Messages and summary table as given in the SPARK User's Guide, "How to
    /// View GNATprove Output". GNATprove itself was not available to run.
    #[test]
    fn verdict_reads_messages_and_the_summary_table() {
        let b = GNATproveBackend::new(ProverConfig::default());
        let phases = "Phase 1 of 2: generation of Global contracts ...\n\
                      Phase 2 of 2: flow analysis and proof ...\n";
        let table = |total: &str| {
            format!(
                "{phases}SPARK Analysis results        Total          Flow   Interval   \
                 Provers   Justified   Unproved\n{total}\n"
            )
        };
        for (out, want) in [
            (
                table("Total          2025    1201 (59%)   .   805 (40%)     19 (1%)     ."),
                Some(true),
            ),
            (
                table("Total            12       2 (17%)   .     9 (75%)   .     1 (8%)"),
                Some(false),
            ),
            (
                table("Total             .             .   .           .   .          ."),
                None,
            ),
            (
                format!("{phases}g.adb:12:37: medium: divide by zero might fail\n"),
                Some(false),
            ),
            (
                format!("{phases}g.adb:12:37: high: postcondition might fail\n"),
                Some(false),
            ),
            // The phase banner alone is no verdict, and 10 is not 0.
            (phases.to_string(), None),
            ("10 unproved check(s)\n".to_string(), None),
        ] {
            assert_eq!(b.parse_result(&out).ok(), want, "{out}");
        }
    }

    #[test]
    fn verdict_states_every_goal_or_refuses() {
        let b = GNATproveBackend::new(ProverConfig::default());
        let goal = |target| Goal {
            id: "g".to_string(),
            target,
            hypotheses: vec![],
        };
        let mut s = ProofState {
            goals: vec![
                goal(Term::Const("True".into())),
                goal(Term::Const("False".into())),
            ],
            ..Default::default()
        };
        let (spec, _) = b.to_input_format(&s).unwrap();
        assert!(spec.contains("Post => True") && spec.contains("Post => False"));
        s.goals = vec![goal(Term::Hole("h".into()))];
        assert!(b.to_input_format(&s).is_err());
    }
}
