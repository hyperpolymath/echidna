// SPDX-License-Identifier: MPL-2.0
//! Liquid Haskell refinement-types verification backend.
//!
//! Liquid Haskell extends GHC with refinement types via the
//! `LiquidHaskell` plugin (or the older standalone `liquid` tool).
//! Annotations `{-@ ... @-}` carry the refinement contracts; the plugin
//! discharges them via Z3/CVC5/Yices.
//!
//! Trust tier: Tier 3 — auto-active SMT-backed verifier; the GHC
//! compilation pipeline is the TCB.
//!
//! Invocation: `liquid <file.hs>` (standalone) or `cabal v2-build` /
//! `stack build` with the plugin attached for project-shaped inputs.
//! Output reports SAFE / UNSAFE / ERROR per file.

#![allow(dead_code)]
use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

pub struct LiquidHaskellBackend {
    config: ProverConfig,
}

impl LiquidHaskellBackend {
    pub fn new(config: ProverConfig) -> Self {
        LiquidHaskellBackend { config }
    }

    fn to_input_format(&self, state: &ProofState) -> Result<String> {
        let mut s = String::from(
            "-- SPDX-License-Identifier: MPL-2.0\n\
             {-# LANGUAGE NoImplicitPrelude #-}\n\
             module EchidnaGoal where\n\n\
             import Prelude hiding (Bool)\n\
             data Bool = True | False\n\n",
        );
        for (i, g) in state.goals.iter().enumerate() {
            let cond = self.term_to_haskell_expr(&g.target)?;
            s.push_str(&format!(
                "{{-@ goal{i} :: {{ v: Bool | v == True }} @-}}\n\
                 goal{i} :: Bool\ngoal{i} = {cond}\n"
            ));
        }
        Ok(s)
    }

    /// Render a term as a Haskell expression. A term with no Haskell form is
    /// an error: writing `True` in its place would prove a different goal.
    fn term_to_haskell_expr(&self, term: &Term) -> Result<String> {
        Ok(match term {
            Term::Const(name) | Term::Var(name) => match name.as_str() {
                "true" | "True" => "True".into(),
                "false" | "False" => "False".into(),
                _ => name.clone(),
            },
            Term::App { func, args } => {
                let f = self.term_to_haskell_expr(func)?;
                let a = args
                    .iter()
                    .map(|x| self.term_to_haskell_expr(x))
                    .collect::<Result<Vec<_>>>()?
                    .join(" ");
                format!("({} {})", f, a)
            },
            other => anyhow::bail!("Liquid Haskell: no translation for the term `{}`", other),
        })
    }

    /// Read the per-module banner, `**** LIQUID: SAFE (5 constraints checked)
    /// ****` (`RESULT: SAFE` in old releases). Every module must be safe.
    fn parse_result(&self, output: &str) -> Result<bool> {
        let banners: Vec<&str> = output
            .lines()
            .map(|l| l.trim_matches(|c: char| c == '*' || c.is_whitespace()))
            .filter_map(|l| {
                l.strip_prefix("LIQUID: ")
                    .or_else(|| l.strip_prefix("RESULT: "))
            })
            .collect();
        if banners.iter().any(|b| b.starts_with("UNSAFE")) {
            return Ok(false);
        }
        let l = output.to_lowercase();
        if l.contains("error") || l.contains("ghc:") {
            return Err(anyhow::anyhow!(
                "Liquid Haskell GHC compile error before refinement check"
            ));
        }
        let safe = |b: &&str| {
            b.strip_prefix("SAFE").is_some_and(|rest| {
                rest.is_empty() || rest.starts_with(" (") && !rest.starts_with(" (0 ")
            })
        };
        if !banners.is_empty() && banners.iter().all(safe) {
            return Ok(true);
        }
        Err(anyhow::anyhow!("Liquid Haskell inconclusive"))
    }

    /// Run Liquid Haskell on one file and read its verdict.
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
        .context("Liquid Haskell timed out")??;
        let proved = self.parse_result(&verdict::combined(&output))?;
        if proved {
            verdict::require_success("Liquid Haskell", &output)?;
        }
        Ok(proved)
    }
}

#[async_trait]
impl ProverBackend for LiquidHaskellBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::LiquidHaskell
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
            "haskell_source".into(),
            serde_json::Value::String(content.to_string()),
        );
        // Goal count = number of `{-@ ... @-}` annotation blocks.
        let n = content.matches("{-@").count().max(1);
        for i in 0..n {
            state.goals.push(Goal {
                id: format!("goal_{i}"),
                target: Term::Const("True".into()),
                hypotheses: vec![],
            });
        }
        Ok(state)
    }
    async fn apply_tactic(&self, _: &ProofState, _: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!(
            "Liquid Haskell: auto-active, no interactive tactics"
        ))
    }
    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
            return self.run_file(std::path::Path::new(path)).await;
        }
        let input = if state.metadata.contains_key("haskell_source") {
            verdict::required_source("Liquid Haskell", state, "haskell_source")?.to_string()
        } else {
            // One refined definition per goal, all in the same module.
            verdict::single_goal_states("Liquid Haskell", state)?;
            self.to_input_format(state)?
        };
        let temp = tempfile::Builder::new()
            .suffix(".hs")
            .tempfile()
            .context("temp hs")?;
        tokio::fs::write(temp.path(), input.as_bytes()).await?;
        self.run_file(temp.path()).await
    }
    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_input_format(state)
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        let suggestions = vec![
            Tactic::Custom {
                prover: "liquid-haskell".into(),
                command: "measure".into(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "liquid-haskell".into(),
                command: "data".into(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "liquid-haskell".into(),
                command: "type".into(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "liquid-haskell".into(),
                command: "predicate".into(),
                args: vec![],
            },
        ];
        Ok(crate::provers::gnn_augment_tactics(
            &self.config,
            state,
            "liquid-haskell",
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

    fn b() -> LiquidHaskellBackend {
        LiquidHaskellBackend::new(ProverConfig::default())
    }

    #[test]
    fn parse_result_safe() {
        assert!(b().parse_result("RESULT: SAFE\n").unwrap());
    }

    #[test]
    fn parse_result_unsafe() {
        assert!(!b()
            .parse_result("RESULT: UNSAFE — counter-example: x = 0")
            .unwrap());
    }

    #[test]
    fn parse_result_ghc_error() {
        let e = b().parse_result("ghc: error: Variable not in scope: foo");
        assert!(e.is_err());
    }

    #[test]
    fn parse_result_no_marker_returns_err() {
        let e = b().parse_result("totally unrelated noise");
        assert!(e.is_err());
    }

    #[tokio::test]
    async fn parse_string_counts_lh_annotations() {
        let src = "{-@ foo :: Int @-}\n{-@ bar :: Bool @-}\n{-@ baz :: () @-}\n";
        let state = b().parse_string(src).await.unwrap();
        assert_eq!(state.goals.len(), 3);
    }

    /// Banner text from `Language.Haskell.Liquid.UX.CmdLine` in the
    /// LiquidHaskell source. The tool itself was not available to run.
    #[test]
    fn verdict_needs_every_module_safe() {
        for (out, want) in [
            (
                "**** LIQUID: SAFE (5 constraints checked) ****\n",
                Some(true),
            ),
            ("**** LIQUID: UNSAFE ****\n", Some(false)),
            (
                "**** LIQUID: SAFE (5 constraints checked) ****\n**** LIQUID: UNSAFE ****\n",
                Some(false),
            ),
            ("**** LIQUID: SAFE (0 constraints checked) ****\n", None),
            // Text of the checked module, not a verdict.
            ("3 | -- result: safe\n", None),
        ] {
            assert_eq!(b().parse_result(out).ok(), want, "{out}");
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
                goal(Term::Const("True".into())),
                goal(Term::Const("False".into())),
            ],
            ..Default::default()
        };
        let hs = b().to_input_format(&s).unwrap();
        assert!(hs.contains("goal0 = True") && hs.contains("goal1 = False"));
        s.goals = vec![goal(Term::Hole("h".into()))];
        assert!(b().to_input_format(&s).is_err());
    }
}
