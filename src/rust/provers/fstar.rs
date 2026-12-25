// SPDX-License-Identifier: MPL-2.0

//! F* (F-star) backend -- dependent types with effects
//!
//! F* is a proof-oriented programming language with dependent types and
//! a sophisticated effect system. Used in Project Everest/HACL* for
//! verified cryptography.

#![allow(dead_code)]

use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};
use crate::types::{Effect, TypeInfo};

/// F* backend
pub struct FStarBackend {
    config: ProverConfig,
}

impl FStarBackend {
    pub fn new(config: ProverConfig) -> Self {
        FStarBackend { config }
    }

    fn to_input_format(&self, state: &ProofState) -> Result<String> {
        let mut input = String::from("module Echidna.Export\n\n");
        for (i, axiom) in state.context.axioms.iter().enumerate() {
            input.push_str(&format!("assume val axiom_{} : {}\n", i, axiom));
        }
        // Emit definitions with effect and refinement annotations from TypeInfo
        for def in &state.context.definitions {
            let effect_str = def
                .type_info
                .as_ref()
                .map(Self::effect_to_fstar)
                .unwrap_or_default();
            let refinement_str = def
                .type_info
                .as_ref()
                .and_then(|ti| ti.refinement.as_ref())
                .map(|pred| format!("{{v:{} | {}}}", def.ty, pred))
                .unwrap_or_else(|| format!("{}", def.ty));
            input.push_str(&format!(
                "val {} : {}{}\n",
                def.name, effect_str, refinement_str
            ));
        }
        // A `val` alone is an assumption; the empty proof of a squashed type is
        // an obligation F* has to discharge.
        for (i, goal) in state.goals.iter().enumerate() {
            input.push_str(&format!("\nlet goal_{i} : squash ({}) = ()\n", goal.target));
        }
        Ok(input)
    }

    /// Convert effect row from [`TypeInfo`] to an F* effect annotation prefix.
    fn effect_to_fstar(ti: &TypeInfo) -> String {
        if ti.effects.is_empty() {
            return String::new();
        }
        let effect_name = ti
            .effects
            .effects
            .first()
            .map(|e| match e {
                Effect::Pure | Effect::Tot => "Tot",
                Effect::IO => "IO",
                Effect::State => "ST",
                Effect::Exception => "Exn",
                Effect::Div => "Div",
                Effect::Ghost => "GTot",
                Effect::NonDet => "ALL",
                Effect::Async => "ALL",
                Effect::Custom(s) => s.as_str(),
            })
            .unwrap_or("Tot");
        format!("{} ", effect_name)
    }

    /// F* ends a clean run with one fixed line. A `val` with no definition is
    /// admitted; old releases only warn about it (240), so that is no proof.
    fn parse_result(&self, output: &str) -> Result<bool> {
        let lower = output.to_lowercase();
        if lower.contains("error") || lower.contains("failed") || lower.contains("warning 240") {
            return Ok(false);
        }
        if verdict::has_line(
            output,
            "All verification conditions discharged successfully",
        ) {
            return Ok(true);
        }
        Err(anyhow::anyhow!(
            "F* inconclusive: {}",
            verdict::excerpt(output)
        ))
    }

    /// Run F* on one module file and read its verdict.
    async fn run_file(&self, path: &std::path::Path) -> Result<bool> {
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout + 5),
            Command::new(&self.config.executable)
                .arg(path)
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .output(),
        )
        .await
        .context("F* timed out")??;
        let proved = self.parse_result(&verdict::combined(&output))?;
        if proved {
            verdict::require_success("F*", &output)?;
        }
        Ok(proved)
    }
}

#[async_trait]
impl ProverBackend for FStarBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::FStar
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("--version")
            .output()
            .await
            .context("Failed to get F* version")?;
        Ok(String::from_utf8_lossy(&output.stdout)
            .lines()
            .next()
            .unwrap_or("unknown")
            .trim()
            .to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .context("Failed to read F* file")?;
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
            "fstar_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        for line in content.lines() {
            let line = line.trim();
            if line.is_empty() || line.starts_with("//") || line.starts_with("(*") {
                continue;
            }
            if line.starts_with("val ") || line.starts_with("let ") {
                state.goals.push(Goal {
                    id: format!("goal_{}", state.goals.len()),
                    target: Term::Const(line.to_string()),
                    hypotheses: vec![],
                });
            } else if line.starts_with("assume") {
                state.context.axioms.push(line.to_string());
            }
        }
        if state.goals.is_empty() {
            state.goals.push(Goal {
                id: "goal_0".to_string(),
                target: Term::Const("True".to_string()),
                hypotheses: vec![],
            });
        }
        Ok(state)
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!(
            "F*: interactive tactics not directly supported"
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
            return self.run_file(std::path::Path::new(path)).await;
        }
        let input = if state.metadata.contains_key("fstar_source") {
            verdict::required_source("F*", state, "fstar_source")?.to_string()
        } else {
            // One definition per goal, all in the same module.
            verdict::single_goal_states("F*", state)?;
            self.to_input_format(state)?
        };
        // F* reads a file named after its module.
        let module = input
            .lines()
            .find_map(|l| l.trim().strip_prefix("module "))
            .and_then(|l| l.split_whitespace().next())
            .filter(|m| {
                m.chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.')
            })
            .context("F*: the source has no `module` line")?;
        let dir = tempfile::tempdir().context("F*: tempdir")?;
        let path = dir.path().join(format!("{module}.fst"));
        tokio::fs::write(&path, input.as_bytes()).await?;
        self.run_file(&path).await
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_input_format(state)
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // F* supports both a tactic DSL (Tactics monad) and SMT-backed
        // verification. The canonical first-pass tactics are listed below.
        let tactics = vec![
            Tactic::Custom {
                prover: "fstar".to_string(),
                command: "norm".to_string(),
                args: vec!["[delta; iota; zeta; primops]".to_string()],
            },
            Tactic::Custom {
                prover: "fstar".to_string(),
                command: "smt".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "fstar".to_string(),
                command: "trivial".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "fstar".to_string(),
                command: "decide".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "fstar".to_string(),
                command: "exact".to_string(),
                args: vec![],
            },
            Tactic::Simplify,
            Tactic::Assumption,
            Tactic::Reflexivity,
        ];
        Ok(super::gnn_augment_tactics(&self.config, state, "fstar", tactics, limit).await)
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // F* does not expose a programmatic theorem-search interface.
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

    #[tokio::test]
    async fn test_fstar_export() {
        let backend = FStarBackend::new(ProverConfig {
            executable: PathBuf::from("fstar.exe"),
            timeout: 10,
            ..Default::default()
        });
        let mut state = ProofState::default();
        state.goals.push(Goal {
            id: "g0".to_string(),
            target: Term::Const("nat".to_string()),
            hypotheses: vec![],
        });
        let output = backend.to_input_format(&state).unwrap();
        assert!(output.contains("module Echidna.Export"));
    }

    #[tokio::test]
    async fn test_fstar_parse() {
        let backend = FStarBackend::new(ProverConfig {
            executable: PathBuf::from("fstar.exe"),
            timeout: 10,
            ..Default::default()
        });
        let state = backend
            .parse_string("val test : nat -> nat\nassume val ax : prop")
            .await
            .unwrap();
        assert!(!state.goals.is_empty());
    }

    #[test]
    fn test_fstar_result_parsing() {
        let backend = FStarBackend::new(ProverConfig {
            executable: PathBuf::from("fstar.exe"),
            timeout: 10,
            ..Default::default()
        });
        assert!(backend
            .parse_result("All verification conditions discharged successfully")
            .unwrap());
        assert!(!backend.parse_result("Error in module").unwrap());
    }

    /// Messages from `finished_message` in `FStarC.Main.fst`. F* itself was
    /// not available to run.
    #[test]
    fn verdict_reads_the_closing_line() {
        let b = FStarBackend::new(ProverConfig::default());
        let done = "All verification conditions discharged successfully\n";
        for (out, want) in [
            (format!("Verified module: Main\n{done}"), Some(true)),
            (
                "Verified module: Main\n1 error was reported (see above)\n".to_string(),
                Some(false),
            ),
            (
                format!("* Warning 240 at A.fst(2,4-2,8):\n  - goal is declared\n{done}"),
                Some(false),
            ),
            ("let verified = 1\n".to_string(), None),
        ] {
            assert_eq!(b.parse_result(&out).ok(), want, "{out}");
        }
    }

    #[test]
    fn verdict_goals_are_stated_as_obligations() {
        let b = FStarBackend::new(ProverConfig::default());
        let mut s = ProofState::default();
        for g in ["True", "False"] {
            s.goals.push(Goal {
                id: g.to_string(),
                target: Term::Const(g.to_string()),
                hypotheses: vec![],
            });
        }
        let out = b.to_input_format(&s).unwrap();
        assert!(out.contains("let goal_0 : squash (True) = ()"));
        assert!(out.contains("let goal_1 : squash (False) = ()"));
    }
}
