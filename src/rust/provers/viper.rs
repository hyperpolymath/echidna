// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! Viper verification infrastructure backend
//!
//! Viper (Verification Infrastructure for Permission-based Reasoning) is a
//! verification framework for heap-manipulating programs using permissions
//! and separation logic.
//!
//! Features:
//! - Silver intermediate verification language (.vpr files)
//! - Silicon verifier (symbolic execution)
//! - Carbon verifier (verification condition generation via Boogie)
//! - Implicit dynamic frames / separation logic permissions
//! - Fractional permissions, predicates, magic wands
//! - Used as backend by Prusti (Rust), Gobra (Go), Nagini (Python)

#![allow(dead_code)]

use super::process::{version_limit, OutputWithin};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::{Path, PathBuf};
use tokio::process::Command;

use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

/// Viper verification infrastructure backend
///
/// Wraps the Viper toolchain, which provides two verification backends:
/// - **Silicon**: symbolic execution-based verifier (default)
/// - **Carbon**: verification condition generation via Boogie/Z3
///
/// Input is written in Viper's Silver intermediate language (.vpr),
/// which models heap-manipulating programs with permission-based
/// reasoning (implicit dynamic frames / separation logic).
pub struct ViperBackend {
    config: ProverConfig,
}

impl ViperBackend {
    /// Create a new Viper backend with the given configuration.
    pub fn new(config: ProverConfig) -> Self {
        ViperBackend { config }
    }

    /// Convert proof state to Viper Silver language format.
    ///
    /// Axioms are emitted as `assume` statements inside a method body,
    /// definitions become domain axioms, and the goal becomes an
    /// `assert` statement to be verified.
    fn to_silver(&self, state: &ProofState) -> Result<String> {
        let mut silver = String::new();

        // Emit a domain for axioms and definitions
        if !state.context.axioms.is_empty() || !state.context.definitions.is_empty() {
            silver.push_str("domain EchidnaAxioms {\n");

            for (i, axiom) in state.context.axioms.iter().enumerate() {
                silver.push_str(&format!("  axiom axiom_{} {{ {} }}\n", i, axiom));
            }

            for (i, def) in state.context.definitions.iter().enumerate() {
                silver.push_str(&format!("  axiom definition_{} {{ {} }}\n", i, def));
            }

            silver.push_str("}\n\n");
        }

        // Emit a method with the goal as an assertion
        silver.push_str("method echidna_verify()\n");
        silver.push_str("{\n");

        if let Some(goal) = state.goals.first() {
            silver.push_str(&format!("  assert {}\n", goal.target));
        }

        silver.push_str("}\n");

        Ok(silver)
    }

    /// Verdict of a Silicon or Carbon run.
    ///
    /// The reporter prints `<verifier> finished verification successfully in
    /// 1.2s.` or `<verifier> found 1 error in 1.2s:` (Reporter.scala in the
    /// silver repository).
    fn parse_result(&self, output: &str) -> Result<bool> {
        let mut proved = false;
        for line in output.lines().map(str::trim) {
            if reported_errors(line).is_some_and(|n| n > 0)
                || line.contains("Verification failed")
                || line.contains("Assert might fail")
            {
                return Ok(false);
            }
            proved |= line == "No errors found."
                || line
                    .split_once(" finished verification successfully")
                    .is_some_and(|(_, rest)| rest == "." || rest.starts_with(" in "));
        }
        if proved {
            Ok(true)
        } else {
            Err(anyhow::anyhow!(
                "Viper inconclusive or error: {}",
                verdict::excerpt(output)
            ))
        }
    }

    /// Verify one Silver program and read the verdict.
    async fn run_program(&self, program: &Path) -> Result<bool> {
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout + 5),
            Command::new(&self.config.executable)
                .arg("--timeout")
                .arg(format!("{}", self.config.timeout))
                .args(&self.config.args)
                .arg(program)
                .kill_on_drop(true)
                .output(),
        )
        .await
        .context("Viper timed out")?
        .context("Failed to run Viper")?;
        let proved = self.parse_result(&verdict::combined(&output))?;
        if proved {
            verdict::require_success("Viper", &output)?;
        }
        Ok(proved)
    }
}

/// The error count a Viper line reports: `N error(s) found.`, `found N
/// errors in ...` or `resulted in N errors`.
fn reported_errors(line: &str) -> Option<u64> {
    let words: Vec<&str> = line.split_whitespace().collect();
    let at = words.iter().position(|w| w.starts_with("error"))?;
    words.get(at.checked_sub(1)?)?.parse().ok()
}

#[async_trait]
impl ProverBackend for ViperBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Viper
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("--version")
            .output_within(version_limit(self.config.timeout))
            .await
            .context("Failed to run viper --version")?;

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

    /// Parse a Silver (.vpr) program into a ProofState.
    ///
    /// Extracts domain axioms into the context and `assert` statements
    /// into goals. Comments (// and /* */) are skipped.
    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut state = ProofState::default();
        state.metadata.insert(
            "viper_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );

        for line in content.lines() {
            let line = line.trim();
            if line.is_empty() || line.starts_with("//") {
                continue;
            }

            // Extract domain axioms as context axioms
            if line.starts_with("axiom") {
                if let Some(body) = line.split('{').nth(1) {
                    let body = body.trim_end_matches('}').trim();
                    state.context.axioms.push(body.to_string());
                }
            }

            // Extract assert statements as goals
            if line.starts_with("assert") {
                let assertion = line
                    .trim_start_matches("assert")
                    .trim()
                    .trim_end_matches(';')
                    .trim();
                if !assertion.is_empty() {
                    state.goals.push(Goal {
                        id: format!("goal_{}", state.goals.len()),
                        target: Term::Const(assertion.to_string()),
                        hypotheses: vec![],
                    });
                }
            }

            // Extract requires/ensures as hypotheses/goals
            if line.starts_with("requires") {
                let precondition = line
                    .trim_start_matches("requires")
                    .trim()
                    .trim_end_matches(';')
                    .trim();
                if !precondition.is_empty() {
                    state.context.axioms.push(precondition.to_string());
                }
            }

            if line.starts_with("ensures") {
                let postcondition = line
                    .trim_start_matches("ensures")
                    .trim()
                    .trim_end_matches(';')
                    .trim();
                if !postcondition.is_empty() {
                    state.goals.push(Goal {
                        id: format!("goal_{}", state.goals.len()),
                        target: Term::Const(postcondition.to_string()),
                        hypotheses: vec![],
                    });
                }
            }
        }

        Ok(state)
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!(
            "Viper is an automated verifier - interactive tactics not supported"
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let has_source = state.metadata.contains_key("viper_source");
        if has_source {
            let source = verdict::required_source("Viper", state, "viper_source")?;
            if verdict::assumes_a_claim(ProverKind::Viper, source) {
                return Ok(false);
            }
            if !["assert", "ensures", "invariant", "exhale", "refute"]
                .iter()
                .any(|keyword| source.contains(keyword))
            {
                return Err(anyhow::anyhow!(
                    "Viper: the program states nothing to verify"
                ));
            }
        }
        if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
            return self.run_program(Path::new(path)).await;
        }
        let programs = if has_source {
            vec![verdict::required_source("Viper", state, "viper_source")?.to_string()]
        } else {
            // The export states one goal per program.
            verdict::single_goal_states("Viper", state)?
                .iter()
                .map(|single| self.to_silver(single))
                .collect::<Result<_>>()?
        };
        let tmp_dir = tempfile::tempdir().context("Viper: temporary directory")?;
        let input = tmp_dir.path().join("program.vpr");
        for program in programs {
            tokio::fs::write(&input, program)
                .await
                .context("Viper: writing program")?;
            if !self.run_program(&input).await? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Export proof state as Silver (.vpr) source code.
    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_silver(state)
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // Viper is a deductive verification infrastructure for Silver programs.
        // Suggestions are Silver contract annotations and Viper-level hints.
        let tactics = vec![
            Tactic::Simplify,
            Tactic::Custom {
                prover: "viper".to_string(),
                command: "add_precondition".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "viper".to_string(),
                command: "add_postcondition".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "viper".to_string(),
                command: "add_invariant".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "viper".to_string(),
                command: "exhale".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "viper".to_string(),
                command: "assert".to_string(),
                args: vec![],
            },
        ];
        Ok(crate::provers::gnn_augment_tactics(&self.config, state, "viper", tactics, limit).await)
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Viper delegates to SMT back-ends; no native theorem-search interface.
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
    async fn test_viper_silver_export() {
        let config = ProverConfig {
            executable: PathBuf::from("silicon"),
            timeout: 10,
            ..Default::default()
        };

        let backend = ViperBackend::new(config);

        let mut state = ProofState::default();
        state.context.axioms.push("x > 0".to_string());
        state.context.axioms.push("y > 0".to_string());
        state.goals.push(Goal {
            id: "goal_0".to_string(),
            target: Term::Const("x + y > 0".to_string()),
            hypotheses: vec![],
        });

        let silver = backend.to_silver(&state).unwrap();

        assert!(silver.contains("axiom axiom_0 { x > 0 }"));
        assert!(silver.contains("axiom axiom_1 { y > 0 }"));
        assert!(silver.contains("assert x + y > 0"));
    }

    #[tokio::test]
    async fn test_viper_parse_silver() {
        let config = ProverConfig {
            executable: PathBuf::from("silicon"),
            timeout: 10,
            ..Default::default()
        };

        let backend = ViperBackend::new(config);

        let silver = r#"
            // A simple Viper verification example
            requires x > 0
            ensures x > 0
            assert x > 0
        "#;

        let state = backend.parse_string(silver).await.unwrap();

        assert_eq!(state.context.axioms.len(), 1);
        assert_eq!(state.context.axioms[0], "x > 0");
        assert_eq!(state.goals.len(), 2); // ensures + assert
    }

    #[tokio::test]
    async fn test_viper_parse_result() {
        let config = ProverConfig {
            executable: PathBuf::from("silicon"),
            timeout: 10,
            ..Default::default()
        };

        let backend = ViperBackend::new(config);

        assert!(backend.parse_result("No errors found.").unwrap());
        assert!(!backend.parse_result("1 error(s) found.").unwrap());
        assert!(backend.parse_result("Inconclusive garbage").is_err());
    }

    #[tokio::test]
    #[ignore] // Requires Viper (Silicon) to be installed
    async fn test_viper_simple_verification() {
        let config = ProverConfig {
            executable: PathBuf::from("silicon"),
            timeout: 30,
            ..Default::default()
        };

        let backend = ViperBackend::new(config);

        let silver = "method test() { assert true }";
        let state = backend.parse_string(silver).await.unwrap();

        let result = backend.verify_proof(&state).await;

        match result {
            Ok(true) => println!("Viper verified assertion"),
            Ok(false) => panic!("Viper failed to verify trivial assertion"),
            Err(e) => println!("Viper not installed or error: {}", e),
        }
    }

    /// Lines from Reporter.scala in the silver repository; not run against
    /// the real prover.
    #[test]
    fn verdict_errors_anywhere_refute() {
        let backend = ViperBackend::new(ProverConfig::default());
        let proved = |out: &str| backend.parse_result(out).unwrap_or(false);
        assert!(proved(
            "Silicon 1.1 finished verification successfully in 1.23s.\n"
        ));
        assert!(proved("Carbon 1.0 finished verification successfully.\n"));
        for refuted in [
            "Silicon 1.1 found 1 error in 1.23s:\n  [0] Assert might fail. Assertion x > 0 might not hold.\n",
            "10 error(s) found.\n",
            "AST construction resulted in 2 errors:\n",
            "Verification successful for 0 of 3 methods\n",
            "No errors found.\nSilicon 1.1 found 2 errors in 1.23s:\n",
        ] {
            assert!(!proved(refuted), "{refuted}");
        }
    }

    /// One true and one false goal is not a proof; nor is a failed run.
    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_every_goal_is_verified() {
        let dir = tempfile::tempdir().unwrap();
        let executable = dir.path().join("silicon");
        crate::provers::test_fixture::write_executable(
            &executable,
            "#!/bin/sh\n[ \"$1\" = --timeout ] || exit 64\nif grep -q 'assert false' \"$3\"; then echo 'Silicon 1.1 found 1 error in 1s:'; exit 1; fi\necho 'Silicon 1.1 finished verification successfully in 1s.'\n! grep -q crash \"$3\"\n",
        );
        let backend = ViperBackend::new(ProverConfig {
            executable,
            timeout: 10,
            ..Default::default()
        });
        let goal = |target: &str| Goal {
            id: target.to_string(),
            target: Term::Const(target.to_string()),
            hypotheses: vec![],
        };
        let mut state = ProofState::default();
        assert!(backend.verify_proof(&state).await.is_err());
        state.goals = vec![goal("true")];
        assert!(backend.verify_proof(&state).await.unwrap());
        state.goals.push(goal("false"));
        assert!(!backend.verify_proof(&state).await.unwrap());
        state.goals = vec![goal("crash")];
        assert!(backend.verify_proof(&state).await.is_err());
    }
}
