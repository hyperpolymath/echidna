// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! Vampire ATP backend
//!
//! Vampire is a first-order automated theorem prover (ATP) that has won
//! multiple CASC (CADE ATP System Competition) awards.
//!
//! Features:
//! - First-order logic with equality
//! - TPTP format input/output
//! - Highly optimized for FOL reasoning
//! - Excellent performance on CASC benchmarks
//!
//! Use version 5. Version 4.9 (`v4.9casc2024`) can crash with a segmentation
//! fault while it starts, on `--version` and on problems alike. Its
//! `Environment` constructor (`Lib/Environment.cpp`) starts a one-millisecond
//! `SIGALRM` timer inside `Timer::instance()` before it stores the result in
//! `env.timer`. When the first signal comes in between, its handler reads that
//! null pointer in `Environment::timeLimitReached`. With ten busy loops on four
//! cores 91 of 200 `--version` runs and 62 of 100 proof runs crashed; version
//! 5.0.1, which times itself in a thread, did not crash in as many runs. A
//! crashed run prints nothing and is an error, never a verdict.

#![allow(dead_code)]

use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;

use super::{tptp_output, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

/// Vampire theorem prover backend
pub struct VampireBackend {
    config: ProverConfig,
}

impl VampireBackend {
    pub fn new(config: ProverConfig) -> Self {
        VampireBackend { config }
    }

    /// Convert proof state to TPTP format
    fn to_tptp(&self, state: &ProofState) -> Result<String> {
        let mut tptp = String::new();

        // Add axioms from context
        for (i, axiom) in state.context.axioms.iter().enumerate() {
            tptp.push_str(&format!("fof(axiom_{}, axiom, {}).\n", i, axiom));
        }

        // Add definitions
        for (i, def) in state.context.definitions.iter().enumerate() {
            tptp.push_str(&format!("fof(definition_{}, axiom, {}).\n", i, def));
        }

        // Add goal (negated for refutation-based proving)
        if let Some(goal) = state.goals.first() {
            tptp.push_str(&format!("fof(conjecture, conjecture, {}).\n", goal.target));
        }

        Ok(tptp)
    }

    /// Parse Vampire output to determine proof success
    fn parse_result(&self, output: &str) -> Result<bool> {
        // Only the SZS status is a verdict. Free text is not: Vampire, for one,
        // prints "Termination reason: Refutation not found" when it fails.
        tptp_output::parse_szs_refutation("Vampire", output)
    }
}

#[async_trait]
impl ProverBackend for VampireBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Vampire
    }

    async fn version(&self) -> Result<String> {
        let output = super::version_probe::run(&self.config, &["--version"])
            .await
            .context("Failed to run vampire --version")?;
        if !output.status.success() {
            let hint = if output.status.code().is_none() {
                "; version 4.9 can crash while it starts on a busy machine, version 5 does not"
            } else {
                ""
            };
            anyhow::bail!("Vampire version probe failed: {}{hint}", output.status);
        }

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

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut state = ProofState::default();
        state.metadata.insert(
            "vampire_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );

        for line in content.lines() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('%') {
                continue;
            }

            if line.starts_with("fof(") {
                if let Some(formula) = line.split(',').nth(2) {
                    let formula = formula.trim_end_matches(").").trim();
                    if line.contains("axiom") {
                        state.context.axioms.push(formula.to_string());
                    } else if line.contains("conjecture") {
                        state.goals.push(Goal {
                            id: format!("goal_{}", state.goals.len()),
                            target: Term::Const(formula.to_string()),
                            hypotheses: vec![],
                        });
                    }
                }
            }
        }

        Ok(state)
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!(
            "Vampire is a fully automated prover - interactive tactics not supported"
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // Prefer the original TPTP source — `to_tptp(state)` round-trips
        // through the generic Term IR and silently mangles non-trivial
        // inputs.
        let problems = tptp_output::problems("Vampire", state, "vampire_source", |goal| {
            self.to_tptp(goal)
        })?;
        let path = state.metadata.get("source_path").and_then(|v| v.as_str());
        let limit = self.config.timeout.to_string();
        let mut args = vec![
            "--mode",
            "casc",
            "--input_syntax",
            "tptp",
            "--time_limit",
            &limit,
            "--proof",
            "off",
            "--statistics",
            "brief",
        ];
        // Given the file itself, Vampire can resolve relative includes.
        args.extend(path);
        tptp_output::prove_each("Vampire", &self.config, &problems, &args, |out| {
            self.parse_result(out)
        })
        .await
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_tptp(state)
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // Vampire is a fully-automated first-order ATP and proof checker.
        // Suggestions are strategy and scheduling options passed to the binary.
        let tactics = vec![
            Tactic::Custom {
                prover: "vampire".to_string(),
                command: "mode".to_string(),
                args: vec!["casc".to_string()],
            },
            Tactic::Custom {
                prover: "vampire".to_string(),
                command: "mode".to_string(),
                args: vec!["schedule".to_string()],
            },
            Tactic::Custom {
                prover: "vampire".to_string(),
                command: "strategy".to_string(),
                args: vec!["discount".to_string()],
            },
            Tactic::Custom {
                prover: "vampire".to_string(),
                command: "strategy".to_string(),
                args: vec!["otter".to_string()],
            },
            Tactic::Custom {
                prover: "vampire".to_string(),
                command: "set-option".to_string(),
                args: vec!["--proof tptp".to_string()],
            },
            Tactic::Simplify,
        ];
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "vampire", tactics, limit)
                .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // ATP solvers do not maintain searchable theorem libraries.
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
    use anyhow::bail;

    /// Vampire 4.9 can die of a segmentation fault as it starts.
    #[cfg(unix)]
    #[tokio::test]
    async fn a_crash_is_an_error_and_says_what_to_do() {
        let dir = tempfile::tempdir().unwrap();
        let executable = dir.path().join("vampire");
        crate::provers::test_fixture::write_executable(
            &executable,
            "#!/bin/sh\n[ \"$1\" = --echidna-fixture-ready ] && exit 0\nkill -SEGV $$\n",
        );
        let backend = VampireBackend::new(ProverConfig {
            executable,
            timeout: 10,
            ..Default::default()
        });
        let error = backend.version().await.unwrap_err();
        assert!(error.to_string().contains("version 5 does not"), "{error}");
        let state = backend
            .parse_string("fof(c, conjecture, p | ~p).\n")
            .await
            .unwrap();
        assert!(backend.verify_proof(&state).await.is_err());
    }

    #[tokio::test]
    async fn test_vampire_tptp_export() {
        let config = ProverConfig {
            executable: PathBuf::from("vampire"),
            timeout: 10,
            ..Default::default()
        };

        let backend = VampireBackend::new(config);

        let mut state = ProofState::default();
        state.context.axioms.push("p => q".to_string());
        state.context.axioms.push("p".to_string());
        state.goals.push(Goal {
            id: "goal_0".to_string(),
            target: Term::Const("q".to_string()),
            hypotheses: vec![],
        });

        let tptp = backend.to_tptp(&state).unwrap();

        assert!(tptp.contains("fof(axiom_0, axiom, p => q)."));
        assert!(tptp.contains("fof(axiom_1, axiom, p)."));
        assert!(tptp.contains("fof(conjecture, conjecture, q)."));
    }

    #[tokio::test]
    #[ignore] // Requires Vampire to be installed
    async fn test_vampire_simple_proof() {
        let config = ProverConfig {
            executable: PathBuf::from("vampire"),
            timeout: 10,
            ..Default::default()
        };

        let backend = VampireBackend::new(config);

        let tptp = "fof(test, conjecture, (p => p)).";
        let state = backend.parse_string(tptp).await.unwrap();

        let result = backend.verify_proof(&state).await;

        match result {
            Ok(true) => println!("Vampire proved P -> P"),
            Ok(false) => panic!("Vampire failed to prove P -> P"),
            Err(e) => println!("Vampire not installed or error: {}", e),
        }
    }

    /// Lines from real runs of Vampire 4.9 in casc mode.
    #[test]
    fn verdict_real_output() {
        let backend = VampireBackend::new(ProverConfig::default());
        for (output, want) in [
            (
                "% Refutation found. Thanks to Tanya!\n% SZS status Theorem for t",
                Some(true),
            ),
            (
                "% SZS status Unsatisfiable for unsat\n% Termination reason: Refutation",
                Some(true),
            ),
            // The failure line contains the words of the success line.
            (
                "% Termination reason: Refutation not found, incomplete strategy",
                None,
            ),
            (
                "% Termination reason: Refutation not found, incomplete strategy\n\
                 % SZS status CounterSatisfiable for r\n% Termination reason: Satisfiable",
                Some(false),
            ),
            (
                "% SZS status ContradictoryAxioms for c\n% Termination reason: Refutation",
                Some(false),
            ),
            (
                "User error: Vampire only supports a single conjecture in a problem",
                None,
            ),
        ] {
            assert_eq!(backend.parse_result(output).ok(), want, "{output}");
        }
    }

    /// The verdict, asking again when Vampire itself crashed: the 4.9 release
    /// binary sometimes dies with SIGSEGV when its output is a pipe.
    async fn settled(backend: &VampireBackend, state: &ProofState) -> Result<bool> {
        for _ in 0..20 {
            match backend.verify_proof(state).await {
                Err(error) if error.to_string().contains("signal") => {},
                verdict => return verdict,
            }
        }
        bail!("Vampire crashed on every attempt")
    }

    /// Runs the real prover. `None` means the problem must be refused.
    #[tokio::test]
    #[ignore] // Requires vampire on PATH
    async fn verdict_live() {
        let backend = VampireBackend::new(ProverConfig {
            executable: PathBuf::from("vampire"),
            timeout: 10,
            ..ProverConfig::default()
        });
        for (source, want) in [
            (
                "fof(a,axiom,p => q). fof(b,axiom,p).\nfof(c,conjecture,q).",
                Some(true),
            ),
            (
                "fof(a,axiom,p).\nfof(c,conjecture,p).\nfof(d,conjecture,q).",
                None,
            ),
            ("fof(a,axiom,p). fof(b,axiom,~p).", None),
            ("fof(a,axiom,p => q).\nfof(c,conjecture,q).", Some(false)),
        ] {
            let state = backend.parse_string(source).await.unwrap();
            let got = settled(&backend, &state).await;
            assert_eq!(got.as_ref().ok(), want.as_ref(), "{source}: {got:?}");
        }

        // Without a source, every goal has to be proved, not just the first.
        let mut state = ProofState::default();
        state.context.axioms.push("p".to_string());
        for target in ["p", "q"] {
            state.goals.push(Goal {
                id: target.to_string(),
                target: Term::Const(target.to_string()),
                hypotheses: vec![],
            });
        }
        assert_ne!(settled(&backend, &state).await.ok(), Some(true));
        state.goals.pop();
        assert!(settled(&backend, &state).await.unwrap());
    }
}
