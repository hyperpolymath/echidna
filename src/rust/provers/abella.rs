// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>

//! Abella — classical Axis-1 prover for nominal logic / HOAS / λ-tree syntax.
//!
//! Abella implements a two-level logic: a specification logic
//! (λProlog-flavoured, with ∀ and ⇒ over higher-order terms) plus a
//! reasoning logic (a sequent calculus with the ∇ generic quantifier
//! — the distinctive binder that makes nominal proofs work without
//! ad-hoc freshness side-conditions). Together these give Abella a
//! direct treatment of object-language binders via HOAS, which
//! neither typed-lambda-calculus prover (Coq/Agda/Lean) nor
//! first-order prover (Z3/CVC5) handles natively.
//!
//! Abella is the canonical home for the
//! [`TypeDiscipline::Nominal`](crate::disciplines::TypeDiscipline::Nominal)
//! discipline — see the DRIFT NOTICE in `disciplines/mod.rs` for the
//! honest one-time discipline addition made alongside this backend.
//!
//! This backend is deliberately thin: it shells out to the `abella`
//! binary, compiles a `.thm` file, and reports success/failure.
//! Rich proof-state introspection and tactic synthesis will come
//! once the corpus exists (extractor: `scripts/extract_abella.jl`
//! against `abella-prover/abella` examples + the teyjus libraries).

#![allow(dead_code)]

use super::process::{version_limit, OutputWithin};
use anyhow::{anyhow, Context as AnyhowContext, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

use super::{ProverBackend, ProverConfig, ProverKind};
use crate::core::{Context as ProofContext, Goal, ProofState, Tactic, TacticResult, Term};

/// Abella backend.
/// Whether Abella's batch output reports a completed proof and nothing skipped.
///
/// Abella exits 0 on a proof closed with `skip` and prints
/// `Proof completed *** USING skip ***` for it. No error is not a proof: a
/// file that states no theorem also ends without one.
fn proof_completed(output: &str) -> bool {
    let completed = output.lines().map(str::trim).any(|line| {
        line.strip_prefix("Abella < ")
            .unwrap_or(line)
            .trim_end_matches('.')
            == "Proof completed"
    });
    completed
        && !output.contains("USING skip")
        && !output.contains("There were skips in")
        && !output.contains("Proof NOT")
        && !output.contains("Proof ABORTED")
        && !output.lines().any(|line| line.contains("Error:"))
}

pub struct AbellaBackend {
    config: ProverConfig,
}

impl AbellaBackend {
    pub fn new(config: ProverConfig) -> Self {
        AbellaBackend { config }
    }

    fn binary(&self) -> PathBuf {
        if self.config.executable.as_os_str().is_empty() {
            PathBuf::from("abella")
        } else {
            self.config.executable.clone()
        }
    }
}

#[async_trait]
impl ProverBackend for AbellaBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Abella
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(self.binary())
            .arg("--version")
            .output_within(version_limit(self.config.timeout))
            .await;
        match output {
            Ok(out) if out.status.success() => {
                Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
            },
            Ok(out) => Ok(format!(
                "abella@unavailable (status {:?})",
                out.status.code()
            )),
            Err(_) => Ok("abella@not-installed".to_string()),
        }
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .with_context(|| format!("Abella: reading {}", path.display()))?;
        self.parse_string(&content).await
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut state = ProofState {
            goals: vec![Goal {
                id: "abella-file".to_string(),
                target: Term::Const(content.to_string()),
                hypotheses: vec![],
            }],
            context: ProofContext::default(),
            proof_script: vec![],
            metadata: Default::default(),
        };
        state.metadata.insert(
            "abella_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        Ok(state)
    }

    async fn apply_tactic(&self, state: &ProofState, tactic: &Tactic) -> Result<TacticResult> {
        // Abella is interactive; full tactic stepping would require
        // driving the process with stdin input. For batch verification
        // we just record the tactic and let verify_proof hand the whole
        // script to the binary.
        let mut new_state = state.clone();
        new_state.proof_script.push(tactic.clone());
        Ok(TacticResult::Success(new_state))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let source = super::verdict::required_source("Abella", state, "abella_source")?;

        let tmp_dir = tempfile::Builder::new()
            .prefix("echidna-abella-")
            .tempdir()
            .context("Abella: tempdir")?;
        let input = tmp_dir.path().join("check.thm");
        tokio::fs::write(&input, source.as_bytes())
            .await
            .context("Abella: writing input")?;

        let mut cmd = Command::new(self.binary());
        cmd.arg(&input)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        for arg in &self.config.args {
            cmd.arg(arg);
        }

        match cmd.output_within(self.config.timeout).await {
            Ok(out) if out.status.success() => Ok(proof_completed(&super::verdict::combined(&out))),
            Ok(out) => {
                let stderr = String::from_utf8_lossy(&out.stderr);
                tracing::debug!(status = ?out.status.code(), "Abella: verify_proof rejected");
                tracing::trace!(stderr = %stderr);
                Ok(false)
            },
            Err(e) => Err(anyhow!("Abella: binary not runnable: {}", e)),
        }
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        Ok(state
            .metadata
            .get("abella_source")
            .and_then(|v| v.as_str())
            .map(ToOwned::to_owned)
            .unwrap_or_else(|| {
                state
                    .goals
                    .iter()
                    .map(|g| format!("{}", g.target))
                    .collect::<Vec<_>>()
                    .join("\n")
            }))
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        if state.goals.is_empty() {
            return Ok(vec![]);
        }
        // Abella is a sequent-calculus HOL prover. These are the core tactics
        // drawn from the Abella manual (v2.x), ordered by how often they appear
        // in the distributed examples.
        let tactics = vec![
            Tactic::Custom {
                prover: "abella".to_string(),
                command: "search".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "abella".to_string(),
                command: "induction".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "abella".to_string(),
                command: "apply".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "abella".to_string(),
                command: "backchain".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "abella".to_string(),
                command: "intros".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "abella".to_string(),
                command: "split".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "abella".to_string(),
                command: "cases".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "abella".to_string(),
                command: "exists".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "abella".to_string(),
                command: "unfold".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "abella".to_string(),
                command: "coinduction".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "abella".to_string(),
                command: "assert".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "abella".to_string(),
                command: "inst".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "abella".to_string(),
                command: "cut".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "abella".to_string(),
                command: "monotone".to_string(),
                args: vec![],
            },
        ];
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "abella", tactics, limit)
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

    #[tokio::test]
    async fn parse_string_stores_source_in_metadata() {
        let backend = AbellaBackend::new(ProverConfig::default());
        let src = "Specification \"list\".\n\nTheorem app_nil : forall L, append nil L L.\nintros. search.\n";
        let state = backend.parse_string(src).await.unwrap();
        let stored = state
            .metadata
            .get("abella_source")
            .and_then(|v| v.as_str())
            .unwrap();
        assert_eq!(stored, src);
    }

    #[tokio::test]
    async fn export_round_trips_the_source() {
        let backend = AbellaBackend::new(ProverConfig::default());
        let src = "Theorem id : forall x, x = x.\nintros. search.\n";
        let state = backend.parse_string(src).await.unwrap();
        let exported = backend.export(&state).await.unwrap();
        assert_eq!(exported, src);
    }

    #[test]
    fn kind_is_abella() {
        let backend = AbellaBackend::new(ProverConfig::default());
        assert_eq!(backend.kind(), ProverKind::Abella);
    }

    #[tokio::test]
    async fn suggest_tactics_empty_goals_returns_empty() {
        let backend = AbellaBackend::new(ProverConfig::default());
        let state = ProofState::default();
        let tactics = backend.suggest_tactics(&state, 10).await.unwrap();
        assert!(tactics.is_empty());
    }

    #[tokio::test]
    async fn suggest_tactics_returns_abella_tactics() {
        let backend = AbellaBackend::new(ProverConfig::default());
        let src = "Theorem id : forall x, x = x.\nintros. search.\n";
        let state = backend.parse_string(src).await.unwrap();
        let tactics = backend.suggest_tactics(&state, 10).await.unwrap();
        assert!(!tactics.is_empty());
        let names: Vec<_> = tactics
            .iter()
            .filter_map(|t| {
                if let Tactic::Custom { command, .. } = t {
                    Some(command.as_str())
                } else {
                    None
                }
            })
            .collect();
        assert!(names.contains(&"search"), "expected 'search' tactic");
        assert!(names.contains(&"induction"), "expected 'induction' tactic");
    }
    /// `(source, output, exit status, proved)`; output of real runs of
    /// Abella 2.0.8.
    const VERDICT_RUNS: &[(&str, &str, i32, bool)] = &[
        (
            "Kind i type.\nTheorem id : forall (x:i), x = x.\nintros. search.\n",
            "Kind i Type.\n\nTheorem id : \nforall x, x = x.\n\nintros.\nsearch.\nProof completed\n",
            0,
            true,
        ),
        (
            "Theorem bad : false.\nskip.\n",
            "Theorem bad : \nfalse.\n\nskip.\nProof completed *** USING skip ***\n             There were skips in these theorem(s): bad\n",
            0,
            false,
        ),
        ("Theorem bad : false.\nabort.\n", "Theorem bad : \nfalse.\n\nabort.\nProof ABORTED\n", 0, false),
        ("Theorem bad : false.\n", "Theorem bad : \nfalse.\n\nProof NOT Completed.\n", 1, false),
        ("Theorem bad : false.\nsearch.\n", "search.\nError: Search failed\n", 1, false),
        ("% Proof completed\n", "", 0, false),
        ("", "", 0, false),
    ];

    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_end_to_end() {
        let dir = tempfile::tempdir().unwrap();
        for (i, (source, stdout, exit, want)) in VERDICT_RUNS.iter().enumerate() {
            let text = dir.path().join(format!("{i}.out"));
            std::fs::write(&text, stdout).unwrap();
            let exe = dir.path().join(format!("prover-{i}"));
            super::super::test_fixture::write_executable(
                &exe,
                &format!("#!/bin/sh\ncat '{}'\nexit {exit}\n", text.display()),
            );
            let backend = AbellaBackend::new(ProverConfig {
                executable: exe,
                timeout: 10,
                ..ProverConfig::default()
            });
            let state = backend.parse_string(source).await.unwrap();
            let got = backend.verify_proof(&state).await.unwrap_or(false);
            assert_eq!(
                got, *want,
                "source {source:?}, output {stdout:?}, exit {exit}"
            );
        }
        // A state without source states no obligation.
        let backend = AbellaBackend::new(ProverConfig::default());
        assert!(!backend
            .verify_proof(&ProofState::default())
            .await
            .unwrap_or(false));
    }
}
