// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! EasyCrypt backend — proof assistant for game-based cryptographic
//! security proofs.
//!
//! EasyCrypt is the standard tool for **computational** cryptographic
//! proofs in the random-oracle, standard, and concrete-security
//! models.  It mechanises:
//!
//! - Probabilistic relational Hoare logic (pRHL)
//! - Game-hopping arguments
//! - Reductionist proofs to hardness assumptions (DDH, LWE, …)
//!
//! ## Why this backend exists
//!
//! ECHIDNA already covers *symbolic* protocol verification via Tamarin
//! and ProVerif.  EasyCrypt closes the **computational** half of the
//! crypto verification space — the half that gives concrete-security
//! bounds rather than Dolev-Yao symbolic guarantees.  Together with
//! CryptoVerif (also in this phase), ECHIDNA becomes the only platform
//! covering the full symbolic ↔ computational spectrum.
//!
//! ## Input format
//!
//! `.ec` — EasyCrypt source (OCaml-shaped syntax with proof scripts).
//! `.eca` — abstract theories.
//!
//! ## CLI invocation
//!
//! `easycrypt -compile <file>` to check a script end-to-end.
//! Internally EasyCrypt drives Why3 + SMT solvers (Alt-Ergo, Z3, CVC4)
//! for VC discharge — those are part of ECHIDNA's existing roster, so
//! the trust composition is already wired.
//!
//! ## Output parsing
//!
//! EasyCrypt reports per-section status; the global verdict is one of:
//!
//! - `Proof verified` / `script complete`
//! - `Proof failure` with file:line:col diagnostic
//! - `Anomaly:` for internal errors
//!
//! ## Integration tier
//!
//! Tier-5k / Phase-4.  Trust tier 3 (small typechecker kernel; relies
//! on Why3 + SMT for VC discharge — those are independently audited).
//! Complexity 4 (probabilistic semantics + relational reasoning +
//! tactic language).

#![allow(dead_code)]

use super::process::{version_limit, OutputWithin};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};

/// EasyCrypt backend for game-based cryptographic proofs.
pub struct EasyCryptBackend {
    config: ProverConfig,
}

impl EasyCryptBackend {
    pub fn new(config: ProverConfig) -> Self {
        EasyCryptBackend { config }
    }

    /// Render a `ProofState` into a minimal EasyCrypt theory file.
    ///
    /// Each axiom becomes an `axiom` declaration; the goal becomes a
    /// `lemma` with a placeholder `proof.` ... `qed.` block (real
    /// scripts come from `parse_file`).
    fn to_ec(state: &ProofState) -> String {
        let mut ec = String::new();
        ec.push_str("(* SPDX-License-Identifier: MPL-2.0 *)\n");
        ec.push_str("require import AllCore.\n\n");
        for (i, axiom) in state.context.axioms.iter().enumerate() {
            ec.push_str(&format!("axiom ax_{} : {}.\n", i, axiom));
        }
        if let Some(goal) = state.goals.first() {
            ec.push_str(&format!("\nlemma echidna_goal : {}.\n", goal.target));
            ec.push_str("proof.\n");
            ec.push_str("admit. (* placeholder — populated by tactic-search *)\n");
            ec.push_str("qed.\n");
        }
        ec
    }

    /// EasyCrypt prints errors and nothing else: a compiled file is silent and
    /// the exit status is the verdict (`src/ec.ml`). So this finds a failure,
    /// `Ok(false)`, or no verdict at all; it never finds a proof.
    fn parse_result(output: &str) -> Result<bool> {
        let lower = output.to_ascii_lowercase();
        let negative = [
            "proof failure",
            "anomaly:",
            "error:",
            "[critical]",
            "compilation failed",
            "tactic failure",
            "goals remain",
        ];
        if negative.iter().any(|m| lower.contains(m)) {
            return Ok(false);
        }
        Err(anyhow::anyhow!(
            "EasyCrypt output inconclusive: {}",
            verdict::excerpt(output)
        ))
    }

    /// Compile one EasyCrypt file. `source` is its text: EasyCrypt accepts
    /// `admit` and `admitted` without a word, so they are refused here, and
    /// so is a file that states nothing to prove.
    async fn run_file(&self, path: &std::path::Path, source: &str) -> Result<bool> {
        let code = without_comments(source);
        let mut words = code.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\''));
        if words.clone().any(|w| w == "admit" || w == "admitted") {
            anyhow::bail!("EasyCrypt: the proof uses `admit`, so nothing is proved");
        }
        if !words.any(|w| {
            matches!(
                w,
                "lemma" | "equiv" | "hoare" | "phoare" | "ehoare" | "realize"
            )
        }) {
            anyhow::bail!("EasyCrypt: the source states nothing to prove");
        }
        let output = Command::new(&self.config.executable)
            .arg("compile")
            .arg(path)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .output_within(self.config.timeout)
            .await
            .context("Failed to run easycrypt")?;
        let failed = matches!(Self::parse_result(&verdict::combined(&output)), Ok(false));
        Ok(output.status.success() && !failed)
    }
}

/// `source` without its nested `(* ... *)` comments.
fn without_comments(source: &str) -> String {
    let mut code = String::with_capacity(source.len());
    let mut depth = 0usize;
    let mut rest = source;
    while let Some(c) = rest.chars().next() {
        let skip = if rest.starts_with("(*") {
            depth += 1;
            code.push(' ');
            2
        } else if depth > 0 && rest.starts_with("*)") {
            depth -= 1;
            2
        } else {
            if depth == 0 {
                code.push(c);
            }
            c.len_utf8()
        };
        rest = &rest[skip..];
    }
    code
}

#[async_trait]
impl ProverBackend for EasyCryptBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::EasyCrypt
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("-version")
            .output_within(version_limit(self.config.timeout))
            .await
            .context("Failed to run easycrypt -version")?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let version = if !stdout.is_empty() {
            stdout.lines().next().unwrap_or("easycrypt").to_string()
        } else {
            stderr.lines().next().unwrap_or("easycrypt").to_string()
        };
        Ok(version.trim().to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .context("Failed to read .ec file")?;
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
            "ec_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );

        // Capture top-level `axiom` and `lemma` declarations.  The
        // parser is line-based and won't recognise multi-line goals
        // perfectly — adequate for round-trip and benchmark stats; the
        // real EC parser is invoked on `verify_proof`.
        for line in content.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() || trimmed.starts_with("(*") {
                continue;
            }
            if let Some(rest) = trimmed.strip_prefix("axiom ") {
                if let Some(colon) = rest.find(':') {
                    let body = rest[colon + 1..].trim_end_matches('.').trim();
                    state.context.axioms.push(body.to_string());
                }
            } else if let Some(rest) = trimmed.strip_prefix("lemma ") {
                if let Some(colon) = rest.find(':') {
                    let body = rest[colon + 1..].trim_end_matches('.').trim();
                    state.goals.push(Goal {
                        id: format!("goal_{}", state.goals.len()),
                        target: Term::Const(body.to_string()),
                        hypotheses: vec![],
                    });
                }
            }
        }
        Ok(state)
    }

    async fn apply_tactic(&self, _state: &ProofState, _tactic: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!(
            "EasyCrypt's tactic language is rich; route proofs through verify_proof"
        ))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
            let source = super::bounded_read_proof_file(path).await?;
            return self.run_file(std::path::Path::new(path), &source).await;
        }
        // Without a source there is no proof either: `to_ec` writes `admit`.
        let source = verdict::required_source("EasyCrypt", state, "ec_source")?;
        let dir = tempfile::tempdir().context("EasyCrypt: tempdir")?;
        let path = dir.path().join("echidna_goal.ec");
        tokio::fs::write(&path, source.as_bytes())
            .await
            .context("EasyCrypt: writing input")?;
        self.run_file(&path, source).await
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        Ok(Self::to_ec(state))
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        if state.goals.is_empty() {
            return Ok(vec![]);
        }
        // EasyCrypt pRHL / ambient-logic tactics. Drawn from the EasyCrypt
        // reference manual and standard library proofs. Ordered by frequency
        // in the distributed game-based crypto proof corpus.
        let tactics = vec![
            Tactic::Custom {
                prover: "easycrypt".to_string(),
                command: "proc".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "easycrypt".to_string(),
                command: "wp".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "easycrypt".to_string(),
                command: "sp".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "easycrypt".to_string(),
                command: "seq".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "easycrypt".to_string(),
                command: "call".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "easycrypt".to_string(),
                command: "rnd".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "easycrypt".to_string(),
                command: "skip".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "easycrypt".to_string(),
                command: "apply".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "easycrypt".to_string(),
                command: "trivial".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "easycrypt".to_string(),
                command: "smt".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "easycrypt".to_string(),
                command: "split".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "easycrypt".to_string(),
                command: "inline".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "easycrypt".to_string(),
                command: "swap".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "easycrypt".to_string(),
                command: "conseq".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "easycrypt".to_string(),
                command: "hoare".to_string(),
                args: vec![],
            },
        ];
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "easycrypt", tactics, limit)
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
    fn test_easycrypt_kind() {
        let config = ProverConfig::default();
        let backend = EasyCryptBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::EasyCrypt);
    }

    #[test]
    fn test_easycrypt_to_ec_emits_lemma() {
        let mut state = ProofState::default();
        state.context.axioms.push("forall x, x = x".to_string());
        state.goals.push(Goal {
            id: "goal_0".to_string(),
            target: Term::Const("forall p q, p /\\ q => q".to_string()),
            hypotheses: vec![],
        });
        let ec = EasyCryptBackend::to_ec(&state);
        assert!(ec.contains("require import AllCore"));
        assert!(ec.contains("axiom ax_0"));
        assert!(ec.contains("lemma echidna_goal"));
        assert!(ec.contains("qed."));
    }

    #[test]
    fn test_easycrypt_parse_result_verified() {
        // EasyCrypt has no success message; the exit status is the verdict.
        assert!(EasyCryptBackend::parse_result("Proof verified successfully").is_err());
    }

    #[test]
    fn test_easycrypt_parse_result_failure() {
        assert!(
            !EasyCryptBackend::parse_result("Proof failure: tactic 'auto' failed").expect("parse")
        );
    }

    #[test]
    fn test_easycrypt_parse_result_anomaly_is_negative() {
        assert!(!EasyCryptBackend::parse_result("Anomaly: type-check failure").expect("parse"));
    }

    #[test]
    fn test_easycrypt_parse_result_silent_errors() {
        assert!(EasyCryptBackend::parse_result("    ").is_err());
    }

    #[tokio::test]
    async fn test_easycrypt_parse_string_extracts_axiom_and_lemma() {
        let config = ProverConfig::default();
        let backend = EasyCryptBackend::new(config);
        let ec = "axiom plus_zero : forall x, x + 0 = x.\nlemma triv : forall x, x = x.\n";
        let state = backend.parse_string(ec).await.expect("parse_string");
        assert_eq!(state.context.axioms.len(), 1);
        assert_eq!(state.goals.len(), 1);
    }

    #[tokio::test]
    async fn suggest_tactics_empty_goals_returns_empty() {
        let backend = EasyCryptBackend::new(ProverConfig::default());
        let state = ProofState::default();
        let tactics = backend.suggest_tactics(&state, 10).await.unwrap();
        assert!(tactics.is_empty());
    }

    #[tokio::test]
    async fn suggest_tactics_returns_ec_tactics() {
        let backend = EasyCryptBackend::new(ProverConfig::default());
        let ec = "lemma triv : forall x, x = x.\n";
        let state = backend.parse_string(ec).await.expect("parse_string");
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
        assert!(names.contains(&"wp"), "expected 'wp' tactic");
        assert!(names.contains(&"rnd"), "expected 'rnd' tactic");
    }

    /// Behaviour read from `src/ec.ml` in the EasyCrypt source: silent and
    /// exit 0 on success, exit 1 on an error. EasyCrypt itself was not
    /// available to run.
    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_is_the_exit_status_of_a_proof_without_admit() {
        let dir = tempfile::tempdir().unwrap();
        let exe = dir.path().join("easycrypt");
        super::super::test_fixture::write_executable(
            &exe,
            "#!/bin/sh\n[ \"$1\" = compile ] || exit 9\n\
             if grep -q 'false' \"$2\"; then echo '[critical] [line 2] cannot prove goal'; exit 1; fi\n",
        );
        let b = EasyCryptBackend::new(ProverConfig {
            executable: exe,
            ..Default::default()
        });
        for (source, want) in [
            (
                "lemma a : true. (* admit *)\nproof. trivial. qed.",
                Some(true),
            ),
            ("lemma a : false.\nproof. trivial. qed.", Some(false)),
            ("lemma a : 1 = 2.\nproof. admit. qed.", None),
            ("lemma a : 1 = 2.\nproof.\nadmitted.", None),
            ("op x : int.", None),
            ("", None),
        ] {
            let state = b.parse_string(source).await.unwrap();
            assert_eq!(b.verify_proof(&state).await.ok(), want, "{source}");
        }
        // A state with goals but no source has no proof to check.
        let mut state = ProofState::default();
        state.goals.push(Goal {
            id: "g".to_string(),
            target: Term::Const("1 = 1".to_string()),
            hypotheses: vec![],
        });
        assert!(b.verify_proof(&state).await.is_err());
    }
}
