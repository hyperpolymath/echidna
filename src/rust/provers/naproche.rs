// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
//
//! Naproche — controlled natural-language (ForTheL) proof checker.
//! Unique in echidna's roster: proofs are written in restricted English,
//! not a programming-language-adjacent syntax. ML corpus value is high
//! because the token distribution is unlike any other prover.
//! Vendor: github.com/naproche/naproche

#![allow(dead_code)]
use super::process::{version_limit, OutputWithin};
use super::{ProverBackend, ProverConfig, ProverKind};
use crate::core::{Context as ProofContext, Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{anyhow, Context as AnyhowContext, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

/// Whether a ForTheL text switches the verifier off with an instruction such
/// as `[prove off]` or `[check no]`. Naproche then skips the obligations that
/// follow, reports success and exits 0.
fn turns_checking_off(text: &str) -> bool {
    text.split('[').skip(1).any(|rest| {
        let words: Vec<&str> = rest
            .split(']')
            .next()
            .unwrap_or("")
            .split_whitespace()
            .collect();
        matches!(words[..], ["prove" | "check", "off" | "no"])
    })
}

pub struct NaprocheBackend {
    config: ProverConfig,
}
impl NaprocheBackend {
    pub fn new(c: ProverConfig) -> Self {
        Self { config: c }
    }
    fn binary(&self) -> PathBuf {
        if self.config.executable.as_os_str().is_empty() {
            PathBuf::from("naproche")
        } else {
            self.config.executable.clone()
        }
    }
}

#[async_trait]
impl ProverBackend for NaprocheBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Naproche
    }
    async fn version(&self) -> Result<String> {
        match Command::new(self.binary())
            .arg("--version")
            .output_within(version_limit(self.config.timeout))
            .await
        {
            Ok(o) if o.status.success() => {
                Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
            },
            Ok(_) => Ok("naproche@unavailable".into()),
            Err(_) => Ok("naproche@not-installed".into()),
        }
    }
    async fn parse_file(&self, p: PathBuf) -> Result<ProofState> {
        let c = super::bounded_read_proof_file(&p)
            .await
            .with_context(|| format!("Naproche: reading {}", p.display()))?;
        self.parse_string(&c).await
    }
    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut s = ProofState {
            goals: vec![Goal {
                id: "naproche-file".into(),
                target: Term::Const(content.into()),
                hypotheses: vec![],
            }],
            context: ProofContext::default(),
            proof_script: vec![],
            metadata: Default::default(),
        };
        s.metadata.insert(
            "naproche_source".into(),
            serde_json::Value::String(content.into()),
        );
        Ok(s)
    }
    async fn apply_tactic(&self, s: &ProofState, t: &Tactic) -> Result<TacticResult> {
        let mut n = s.clone();
        n.proof_script.push(t.clone());
        Ok(TacticResult::Success(n))
    }
    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        let src = super::verdict::required_source("Naproche", state, "naproche_source")?;
        if turns_checking_off(src) {
            return Err(anyhow!(
                "Naproche: the text turns proving or checking off, so a pass is not a proof"
            ));
        }
        let dir = tempfile::Builder::new()
            .prefix("echidna-naproche-")
            .tempdir()
            .context("Naproche: tempdir")?;
        let input = dir.path().join("check.ftl");
        tokio::fs::write(&input, src.as_bytes())
            .await
            .context("Naproche: writing")?;
        let mut cmd = Command::new(self.binary());
        cmd.arg(&input)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        for a in &self.config.args {
            cmd.arg(a);
        }
        match cmd.output_within(self.config.timeout).await {
            Ok(o) if o.status.success() => Ok(true),
            Ok(_) => Ok(false),
            Err(e) => Err(anyhow!("Naproche: binary not runnable: {}", e)),
        }
    }
    async fn export(&self, s: &ProofState) -> Result<String> {
        Ok(s.metadata
            .get("naproche_source")
            .and_then(|v| v.as_str())
            .map(String::from)
            .unwrap_or_default())
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // Naproche is a controlled-natural-language proof checker.
        // Its proof steps follow mathematical English conventions.
        let tactics = vec![
            Tactic::Custom {
                prover: "naproche".to_string(),
                command: "proof".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "naproche".to_string(),
                command: "assume".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "naproche".to_string(),
                command: "then".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "naproche".to_string(),
                command: "by contradiction".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "naproche".to_string(),
                command: "cases".to_string(),
                args: vec![],
            },
            Tactic::Assumption,
        ];
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "naproche", tactics, limit)
                .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Naproche has no built-in theorem-search interface.
        Ok(vec![])
    }
    fn config(&self) -> &ProverConfig {
        &self.config
    }
    fn set_config(&mut self, c: ProverConfig) {
        self.config = c;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn kind_is_naproche() {
        assert_eq!(
            NaprocheBackend::new(ProverConfig::default()).kind(),
            ProverKind::Naproche
        );
    }
    /// `(source, output, exit status, proved)`; statuses from Naproche's
    /// `SAD/Main.hs`, not a real run.
    const VERDICT_RUNS: &[(&str, &str, i32, bool)] = &[
        (
            "Theorem. Contradiction implies contradiction.",
            "sections 1 - goals 1 - proved 1\n",
            0,
            true,
        ),
        (
            "Theorem. Contradiction.",
            "sections 1 - goals 1 - failed 1\n",
            1,
            false,
        ),
        (
            "[prove off]\nTheorem. Contradiction.",
            "sections 1 - goals 0\n",
            0,
            false,
        ),
        (
            "[ check  no ]\nTheorem. Contradiction.",
            "sections 1 - goals 0\n",
            0,
            false,
        ),
        ("", "sections 0 - goals 0\n", 0, false),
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
            let backend = NaprocheBackend::new(ProverConfig {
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
        let backend = NaprocheBackend::new(ProverConfig::default());
        assert!(!backend
            .verify_proof(&ProofState::default())
            .await
            .unwrap_or(false));
    }
}
