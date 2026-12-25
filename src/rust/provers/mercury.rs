// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
//
//! Mercury — pure logic programming with polymorphic types and modes.
//! Distinguishing features: strong static typing, deterministic modes,
//! uniqueness types. Proof-adjacent via termination / determinism proofs
//! on Mercury predicates. File extension .m (content-aware detection
//! disambiguates from OCaml .ml — OCaml is .ml, Mercury is .m).
//! Vendor: www.mercurylang.org / github.com/Mercury-Language/mercury

#![allow(dead_code)]
use super::process::{version_limit, OutputWithin};
use super::{ProverBackend, ProverConfig, ProverKind};
use crate::core::{Context as ProofContext, Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{anyhow, Context as AnyhowContext, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

pub struct MercuryBackend {
    config: ProverConfig,
}
impl MercuryBackend {
    pub fn new(c: ProverConfig) -> Self {
        Self { config: c }
    }
    fn binary(&self) -> PathBuf {
        if self.config.executable.as_os_str().is_empty() {
            PathBuf::from("mmc")
        } else {
            self.config.executable.clone()
        }
    }
}

#[async_trait]
impl ProverBackend for MercuryBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Mercury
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
            Ok(_) => Ok("mercury@unavailable".into()),
            Err(_) => Ok("mercury@not-installed".into()),
        }
    }
    async fn parse_file(&self, p: PathBuf) -> Result<ProofState> {
        let c = super::bounded_read_proof_file(&p)
            .await
            .with_context(|| format!("Mercury: reading {}", p.display()))?;
        self.parse_string(&c).await
    }
    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut s = ProofState {
            goals: vec![Goal {
                id: "mercury-file".into(),
                target: Term::Const(content.into()),
                hypotheses: vec![],
            }],
            context: ProofContext::default(),
            proof_script: vec![],
            metadata: Default::default(),
        };
        s.metadata.insert(
            "mercury_source".into(),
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
        let src = super::verdict::required_source("Mercury", state, "mercury_source")?;
        let dir = tempfile::Builder::new()
            .prefix("echidna-mercury-")
            .tempdir()
            .context("Mercury: tempdir")?;
        let input = dir.path().join("check.m");
        tokio::fs::write(&input, src.as_bytes())
            .await
            .context("Mercury: writing")?;
        let mut cmd = Command::new(self.binary());
        cmd.arg("--check")
            .arg(&input)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        for a in &self.config.args {
            cmd.arg(a);
        }
        match cmd.output_within(self.config.timeout).await {
            Ok(o) if o.status.success() => Ok(true),
            Ok(_) => Ok(false),
            Err(e) => Err(anyhow!("Mercury: binary not runnable: {}", e)),
        }
    }
    async fn export(&self, s: &ProofState) -> Result<String> {
        Ok(s.metadata
            .get("mercury_source")
            .and_then(|v| v.as_str())
            .map(String::from)
            .unwrap_or_default())
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // Mercury is a logic/functional language with a strict mode system.
        // Proofs proceed by logic programming resolution; key steps follow.
        let tactics = vec![
            Tactic::Custom {
                prover: "mercury".to_string(),
                command: "solve".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "mercury".to_string(),
                command: "unify".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "mercury".to_string(),
                command: "determinism_check".to_string(),
                args: vec![],
            },
            Tactic::Assumption,
            Tactic::Simplify,
        ];
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "mercury", tactics, limit)
                .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Mercury has no built-in theorem-search interface.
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
    fn kind_is_mercury() {
        assert_eq!(
            MercuryBackend::new(ProverConfig::default()).kind(),
            ProverKind::Mercury
        );
    }
    /// `(source, output, exit status, proved)`; the exit status is the
    /// verdict. Not a real run.
    const VERDICT_RUNS: &[(&str, &str, i32, bool)] = &[
        (":- module check.", "", 0, true),
        (
            ":- module check. p :- 1.",
            "check.m:001: Error: syntax error.\n",
            1,
            false,
        ),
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
            let backend = MercuryBackend::new(ProverConfig {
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
        let backend = MercuryBackend::new(ProverConfig::default());
        assert!(!backend
            .verify_proof(&ProofState::default())
            .await
            .unwrap_or(false));
    }
}
