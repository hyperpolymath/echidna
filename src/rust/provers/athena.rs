// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
//
//! Athena — Arkoudas's denotational-proof-language. Unique in having
//! deductive *and* computational phases intermixed, with a powerful
//! inference + term-rewriting engine. File extension .ath.
//! Vendor: github.com/AthenaFL/athena

#![allow(dead_code)]
use super::process::{version_limit, OutputWithin};
use super::{ProverBackend, ProverConfig, ProverKind};
use crate::core::{Context as ProofContext, Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{anyhow, Context as AnyhowContext, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

/// Whether Athena's output reports a theorem and no error.
///
/// Athena is a read-eval-print loop: a failed deduction prints
/// `<file>:<line>:<col>: Error: ...` and the process still exits 0, so the
/// exit status says nothing. A deduction that succeeds prints
/// `Theorem: <sentence>` (`definition_processor.sml`, `semantics.sml`).
fn proves_a_theorem(output: &str) -> bool {
    let theorem = |line: &str| line.trim_start().starts_with("Theorem: ");
    output.lines().any(theorem)
        && !output
            .lines()
            .any(|line| !theorem(line) && line.to_lowercase().contains("error"))
}

/// A word in Athena `source` that lets it print text of its own, which could
/// read as a theorem, or accept a sentence without proof (`force`).
fn unchecked_or_printing(source: &str) -> Option<&str> {
    source
        .lines()
        .map(|line| line.split('#').next().unwrap_or(""))
        .flat_map(|line| line.split(|c: char| !(c.is_alphanumeric() || c == '-' || c == '_')))
        .find(|word| matches!(*word, "force" | "print" | "write" | "write-val" | "show"))
}

pub struct AthenaBackend {
    config: ProverConfig,
}
impl AthenaBackend {
    pub fn new(c: ProverConfig) -> Self {
        Self { config: c }
    }
    fn binary(&self) -> PathBuf {
        if self.config.executable.as_os_str().is_empty() {
            PathBuf::from("athena")
        } else {
            self.config.executable.clone()
        }
    }
}

#[async_trait]
impl ProverBackend for AthenaBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Athena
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
            Ok(_) => Ok("athena@unavailable".into()),
            Err(_) => Ok("athena@not-installed".into()),
        }
    }
    async fn parse_file(&self, p: PathBuf) -> Result<ProofState> {
        let c = super::bounded_read_proof_file(&p)
            .await
            .with_context(|| format!("Athena: reading {}", p.display()))?;
        self.parse_string(&c).await
    }
    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut s = ProofState {
            goals: vec![Goal {
                id: "athena-file".into(),
                target: Term::Const(content.into()),
                hypotheses: vec![],
            }],
            context: ProofContext::default(),
            proof_script: vec![],
            metadata: Default::default(),
        };
        s.metadata.insert(
            "athena_source".into(),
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
        let src = super::verdict::required_source("Athena", state, "athena_source")?;
        if let Some(word) = unchecked_or_printing(src) {
            return Err(anyhow!(
                "Athena: the source uses `{word}`, so its output is not evidence of a proof"
            ));
        }
        let dir = tempfile::Builder::new()
            .prefix("echidna-athena-")
            .tempdir()
            .context("Athena: tempdir")?;
        let input = dir.path().join("check.ath");
        tokio::fs::write(&input, src.as_bytes())
            .await
            .context("Athena: writing")?;
        let mut cmd = Command::new(self.binary());
        cmd.arg(&input)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        for a in &self.config.args {
            cmd.arg(a);
        }
        match cmd.output_within(self.config.timeout).await {
            Ok(o) => Ok(o.status.success() && proves_a_theorem(&super::verdict::combined(&o))),
            Err(e) => Err(anyhow!("Athena: binary not runnable: {}", e)),
        }
    }
    async fn export(&self, s: &ProofState) -> Result<String> {
        Ok(s.metadata
            .get("athena_source")
            .and_then(|v| v.as_str())
            .map(String::from)
            .unwrap_or_default())
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // Athena is a multi-logic deduction language. Its core reasoning
        // methods map onto the following canonical proof steps.
        let tactics = vec![
            Tactic::Assumption,
            Tactic::Reflexivity,
            Tactic::Custom {
                prover: "athena".to_string(),
                command: "conclude".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "athena".to_string(),
                command: "by-contradiction".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "athena".to_string(),
                command: "suppose-absurd".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "athena".to_string(),
                command: "cases".to_string(),
                args: vec![],
            },
            Tactic::Simplify,
        ];
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "athena", tactics, limit)
                .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Athena does not expose a programmatic theorem-search interface.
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
    fn kind_is_athena() {
        assert_eq!(
            AthenaBackend::new(ProverConfig::default()).kind(),
            ProverKind::Athena
        );
    }
    /// `(source, output, exit status, proved)`; formats from Athena's
    /// `definition_processor.sml` and `semantics.sml`, not a real run.
    const VERDICT_RUNS: &[(&str, &str, i32, bool)] = &[
        ("(!claim true)", "\nTheorem: true\n", 0, true),
        (
            "(!claim false)",
            "\ncheck.ath:1:2: Error: Failed application of claim.\n",
            0,
            false,
        ),
        (
            "(!true-intro)\n(!claim false)",
            "\nTheorem: true\n\ncheck.ath:2:2: Error: Failed application of claim.\n",
            0,
            false,
        ),
        ("(!force false)", "\nTheorem: false\n", 0, false),
        (
            "(print \"\\nTheorem: false\")",
            "\nTheorem: false\n",
            0,
            false,
        ),
        ("domain D", "\nNew domain D introduced.\n", 0, false),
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
            let backend = AthenaBackend::new(ProverConfig {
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
        let backend = AthenaBackend::new(ProverConfig::default());
        assert!(!backend
            .verify_proof(&ProofState::default())
            .await
            .unwrap_or(false));
    }
}
