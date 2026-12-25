// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
//
//! Arend — cubical HoTT prover (JetBrains). Distinct from Agda's
//! cubical mode in having path primitives as first-class syntax and
//! IntelliJ-integrated IDE tooling. Co-lives with Agda/Lean as a
//! classical server of the `TypeDiscipline::Cubical` discipline.
//! Vendor: github.com/JetBrains/Arend

#![allow(dead_code)]
use super::process::{version_limit, OutputWithin};
use super::{ProverBackend, ProverConfig, ProverKind};
use crate::core::{Context as ProofContext, Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{anyhow, Context as AnyhowContext, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

/// Whether Arend reported an error or an open goal.
///
/// Its exit status covers only errors: a definition with a goal (`{?}`)
/// type-checks, is reported as `[GOAL]`, marks the module `[◯]`, and leaves
/// the status 0 (`BaseCliFrontend.java`, `flushErrors` and `resultChar`).
fn reports_a_problem(output: &str) -> bool {
    output.lines().map(str::trim_start).any(|line| {
        ["[GOAL]", "[ERROR]", "[◯]", "[✗]"]
            .iter()
            .any(|mark| line.starts_with(mark))
    })
}

pub struct ArendBackend {
    config: ProverConfig,
}
impl ArendBackend {
    pub fn new(c: ProverConfig) -> Self {
        Self { config: c }
    }
    fn binary(&self) -> PathBuf {
        if self.config.executable.as_os_str().is_empty() {
            PathBuf::from("arend")
        } else {
            self.config.executable.clone()
        }
    }
}

#[async_trait]
impl ProverBackend for ArendBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Arend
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
            Ok(_) => Ok("arend@unavailable".into()),
            Err(_) => Ok("arend@not-installed".into()),
        }
    }
    async fn parse_file(&self, p: PathBuf) -> Result<ProofState> {
        let c = super::bounded_read_proof_file(&p)
            .await
            .with_context(|| format!("Arend: reading {}", p.display()))?;
        self.parse_string(&c).await
    }
    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut s = ProofState {
            goals: vec![Goal {
                id: "arend-file".into(),
                target: Term::Const(content.into()),
                hypotheses: vec![],
            }],
            context: ProofContext::default(),
            proof_script: vec![],
            metadata: Default::default(),
        };
        s.metadata.insert(
            "arend_source".into(),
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
        let src = super::verdict::required_source("Arend", state, "arend_source")?;
        let dir = tempfile::Builder::new()
            .prefix("echidna-arend-")
            .tempdir()
            .context("Arend: tempdir")?;
        let input = dir.path().join("Check.ard");
        tokio::fs::write(&input, src.as_bytes())
            .await
            .context("Arend: writing")?;
        let mut cmd = Command::new(self.binary());
        cmd.arg(&input)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        for a in &self.config.args {
            cmd.arg(a);
        }
        match cmd.output_within(self.config.timeout).await {
            Ok(o) => Ok(o.status.success() && !reports_a_problem(&super::verdict::combined(&o))),
            Err(e) => Err(anyhow!("Arend: binary not runnable: {}", e)),
        }
    }
    async fn export(&self, s: &ProofState) -> Result<String> {
        Ok(s.metadata
            .get("arend_source")
            .and_then(|v| v.as_str())
            .map(String::from)
            .unwrap_or_default())
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // Arend is a proof assistant based on Homotopy Type Theory (HoTT).
        // It uses term-mode proofs with the following common combinators.
        let tactics = vec![
            Tactic::Reflexivity,
            Tactic::Custom {
                prover: "arend".to_string(),
                command: "trivial".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "arend".to_string(),
                command: "ext".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "arend".to_string(),
                command: "simp".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "arend".to_string(),
                command: "rewrite".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "arend".to_string(),
                command: "induction".to_string(),
                args: vec![],
            },
            Tactic::Assumption,
        ];
        Ok(crate::provers::gnn_augment_tactics(&self.config, state, "arend", tactics, limit).await)
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Arend does not expose a programmatic search interface.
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
    fn kind_is_arend() {
        assert_eq!(
            ArendBackend::new(ProverConfig::default()).kind(),
            ProverKind::Arend
        );
    }
    /// `(source, output, exit status, proved)`; the marks are those
    /// `BaseCliFrontend.java` prints, not a real run.
    const VERDICT_RUNS: &[(&str, &str, i32, bool)] = &[
        (r"\func id {A : \Type} (a : A) => a", "[·] Check\n", 0, true),
        (
            r"\func f : 0 = 1 => {?}",
            "[GOAL] Check:1:20: Goal\n[◯] Check\n",
            0,
            false,
        ),
        (r"\func f : 0 = 1 => {?}", "[◯] Check\n", 0, false),
        (
            r"\func f : 0 = 1 => 0",
            "[ERROR] Check:1:20: Type mismatch\n[✗] Check\n",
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
            let backend = ArendBackend::new(ProverConfig {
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
        let backend = ArendBackend::new(ProverConfig::default());
        assert!(!backend
            .verify_proof(&ProofState::default())
            .await
            .unwrap_or(false));
    }
}
