// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
//
//! λProlog — higher-order logic programming with HOAS. Teyjus and Elpi
//! are the main implementations; this backend invokes whichever is on
//! PATH via the config. Complementary to Abella — both do HOAS but
//! λProlog emphasises the *specification* side where Abella adds the
//! *reasoning* side. Serves `TypeDiscipline::Nominal` alongside Abella.
//! Vendor: github.com/teyjus/teyjus or github.com/LPCIC/elpi

#![allow(dead_code)]
use super::process::{version_limit, OutputWithin};
use super::{ProverBackend, ProverConfig, ProverKind};
use crate::core::{Context as ProofContext, Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{anyhow, Context as AnyhowContext, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

/// Whether a query was solved.
///
/// Loading a module proves nothing, and both simulators exit 0 when a query
/// fails. A solved query prints `yes` in Teyjus (`simulatorfront.ml`, which
/// prints `no (more) solutions` otherwise) and `Success:` in Elpi (`Failure`
/// otherwise).
fn query_succeeded(output: &str) -> bool {
    use super::verdict::has_line;
    (has_line(output, "yes") || has_line(output, "Success:"))
        && !has_line(output, "no (more) solutions")
        && !has_line(output, "Failure")
}

pub struct LambdaPrologBackend {
    config: ProverConfig,
}
impl LambdaPrologBackend {
    pub fn new(c: ProverConfig) -> Self {
        Self { config: c }
    }
    fn binary(&self) -> PathBuf {
        if self.config.executable.as_os_str().is_empty() {
            PathBuf::from("tjsim")
        } else {
            self.config.executable.clone()
        }
    }
}

#[async_trait]
impl ProverBackend for LambdaPrologBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::LambdaProlog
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
            Ok(_) => Ok("lambda-prolog@unavailable".into()),
            Err(_) => Ok("lambda-prolog@not-installed".into()),
        }
    }
    async fn parse_file(&self, p: PathBuf) -> Result<ProofState> {
        let c = super::bounded_read_proof_file(&p)
            .await
            .with_context(|| format!("λProlog: reading {}", p.display()))?;
        self.parse_string(&c).await
    }
    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut s = ProofState {
            goals: vec![Goal {
                id: "lambdaprolog-file".into(),
                target: Term::Const(content.into()),
                hypotheses: vec![],
            }],
            context: ProofContext::default(),
            proof_script: vec![],
            metadata: Default::default(),
        };
        s.metadata.insert(
            "lambda_prolog_source".into(),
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
        let src = super::verdict::required_source("λProlog", state, "lambda_prolog_source")?;
        if let Some(word) = src
            .split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .find(|word| matches!(*word, "print" | "output" | "printterm"))
        {
            return Err(anyhow!(
                "λProlog: the source uses `{word}`, so its output is not evidence of an answer"
            ));
        }
        let dir = tempfile::Builder::new()
            .prefix("echidna-lambda-prolog-")
            .tempdir()
            .context("λProlog: tempdir")?;
        let input = dir.path().join("check.mod");
        tokio::fs::write(&input, src.as_bytes())
            .await
            .context("λProlog: writing")?;
        let mut cmd = Command::new(self.binary());
        cmd.arg(&input)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        for a in &self.config.args {
            cmd.arg(a);
        }
        match cmd.output_within(self.config.timeout).await {
            Ok(o) => Ok(o.status.success() && query_succeeded(&super::verdict::combined(&o))),
            Err(e) => Err(anyhow!("λProlog: binary not runnable: {}", e)),
        }
    }
    async fn export(&self, s: &ProofState) -> Result<String> {
        Ok(s.metadata
            .get("lambda_prolog_source")
            .and_then(|v| v.as_str())
            .map(String::from)
            .unwrap_or_default())
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // λProlog (e.g. Teyjus, ELPI) is a higher-order logic programming
        // language; proofs are goal-directed search programs. Canonical
        // Prolog-style proof steps follow.
        let tactics = vec![
            Tactic::Custom {
                prover: "lambda_prolog".to_string(),
                command: "apply".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "lambda_prolog".to_string(),
                command: "backchain".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "lambda_prolog".to_string(),
                command: "cases".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "lambda_prolog".to_string(),
                command: "intros".to_string(),
                args: vec![],
            },
            Tactic::Assumption,
            Tactic::Simplify,
        ];
        Ok(crate::provers::gnn_augment_tactics(
            &self.config,
            state,
            "lambda_prolog",
            tactics,
            limit,
        )
        .await)
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // λProlog has no built-in theorem-search mechanism.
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
    fn kind_is_lambda_prolog() {
        assert_eq!(
            LambdaPrologBackend::new(ProverConfig::default()).kind(),
            ProverKind::LambdaProlog
        );
    }
    /// `(source, output, exit status, proved)`; formats from Teyjus'
    /// `simulatorfront.ml`, not a real run.
    const VERDICT_RUNS: &[(&str, &str, i32, bool)] = &[
        ("module check. p. ?- p.", "\nyes\n\n", 0, true),
        ("module check. p.", "\nno (more) solutions\n\n", 0, false),
        ("module check. p.", "", 0, false),
        ("module check. p :- print \"yes\\n\".", "yes\n", 0, false),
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
            let backend = LambdaPrologBackend::new(ProverConfig {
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
        let backend = LambdaPrologBackend::new(ProverConfig::default());
        assert!(!backend
            .verify_proof(&ProofState::default())
            .await
            .unwrap_or(false));
    }
}
