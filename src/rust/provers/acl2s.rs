// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>

//! ACL2s — sibling dialect to ACL2 with richer type annotations and
//! "session" extensions (Northeastern). Same Common-Lisp foundation
//! and same proof theory, but different binary, different default
//! libraries, and different user base. Kept as its own `ProverKind`
//! because the corpus grows separately and the default tactic
//! distributions diverge enough that an ML policy trained on ACL2
//! proofs alone won't be optimal for ACL2s and vice versa.

#![allow(dead_code)]

use super::process::{version_limit, OutputWithin};
use anyhow::{Context as AnyhowContext, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use tokio::process::Command;

use super::{ProverBackend, ProverConfig, ProverKind};
use crate::core::{Context as ProofContext, Goal, ProofState, Tactic, TacticResult, Term};

pub struct Acl2sBackend {
    config: ProverConfig,
}

impl Acl2sBackend {
    pub fn new(config: ProverConfig) -> Self {
        Acl2sBackend { config }
    }

    fn binary(&self) -> PathBuf {
        if self.config.executable.as_os_str().is_empty() {
            PathBuf::from("acl2s")
        } else {
            self.config.executable.clone()
        }
    }
}

#[async_trait]
impl ProverBackend for Acl2sBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::ACL2s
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
            Ok(_) => Ok("acl2s@unavailable".to_string()),
            Err(_) => Ok("acl2s@not-installed".to_string()),
        }
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .with_context(|| format!("ACL2s: reading {}", path.display()))?;
        self.parse_string(&content).await
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut state = ProofState {
            goals: vec![Goal {
                id: "acl2s-file".to_string(),
                target: Term::Const(content.to_string()),
                hypotheses: vec![],
            }],
            context: ProofContext::default(),
            proof_script: vec![],
            metadata: Default::default(),
        };
        state.metadata.insert(
            "acl2s_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        Ok(state)
    }

    async fn apply_tactic(&self, state: &ProofState, tactic: &Tactic) -> Result<TacticResult> {
        let mut new_state = state.clone();
        new_state.proof_script.push(tactic.clone());
        Ok(TacticResult::Success(new_state))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // An ACL2s image reads events from standard input as ACL2 does, and
        // like ACL2 exits 0 after a failed event.
        let source = super::verdict::required_source("ACL2s", state, "acl2s_source")?;
        let mut cmd = Command::new(self.binary());
        cmd.args(&self.config.args);
        super::acl2::run_acl2_events("ACL2s", cmd, source, self.config.timeout).await
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        Ok(state
            .metadata
            .get("acl2s_source")
            .and_then(|v| v.as_str())
            .map(ToOwned::to_owned)
            .unwrap_or_default())
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // ACL2s (ACL2 Sedan) is a pedagogical IDE for ACL2. Its proof strategy
        // hints are ACL2 :hints keyword arguments and defthm patterns.
        let tactics = vec![
            Tactic::Custom {
                prover: "acl2s".to_string(),
                command: "hint".to_string(),
                args: vec![":hints ((\"Goal\" :induct t))".to_string()],
            },
            Tactic::Custom {
                prover: "acl2s".to_string(),
                command: "hint".to_string(),
                args: vec![":hints ((\"Goal\" :in-theory (enable ...)))".to_string()],
            },
            Tactic::Custom {
                prover: "acl2s".to_string(),
                command: "hint".to_string(),
                args: vec![":hints ((\"Goal\" :use (:instance lemma ...)))".to_string()],
            },
            Tactic::Custom {
                prover: "acl2s".to_string(),
                command: "prove".to_string(),
                args: vec![],
            },
            Tactic::Simplify,
        ];
        Ok(crate::provers::gnn_augment_tactics(&self.config, state, "acl2s", tactics, limit).await)
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // ACL2s theorem search requires a running ACL2 session with the
        // appropriate libraries loaded; return empty as fallback.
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

    /// ACL2s is an ACL2 image, and ACL2 exits 0 after a failed event (seen in
    /// a real ACL2 8.5), so a clean exit alone is not a proof.
    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_a_clean_exit_is_not_a_proof() {
        let dir = tempfile::tempdir().unwrap();
        let exe = dir.path().join("acl2s");
        super::super::test_fixture::write_executable(
            &exe,
            "#!/bin/sh\n[ $# -gt 0 ] && exit 0\ncat > /dev/null\necho '******** FAILED ********'\n",
        );
        let backend = Acl2sBackend::new(ProverConfig {
            executable: exe,
            ..Default::default()
        });
        let state = backend
            .parse_string("(defthm bad (equal x y))")
            .await
            .unwrap();
        assert!(!backend.verify_proof(&state).await.unwrap());
        assert!(backend.verify_proof(&ProofState::default()).await.is_err());
        let blank = backend.parse_string(" \n").await.unwrap();
        assert!(backend.verify_proof(&blank).await.is_err());
    }

    #[test]
    fn kind_is_acl2s() {
        let backend = Acl2sBackend::new(ProverConfig::default());
        assert_eq!(backend.kind(), ProverKind::ACL2s);
    }
}
