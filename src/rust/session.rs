// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>

//! A proof that a server works on for a client, step by step.
//!
//! The REST, GraphQL and gRPC servers all keep such sessions. They share this
//! one, so that they agree on the one thing that matters: a proof is
//! [`Standing::Proved`] when its prover has checked it and said so, and on no
//! other ground. That no goal is left is not such a ground. A parser that finds
//! none leaves none either.

use crate::core::{ProofState, Tactic, TacticResult};
use crate::dispatch::{parsed_nothing, EMPTY_PARSE_REASON};
use crate::provers::outcome::ProverOutcome;
use crate::provers::ProverBackend;

const UNCONFIRMED: &str = "No goal is left, but the prover has not confirmed the proof as a \
                           whole. Submit the finished proof to have it checked.";

/// What `prover` says of the proof. That it could not be asked is an outcome too.
pub async fn judge(prover: &dyn ProverBackend, state: &ProofState) -> ProverOutcome {
    prover
        .check(state)
        .await
        .unwrap_or_else(|error| ProverOutcome::SystemError {
            detail: format!("{error:#}"),
        })
}

/// How a proof stands.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Standing {
    /// The prover has checked it.
    Proved,
    /// Goals are left to prove, or the prover has not confirmed that none is.
    Open,
    /// The prover does not accept it as it was submitted.
    Refused,
    /// The prover did not finish in time.
    TimedOut,
    /// There is no verdict: the prover, or echidna, failed.
    Failed,
}

/// A prover, and the proof it is working on.
pub struct Session {
    pub prover: Box<dyn ProverBackend>,
    pub state: ProofState,
    standing: Standing,
    reason: Option<String>,
}

impl Session {
    /// Reads `content` and has the prover check it.
    ///
    /// # Errors
    ///
    /// When the prover's parser refuses `content`, or finds nothing in it.
    pub async fn open(prover: Box<dyn ProverBackend>, content: &str) -> anyhow::Result<Self> {
        let state = prover.parse_string(content).await?;
        anyhow::ensure!(!parsed_nothing(&state), EMPTY_PARSE_REASON);
        let mut session = Self {
            prover,
            state,
            standing: Standing::Open,
            reason: None,
        };
        session.check().await;
        Ok(session)
    }

    pub fn standing(&self) -> Standing {
        self.standing
    }

    /// Why there is no proof, unless it is that goals are left.
    pub fn reason(&self) -> Option<&str> {
        self.reason.as_deref()
    }

    /// Applies `tactic`. Says why, when it does not apply; the proof is then
    /// as it was. Once no goal is left, the prover checks the proof.
    ///
    /// # Errors
    ///
    /// When the prover cannot be asked.
    pub async fn apply(&mut self, tactic: &Tactic) -> anyhow::Result<Result<(), String>> {
        match self.prover.apply_tactic(&self.state, tactic).await? {
            TacticResult::Success(state) => self.state = state,
            TacticResult::QED => {
                self.state.goals.clear();
                self.state.proof_script.push(tactic.clone());
            },
            TacticResult::Error(reason) => return Ok(Err(reason)),
        }
        (self.standing, self.reason) = (Standing::Open, None);
        if self.state.is_complete() {
            self.check().await;
        }
        // A prover that checks the text as it was submitted does not see the tactics.
        // Then it neither confirms nor refuses what they did.
        if self.standing == Standing::Refused {
            (self.standing, self.reason) = (Standing::Open, Some(UNCONFIRMED.to_string()));
        }
        Ok(Ok(()))
    }

    async fn check(&mut self) {
        (self.standing, self.reason) = match judge(&*self.prover, &self.state).await {
            ProverOutcome::Proved { .. } => (Standing::Proved, None),
            ProverOutcome::NoProofFound { .. } if !self.state.is_complete() => {
                (Standing::Open, None)
            },
            ProverOutcome::NoProofFound { reason, .. } => {
                let reason = reason.unwrap_or_else(|| "The prover did not accept it".to_string());
                (Standing::Refused, Some(reason))
            },
            ProverOutcome::InvalidInput { reason, .. } => (Standing::Refused, Some(reason)),
            ProverOutcome::Timeout { limit_secs } => (
                Standing::TimedOut,
                Some(format!("The prover did not finish in {limit_secs} s")),
            ),
            other => (Standing::Failed, Some(other.to_string())),
        };
    }
}
