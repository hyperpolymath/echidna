// SPDX-FileCopyrightText: 2025 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
// SPDX-License-Identifier: MPL-2.0

//! `POST /api/prove`.

use super::{AppError, AppState};
use anyhow::Result;
use axum::{extract::State, Json};
use echidna::ProverKind;
use serde::{Deserialize, Serialize};
use tracing::info;

/// Prove theorem endpoint. Runs the dispatcher's trust pipeline (integrity
/// gate, axiom tracking, trust level) in every build (owner ruling
/// 2026-12-07), so `success` is the dispatcher's verdict. Under the
/// `verisim` feature the dispatcher also writes each result to VeriSimDB.
pub(super) async fn prove_handler(
    State(app_state): State<AppState>,
    Json(req): Json<ProveRequest>,
) -> Result<Json<ProveResponse>, AppError> {
    info!("Prove request for prover: {:?}", req.prover);

    // The dispatcher's message is not forwarded: it may carry internal paths
    // or prover output.
    let result = app_state
        .dispatcher
        .verify_proof(req.prover, &req.content)
        .await
        .map_err(|e| AppError::VerificationError(e.to_string()))?;

    let message = if result.verified {
        "Proof verified successfully".to_string()
    } else {
        format!(
            "Proof not verified: outcome {}, trust level {}",
            result.outcome.status_str(),
            result.trust_level as u8
        )
    };
    Ok(Json(ProveResponse {
        success: result.verified,
        goals: result.goals_remaining,
        message,
        trust_level: result.trust_level as u8,
        sandbox: result.sandbox,
    }))
}

// ========== Request/Response Types ==========

/// `timeout` and `neural` are accepted for compatibility. The server's
/// dispatcher timeout applies, and this route does no neural premise
/// selection.
#[derive(Deserialize)]
pub(super) struct ProveRequest {
    prover: ProverKind,
    content: String,
    #[allow(dead_code)]
    timeout: Option<u64>,
    #[allow(dead_code)]
    neural: Option<bool>,
}

#[derive(Serialize)]
pub(super) struct ProveResponse {
    /// The dispatcher verified the proof: the prover proved it and the trust
    /// level meets the configured minimum.
    success: bool,
    goals: usize,
    message: String,
    /// 1 to 5. Level 1 means the solver binary failed the integrity gate,
    /// among other causes.
    trust_level: u8,
    /// How the prover's program was confined, `none` or `bwrap`; `null` when no
    /// program ran.
    sandbox: Option<echidna::provers::SandboxMode>,
}
