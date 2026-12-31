// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
// SPDX-License-Identifier: MPL-2.0
// (MPL-2.0 is automatic legal fallback until PMPL is formally recognised)

//! Rust ↔ Julia coprocessor bridge.
//!
//! Routes ops the in-process backends cannot serve to Julia-side coprocessor
//! implementations — `LowLevel.jl` (CPU/GPU/NPU/TPU/QPU/PPU/DSP/FPGA/IOPU
//! dispatch), `ProvenCrypto.jl`, `KnotTheory.jl`, etc.
//!
//! Transport is HTTP+JSON to `http://127.0.0.1:8090/coprocessor/dispatch`,
//! consistent with the GNN endpoint convention.  The Cap'n Proto IPC path
//! described in `src/julia/ipc.jl` is the future home; gating is the same
//! L3 Tier-1 green for ≥ 7 days.
//!
//! This module only carries the *transport*; the Julia endpoint is in
//! `src/julia/coprocessor.jl`.  Bridge probe is non-throwing — callers
//! check `health()` before routing.

use anyhow::{anyhow, Context, Result};
use async_trait::async_trait;
use serde::{Deserialize, Serialize};
use std::time::Duration;

use super::trust::CoprocessorTrustTier;
use super::types::{
    CoprocessorCapabilities, CoprocessorHealth, CoprocessorKind, CoprocessorOp, CoprocessorOutcome,
};
use super::Coprocessor;

/// Default Julia coprocessor endpoint.  Overridable via `ECHIDNA_JULIA_COPROC_URL`.
const DEFAULT_URL: &str = "http://127.0.0.1:8090/coprocessor/dispatch";

/// Default request timeout (matches GNN endpoint convention).
const DEFAULT_TIMEOUT_SECS: u64 = 30;

/// HTTP client to the Julia coprocessor router.
///
/// Holds a `reqwest::Client` with sensible timeouts.  The bridge does NOT
/// claim a `CoprocessorKind` of its own — it is a *transport* that wraps
/// a Julia-side backend whose kind is reported by the endpoint at construction.
pub struct JuliaCoprocessorBridge {
    /// The kind of the Julia-side coprocessor this bridge fronts.
    /// Echoed by the Julia endpoint at registration so capabilities query
    /// once at startup; refreshed if the endpoint reports a change.
    kind: CoprocessorKind,

    /// Capabilities reported by the Julia side at startup.
    capabilities: CoprocessorCapabilities,

    /// Current liveness — updated by `probe()`.
    health: CoprocessorHealth,

    /// Endpoint URL.
    url: String,

    /// HTTP client.
    client: reqwest::Client,
}

fn service_url() -> String {
    std::env::var("ECHIDNA_JULIA_COPROC_URL").unwrap_or_else(|_| DEFAULT_URL.to_string())
}

impl JuliaCoprocessorBridge {
    /// Construct a bridge with reported `kind` and assumed capabilities.
    /// Call `probe()` afterwards to refresh `health` and `capabilities`
    /// from the live endpoint.
    /// Returns an error if the HTTP client cannot be initialized.
    pub fn new(kind: CoprocessorKind, capabilities: CoprocessorCapabilities) -> Result<Self> {
        Self::with_builder(kind, capabilities, crate::http::client_for(&service_url()))
    }

    fn with_builder(
        kind: CoprocessorKind,
        capabilities: CoprocessorCapabilities,
        builder: reqwest::ClientBuilder,
    ) -> Result<Self> {
        let client = builder
            .timeout(Duration::from_secs(DEFAULT_TIMEOUT_SECS))
            .build()
            .context("Failed to create HTTP client for Julia coprocessor bridge")?;
        Ok(JuliaCoprocessorBridge {
            kind,
            capabilities,
            health: CoprocessorHealth::Unhealthy, // until probed
            url: service_url(),
            client,
        })
    }

    /// Non-throwing reachability probe — updates `self.health`.
    /// Returns the new health value.
    pub async fn probe(&mut self) -> CoprocessorHealth {
        let probe_url = self.url.trim_end_matches("/dispatch").to_string() + "/health";
        match self
            .client
            .get(&probe_url)
            .timeout(Duration::from_millis(200))
            .send()
            .await
        {
            Ok(r) if r.status().is_success() => {
                self.health = CoprocessorHealth::Healthy;
            },
            Ok(_) => self.health = CoprocessorHealth::Degraded,
            Err(_) => self.health = CoprocessorHealth::Unhealthy,
        }
        self.health
    }
}

/// Wire envelope for `/coprocessor/dispatch`.
#[derive(Debug, Serialize)]
struct DispatchRequest<'a> {
    /// Backend kind, e.g. "Math".  The Julia router uses this to select
    /// a specific Julia backend (LowLevel.jl, ProvenCrypto.jl, …).
    kind: &'a str,
    /// The op variant name + payload, serialised as the existing
    /// `CoprocessorOp` enum tag (Serde external tagging).
    op: &'a CoprocessorOp,
}

/// Wire response for `/coprocessor/dispatch`.
///
/// The Julia endpoint either returns a `CoprocessorOutcome`-shaped JSON
/// object on success, or an error string in `error` for transport / Julia
/// runtime failures.  Failure-from-the-op (well-formed input, op refused)
/// comes back as `CoprocessorOutcome::Failure`, not as `error`.
#[derive(Debug, Deserialize)]
struct DispatchResponse {
    outcome: Option<CoprocessorOutcome>,
    error: Option<String>,
}

#[async_trait]
impl Coprocessor for JuliaCoprocessorBridge {
    fn kind(&self) -> CoprocessorKind {
        self.kind
    }

    fn capabilities(&self) -> &CoprocessorCapabilities {
        &self.capabilities
    }

    fn health(&self) -> CoprocessorHealth {
        self.health
    }

    fn trust_tier(&self) -> CoprocessorTrustTier {
        CoprocessorTrustTier::JuliaBridged
    }

    async fn dispatch(&self, op: CoprocessorOp) -> Result<CoprocessorOutcome> {
        let body = DispatchRequest {
            kind: kind_name(self.kind),
            op: &op,
        };
        let resp = self
            .client
            .post(&self.url)
            .json(&body)
            .send()
            .await
            .map_err(|e| anyhow!("julia bridge transport error: {e}"))?;

        if !resp.status().is_success() {
            let status = resp.status();
            let text = resp.text().await.unwrap_or_default();
            return Err(anyhow!("julia bridge HTTP {status}: {text}"));
        }

        let parsed: DispatchResponse = resp
            .json()
            .await
            .map_err(|e| anyhow!("julia bridge response parse error: {e}"))?;

        if let Some(err) = parsed.error {
            return Ok(CoprocessorOutcome::Failure(err));
        }
        parsed
            .outcome
            .ok_or_else(|| anyhow!("julia bridge response missing both outcome and error"))
    }
}

fn kind_name(k: CoprocessorKind) -> &'static str {
    match k {
        CoprocessorKind::Math => "Math",
        CoprocessorKind::Vector => "Vector",
        CoprocessorKind::Tensor => "Tensor",
        CoprocessorKind::Crypto => "Crypto",
        CoprocessorKind::Physics => "Physics",
        // FlintMath / Dsp / Audio / Graphics / Fpga / Io are in-process
        // Rust backends; they would not normally be fronted by the Julia
        // bridge, but the name is present for completeness so this match
        // stays exhaustive.
        CoprocessorKind::FlintMath => "FlintMath",
        CoprocessorKind::Dsp => "Dsp",
        CoprocessorKind::Io => "Io",
        CoprocessorKind::Graphics => "Graphics",
        CoprocessorKind::Audio => "Audio",
        CoprocessorKind::Fpga => "Fpga",
        // Phase 2b subprocess CAS backends.  Normally backed by their own
        // native subprocess; names are present so this match stays exhaustive.
        CoprocessorKind::PariGp => "PariGp",
        CoprocessorKind::Maxima => "Maxima",
        CoprocessorKind::Singular => "Singular",
        CoprocessorKind::Gap => "Gap",
        CoprocessorKind::Macaulay2 => "Macaulay2",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_http_client_build_error_is_returned() {
        let error = JuliaCoprocessorBridge::with_builder(
            CoprocessorKind::Math,
            CoprocessorCapabilities::default(),
            reqwest::Client::builder().user_agent("invalid\nheader"),
        )
        .err()
        .expect("invalid HTTP headers must reject bridge construction");
        assert!(error.downcast_ref::<reqwest::Error>().unwrap().is_builder());
        assert!(error.to_string().contains("Julia coprocessor bridge"));
    }

    #[test]
    fn test_http_client_construction_does_not_claim_health() {
        let bridge =
            JuliaCoprocessorBridge::new(CoprocessorKind::Math, CoprocessorCapabilities::default())
                .expect("Julia bridge HTTP client should initialize");
        assert_eq!(bridge.health(), CoprocessorHealth::Unhealthy);
    }
}
