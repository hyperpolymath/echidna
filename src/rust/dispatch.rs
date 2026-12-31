// SPDX-License-Identifier: MPL-2.0

//! Prover dispatch module
//!
//! Connects the API layer to prover backends through the trust-hardening
//! pipeline: integrity check -> prove -> axiom scan -> trust level. Provers are
//! confined by bubblewrap unless the caller opts out; certificates are not checked
//! here (docs/DEBT.adoc C9).

use anyhow::{anyhow, Context, Result};
use serde::{Deserialize, Serialize};
#[cfg(feature = "verisim")]
use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::{Arc, Mutex};
use std::time::Instant;
use tracing::{info, warn};

use crate::diagnostics::{
    CircuitBreakerStateSnapshot, DegradationMode, HealthStatus, ProverHealth,
};
use crate::integrity::solver_integrity::{
    self_integrity_gate, verified_executable, IntegrityChecker, IntegrityStatus,
    SolverIntegrityReport,
};
use crate::llm::LlmAdvisor;
use crate::provers::outcome::{classify_anyhow_error, ProverOutcome};
use crate::provers::process::watched;
use crate::provers::{ProverConfig, ProverFactory, ProverKind, SandboxMode};
use crate::verification::axiom_tracker::{AxiomTracker, AxiomUsage, DangerLevel};
use crate::verification::confidence::{compute_trust_level, TrustFactors, TrustLevel};
use crate::verification::result_arbiter::{
    ArbitratedVerdict, ArbitrationPolicy, ProverAttempt, ResultArbiter,
};

#[cfg(feature = "chapel")]
use crate::proof_search::{ChapelParallelSearch, ProofSearchStrategy, CHAPEL_PROVERS};

/// The solver-integrity result for one prover, computed before any backend
/// starts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntegrityCheck {
    /// The prover runs an external binary, and this is the path of the one
    /// that matched its pin. Dispatch runs exactly this path.
    Binary(PathBuf),
    /// The prover's backend runs in echidna's own process, and the running
    /// echidna binary matched its pin (owner ruling 2026-12-07).
    InProcess,
    /// Not verified: no checker, a failed gate, or no verified binary the
    /// backend runs. The result is capped as unverified, and the string
    /// says why.
    Failed(String),
}

impl IntegrityCheck {
    /// Whether the prover passed the gate.
    pub fn passed(&self) -> bool {
        !matches!(self, IntegrityCheck::Failed(_))
    }
}

/// Where the proof to dispatch comes from.
#[derive(Debug, Clone, Copy)]
pub enum ProofSource<'a> {
    /// Proof text, parsed with the backend's `parse_string`.
    Content(&'a str),
    /// A proof file, parsed with the backend's `parse_file` (so a backend
    /// that resolves imports or a project from the file's place can).
    File(&'a std::path::Path),
}

/// Why `prover` failed the gate, from the reports the checker made.
fn gate_failure(prover: ProverKind, reports: &[SolverIntegrityReport]) -> String {
    if reports.is_empty() {
        return format!("no manifest entry pins a binary for {prover:?}");
    }
    let mut parts: Vec<String> = reports
        .iter()
        .map(|r| {
            let at = r
                .actual_path
                .as_ref()
                .map(|p| format!(" at {}", p.display()))
                .unwrap_or_default();
            let what = match r.status {
                IntegrityStatus::Verified => "verified, but not the binary the backend runs",
                IntegrityStatus::Tampered => "does not match its pin",
                IntegrityStatus::Missing => "not found",
                IntegrityStatus::Uninitialized => "not pinned (placeholder hash)",
                IntegrityStatus::Unchecked => "not checked",
            };
            format!("{}{at}: {what}", r.name)
        })
        .collect();
    parts.sort();
    parts.join("; ")
}

/// Why every prover fails the gate when the dispatcher has no checker.
const NO_MANIFEST_REASON: &str =
    "no solver manifest is loaded, so no binary is pinned (see ECHIDNA_SOLVER_MANIFEST)";

/// Per-prover record inside `RunDiagnostics`.  Captures what a single
/// backend returned during a dispatch run — used by the sanity suite and
/// by the Julia ML arbiter to reason about why a prover ruled one way.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PerProverRecord {
    /// Prover name (matches `format!("{:?}", ProverKind)`).
    pub prover: String,
    /// Exact outcome produced by this prover's `check()` call.
    pub outcome: ProverOutcome,
    /// Wall-clock time this prover spent, in milliseconds.
    pub elapsed_ms: u64,
}

/// Diagnostics payload attached to a `DispatchResult` when
/// `DispatchConfig.diagnostics` is `true`.  Holds the information needed
/// to audit the pipeline post-hoc — the normalised input actually sent to
/// the prover, which provers were tried, and what each one returned.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RunDiagnostics {
    /// The input after any echidna-side normalisation (whitespace trim,
    /// set-logic injection, etc.).  Exactly what the prover saw.
    pub normalized_input: String,
    /// Human-readable names of the provers that were actually invoked,
    /// in the order they ran.
    pub provers_selected: Vec<String>,
    /// One record per prover invocation.
    pub per_prover: Vec<PerProverRecord>,
}

/// Result of a dispatched proof verification
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DispatchResult {
    /// Whether the proof was verified
    pub verified: bool,
    /// Trust level assigned
    pub trust_level: TrustLevel,
    /// Which prover(s) verified the proof
    pub provers_used: Vec<String>,
    /// Proof time in milliseconds
    pub proof_time_ms: u64,
    /// Number of remaining goals
    pub goals_remaining: usize,
    /// The most dangerous axiom usage found, the first among equals (see
    /// `reported_axiom_usage`). Trust is capped on it.
    pub axiom_report: Option<AxiomUsage>,
    /// Certificate hash (if certificate was produced)
    pub certificate_hash: Option<String>,
    /// Human-readable message
    pub message: String,
    /// Whether cross-checking was used
    pub cross_checked: bool,
    /// Rich outcome of the *primary* prover — distinguishes proved from
    /// no-proof-found, timeout, inconsistent premises, etc.  Callers that
    /// only care about yes/no should still read `verified`.
    #[serde(default)]
    pub outcome: ProverOutcome,
    /// Populated only when the dispatcher was constructed with
    /// `DispatchConfig.diagnostics = true`.  Contains the normalised
    /// input and per-prover records.
    #[serde(default)]
    pub diagnostics: Option<RunDiagnostics>,
    /// True when arbitration found conclusive disagreement, all-timeout,
    /// high evidential conflict, or suspect premises. A `verified = false`
    /// with `needs_review = true` means "the provers could not settle it",
    /// not "the proof is bad".
    #[serde(default)]
    pub needs_review: bool,
    /// Full arbitration verdict for cross-checked dispatches: winning
    /// verdict, agreeing/disagreeing camps, conflict metric, and any
    /// policy-specific posterior/belief. `None` on single-prover paths.
    #[serde(default)]
    pub arbitration: Option<ArbitratedVerdict>,
    /// How the prover's program was confined. `None` when no program ran, for
    /// example because the backend works inside echidna.
    #[serde(default)]
    pub sandbox: Option<SandboxMode>,
}

/// Why a parse that produced nothing is refused.
pub const EMPTY_PARSE_REASON: &str = "Parse produced no goals, theorems, definitions, or axioms — \
     content not recognised by the selected prover backend";

/// True when a parse produced no goals, theorems, axioms, definitions or
/// variables. Exported, such a state is an empty file, which some backends
/// accept as proved, so dispatch refuses it as invalid input.
pub fn parsed_nothing(state: &crate::core::ProofState) -> bool {
    state.goals.is_empty()
        && state.context.theorems.is_empty()
        && state.context.axioms.is_empty()
        && state.context.definitions.is_empty()
        && state.context.variables.is_empty()
}

/// Configuration for the dispatch pipeline
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DispatchConfig {
    /// Enable cross-checking (portfolio solving)
    pub cross_check: bool,
    /// Minimum trust level required
    pub min_trust_level: TrustLevel,
    /// Enable axiom tracking
    pub track_axioms: bool,
    /// Enable certificate generation
    pub generate_certificates: bool,
    /// Timeout per prover in seconds
    pub timeout: u64,
    /// When `true`, attach a `RunDiagnostics` payload to every
    /// `DispatchResult`.  Costs a small amount of memory and allocation;
    /// default is `false` so production callers pay nothing.
    #[serde(default)]
    pub diagnostics: bool,
    /// Which mechanism fuses cross-checked prover outcomes into one
    /// verdict. Default `Portfolio` (categorical agreement) — the
    /// conservative pre-arbiter behaviour.
    #[serde(default)]
    pub arbitration_policy: ArbitrationPolicy,
}

impl Default for DispatchConfig {
    fn default() -> Self {
        Self {
            cross_check: false,
            min_trust_level: TrustLevel::Level2,
            track_axioms: true,
            generate_certificates: false,
            timeout: 300,
            diagnostics: false,
            arbitration_policy: ArbitrationPolicy::default(),
        }
    }
}

// ═══════════════════════════════════════════════════════════════════════
// VeriSimAdvisor — VeriSimDB-backed strategy advisor (feature = "verisim")
// ═══════════════════════════════════════════════════════════════════════

/// Map a lowercase prover-name string (as stored in VeriSimDB) to a
/// `ProverKind`.  Returns `None` for unrecognised names so callers can
/// fall back gracefully rather than picking a wrong prover.
///
/// The inverse of `crate::verisim_bridge::prover_kind_to_str`.
#[cfg(feature = "verisim")]
pub fn prover_kind_from_str(s: &str) -> Option<ProverKind> {
    use strum::IntoEnumIterator;
    // "other" stands for every prover VeriSimDB has no name for.
    ProverKind::iter()
        .filter(|_| s != "other")
        .find(|kind| crate::verisim_bridge::prover_kind_to_str(*kind) == s)
}

/// Select the highest-success-rate `ProverKind` from a name→rate map.
///
/// Iterates the map, converts each name via `prover_kind_from_str`, skips
/// unrecognised entries, and returns the variant with the largest `f32`
/// rate.  Falls back to `fallback` when the map is empty or no name is
/// recognised.
#[cfg(feature = "verisim")]
fn best_prover_or_fallback(rates: HashMap<String, f32>, fallback: ProverKind) -> ProverKind {
    rates
        .into_iter()
        .filter_map(|(name, rate)| prover_kind_from_str(&name).map(|k| (k, rate)))
        .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal))
        .map(|(kind, _)| kind)
        .unwrap_or(fallback)
}

/// VeriSimDB-backed strategy advisor.
///
/// Queries the `mv_prover_success_by_class` materialised view to suggest the
/// best-performing prover for a given obligation class.  Advisory only — the
/// trust pipeline remains inviolable and is never influenced by this advisor.
///
/// On any VeriSimDB error (network, parse, 404) the advisor silently returns
/// the caller-supplied fallback.  Proof execution must never block on DB
/// availability.
#[cfg(feature = "verisim")]
pub struct VeriSimAdvisor {
    /// HTTP client to VeriSimDB.
    client: crate::verisim_bridge::VeriSimDBClient,
}

#[cfg(feature = "verisim")]
impl VeriSimAdvisor {
    /// Create a new `VeriSimAdvisor` pointing at `base_url`.
    ///
    /// `base_url` is the root of the VeriSimDB HTTP API
    /// (e.g. `"http://verisimdb:7700"`).  Trailing slashes are stripped
    /// automatically by `VeriSimDBClient::new`.
    pub fn new(base_url: &str) -> Self {
        VeriSimAdvisor {
            client: crate::verisim_bridge::VeriSimDBClient::new(base_url),
        }
    }

    /// Suggest the best `ProverKind` for an obligation class.
    ///
    /// Queries `mv_prover_success_by_class` and returns the prover with the
    /// highest historical success rate.  Returns `fallback` when VeriSimDB
    /// is unreachable, has no data for the class, or no recognised prover
    /// name appears in the response.
    pub async fn suggest_prover(&self, obligation_class: &str, fallback: ProverKind) -> ProverKind {
        match self
            .client
            .query_prover_success_by_class(obligation_class)
            .await
        {
            Ok(rates) if !rates.is_empty() => {
                let best = best_prover_or_fallback(rates, fallback);
                info!(
                    "VeriSimAdvisor: obligation_class={} → {:?}",
                    obligation_class, best
                );
                best
            },
            Ok(_) => {
                // Empty map: no data yet for this class.
                info!(
                    "VeriSimAdvisor: no data for class={}, using fallback {:?}",
                    obligation_class, fallback
                );
                fallback
            },
            Err(e) => {
                warn!(
                    "VeriSimAdvisor: VeriSimDB query failed ({}); using fallback {:?}",
                    e, fallback
                );
                fallback
            },
        }
    }
}

/// Prover dispatcher that runs the full trust-hardening pipeline
pub struct ProverDispatcher {
    config: DispatchConfig,
    integrity_checker: Option<IntegrityChecker>,
    /// Optional frontier LLM advisor for intelligent dispatch optimisation.
    /// Advisory only — cannot influence trust levels.
    llm_advisor: Option<LlmAdvisor>,
    /// Optional VeriSimDB-backed strategy advisor.
    /// Uses historical success rates from `mv_prover_success_by_class` to
    /// route `verify_proof_verisim_guided`.  Advisory only — trust pipeline
    /// is inviolable.
    #[cfg(feature = "verisim")]
    verisim_advisor: Option<VeriSimAdvisor>,
    /// Optional VeriSimDB writer for closing the learning loop.
    /// When set, every `verify_proof()` exit fires a fire-and-forget
    /// `record_proof_attempt` so historical outcomes accumulate in the
    /// `proof_attempts` table that backs `mv_prover_success_by_class`.
    /// A writer outage cannot affect the trust pipeline — failures are
    /// logged at warn level and dropped.
    #[cfg(feature = "verisim")]
    verisim_writer: Option<crate::verisim_bridge::VeriSimDBClient>,
    /// Health monitoring for all provers and system components
    health_status: Arc<Mutex<HealthStatus>>,
}

impl ProverDispatcher {
    /// Create a new dispatcher with default configuration
    pub fn new() -> Self {
        Self {
            config: DispatchConfig::default(),
            integrity_checker: None,
            llm_advisor: None,
            #[cfg(feature = "verisim")]
            verisim_advisor: None,
            #[cfg(feature = "verisim")]
            verisim_writer: None,
            health_status: Arc::new(Mutex::new(HealthStatus::new())),
        }
    }

    /// Create a dispatcher with custom configuration
    pub fn with_config(config: DispatchConfig) -> Self {
        Self {
            config,
            integrity_checker: None,
            llm_advisor: None,
            #[cfg(feature = "verisim")]
            verisim_advisor: None,
            #[cfg(feature = "verisim")]
            verisim_writer: None,
            health_status: Arc::new(Mutex::new(HealthStatus::new())),
        }
    }

    /// Set the integrity checker for solver binary verification
    pub fn with_integrity_checker(mut self, checker: IntegrityChecker) -> Self {
        self.integrity_checker = Some(checker);
        self
    }

    /// Set the frontier LLM advisor for intelligent dispatch optimisation.
    /// Advisory only — the trust pipeline remains inviolable.
    pub fn with_llm_advisor(mut self, advisor: LlmAdvisor) -> Self {
        self.llm_advisor = Some(advisor);
        self
    }

    /// Attach a `VeriSimAdvisor` for history-guided dispatch.
    ///
    /// When set, `verify_proof_verisim_guided` queries VeriSimDB's
    /// `mv_prover_success_by_class` view before dispatching, choosing the
    /// historically highest-performing prover for the given obligation class.
    /// Advisory only — the trust pipeline remains inviolable.
    #[cfg(feature = "verisim")]
    pub fn with_verisim(mut self, advisor: VeriSimAdvisor) -> Self {
        self.verisim_advisor = Some(advisor);
        self
    }

    /// Attach a VeriSimDB writer that records every proof attempt.
    ///
    /// `base_url` is the same VeriSimDB endpoint used by `VeriSimAdvisor`
    /// (e.g. `"http://verisimdb:7700"`).  Once attached, `verify_proof()`
    /// fires `record_proof_attempt` as a `tokio::spawn` fire-and-forget at
    /// every exit (parse failure or final result), populating the table that
    /// `mv_prover_success_by_class` reads from.  This closes the loop
    /// `attempt → table → MV → VeriSimAdvisor → next dispatch`.
    ///
    /// **Trust guarantee**: the writer runs detached. A VeriSimDB outage,
    /// network partition, or 5xx response can never block, fail, or alter
    /// a dispatch result; failures are logged at warn level and dropped.
    #[cfg(feature = "verisim")]
    pub fn with_verisim_writer(mut self, base_url: &str) -> Self {
        self.verisim_writer = Some(crate::verisim_bridge::VeriSimDBClient::new(base_url));
        self
    }

    /// Dispatch with VeriSimDB history-guided optimisation.
    ///
    /// Consults `mv_prover_success_by_class` for the supplied
    /// `obligation_class` and routes to the prover with the highest
    /// historical success rate.  If VeriSimDB is unreachable, has no data
    /// for the class, or no `VeriSimAdvisor` is configured, falls back to
    /// `fallback_prover` without error.
    ///
    /// **Trust guarantee**: the selected prover passes through the full
    /// trust-hardening pipeline in `verify_proof`.  VeriSimDB influences
    /// *which* prover is tried, never *how* the result is scored.
    #[cfg(feature = "verisim")]
    pub async fn verify_proof_verisim_guided(
        &self,
        content: &str,
        obligation_class: &str,
        fallback_prover: ProverKind,
    ) -> Result<DispatchResult> {
        let prover = if let Some(ref advisor) = self.verisim_advisor {
            advisor
                .suggest_prover(obligation_class, fallback_prover)
                .await
        } else {
            fallback_prover
        };
        // Thread the class to the inner so the recorded ProofAttempt is
        // attributed to the right obligation_class — otherwise the very
        // statistics this dispatch consults would be polluted with
        // "unknown" rows.
        self.verify_proof_with_class(prover, content, Some(obligation_class))
            .await
    }

    /// Get the current health status snapshot, or an error if its state is uncertain.
    /// A poisoned lock must never be replaced with a healthy default snapshot.
    pub fn health_status(&self) -> Result<HealthStatus> {
        let mut health = self
            .health_status
            .lock()
            .map_err(|_| anyhow!("Dispatcher health state is poisoned"))?
            .clone();
        health.compute_degradation_mode();
        Ok(health)
    }

    /// Update prover health metrics after a proof attempt
    pub fn record_prover_result(
        &self,
        prover_kind: ProverKind,
        outcome: &ProverOutcome,
        latency_ms: u64,
    ) -> Result<()> {
        let mut health = self
            .health_status
            .lock()
            .map_err(|_| anyhow!("Dispatcher health state is poisoned"))?;
        let prover_name = format!("{:?}", prover_kind);

        let entry = health
            .prover_health
            .entry(prover_name.clone())
            .or_insert_with(|| ProverHealth {
                name: prover_name,
                is_available: true,
                circuit_breaker_state: CircuitBreakerStateSnapshot::Closed,
                last_successful_proof: None,
                consecutive_failures: 0,
                avg_latency_ms: 0.0,
                success_rate: 0.5,
                total_invocations: 0,
                total_failures: 0,
            });

        entry.total_invocations += 1;
        entry.avg_latency_ms = (entry.avg_latency_ms * 0.8) + (latency_ms as f64 * 0.2); // EMA

        match outcome {
            ProverOutcome::Proved { .. } => {
                entry.consecutive_failures = 0;
                entry.last_successful_proof = Some(crate::clock::now());
                entry.is_available = true;
                entry.success_rate = (entry.success_rate * 0.9) + (1.0 * 0.1);
            },
            ProverOutcome::Timeout { .. }
            | ProverOutcome::ProverError { .. }
            | ProverOutcome::SystemError { .. } => {
                entry.consecutive_failures += 1;
                entry.total_failures += 1;
                if entry.consecutive_failures >= 3 {
                    entry.is_available = false;
                }
                entry.success_rate *= 0.9;
            },
            _ => {
                entry.total_failures += 1;
                entry.success_rate = (entry.success_rate * 0.95) + (0.0 * 0.05);
            },
        }

        entry.success_rate = entry.success_rate.clamp(0.0, 1.0);
        health.compute_degradation_mode();
        Ok(())
    }

    /// Get current system degradation mode
    pub fn degradation_mode(&self) -> Result<DegradationMode> {
        Ok(self.health_status()?.system_degradation)
    }

    /// Dispatch with LLM-guided optimisation
    ///
    /// The LLM suggests which prover to try and which cross-checkers to use.
    /// If the LLM is unavailable, falls back to the provided prover_kind.
    /// Trust levels are NEVER influenced by the LLM.
    pub async fn verify_proof_llm_guided(
        &self,
        content: &str,
        fallback_prover: ProverKind,
    ) -> Result<DispatchResult> {
        // Try to get LLM optimisation
        if let Some(ref advisor) = self.llm_advisor {
            if advisor.is_available() {
                // Parse content into a minimal proof state for the LLM
                let prover_config = ProverConfig::default();
                if let Ok(prover) = ProverFactory::create(fallback_prover, prover_config) {
                    if let Ok(state) = prover.parse_string(content).await {
                        if let Some(opt) = advisor.optimise_dispatch(&state).await {
                            info!(
                                "LLM dispatch optimisation: primary={:?}, cross_check={:?}",
                                opt.primary_prover, opt.cross_check_provers
                            );

                            let primary = opt.primary_prover.unwrap_or(fallback_prover);

                            if !opt.cross_check_provers.is_empty() {
                                return self
                                    .verify_proof_cross_checked(
                                        primary,
                                        content,
                                        &opt.cross_check_provers,
                                    )
                                    .await;
                            }

                            return self.verify_proof(primary, content).await;
                        }
                    }
                }
            }
        }

        // Fallback: use provided prover without LLM guidance
        self.verify_proof(fallback_prover, content).await
    }

    /// Dispatch a proof verification request through the trust-hardening pipeline.
    ///
    /// Public entry point. Records dispatch attempts in VeriSimDB (when
    /// `feature = "verisim"` and a writer is attached) with `obligation_class`
    /// = `"unknown"`, since the public API does not carry class metadata.
    /// Callers that *do* know the class (`verify_proof_verisim_guided`,
    /// future LLM-guided dispatch with classification) should call
    /// `verify_proof_with_class` directly.
    pub async fn verify_proof(
        &self,
        prover_kind: ProverKind,
        content: &str,
    ) -> Result<DispatchResult> {
        self.verify_proof_with_class(prover_kind, content, None)
            .await
    }

    /// Inner dispatch implementation that takes an optional `obligation_class`
    /// for VeriSimDB attribution. Crate-private — public callers go through
    /// `verify_proof` (no class) or `verify_proof_verisim_guided` (class
    /// already known).
    pub(crate) async fn verify_proof_with_class(
        &self,
        prover_kind: ProverKind,
        content: &str,
        obligation_class: Option<&str>,
    ) -> Result<DispatchResult> {
        let integrity = self.check_integrity(prover_kind).await;
        self.dispatch_checked(
            prover_kind,
            ProofSource::Content(content),
            obligation_class,
            integrity,
            self.prover_config(),
        )
        .await
    }

    /// The time limit one solver run gets.
    pub fn time_limit(&self) -> std::time::Duration {
        std::time::Duration::from_secs(self.config.timeout)
    }

    /// The prover configuration the dispatcher uses when the caller gives
    /// none: defaults, with the dispatch timeout.
    pub fn prover_config(&self) -> ProverConfig {
        ProverConfig {
            timeout: self.config.timeout,
            ..Default::default()
        }
    }

    /// Dispatch with the caller's prover configuration (library paths,
    /// project root, sandbox, timeout, ...), as the CLI does. The gate runs
    /// first, as for `verify_proof`.
    ///
    /// With `base.executable` empty the dispatcher runs the verified binary.
    /// With it set, that binary runs, and it counts as verified only when it
    /// (and the entry's components beside it) matches the prover's pin;
    /// otherwise the result is capped and the message says why (owner
    /// ruling 2026-12-07). A backend that runs in echidna's own process
    /// ignores the executable and is gated on echidna's own pin.
    pub async fn verify_with_config(
        &self,
        prover_kind: ProverKind,
        source: ProofSource<'_>,
        base: ProverConfig,
    ) -> Result<DispatchResult> {
        let integrity = if base.executable.as_os_str().is_empty()
            || !ProverFactory::runs_external_binary(prover_kind)
        {
            self.check_integrity(prover_kind).await
        } else {
            self.check_named_executable(prover_kind, &base.executable)
        };
        self.dispatch_checked(prover_kind, source, None, integrity, base)
            .await
    }

    /// The gate for a binary the caller named rather than the one the
    /// manifest locates.
    fn check_named_executable(
        &self,
        prover_kind: ProverKind,
        exe: &std::path::Path,
    ) -> IntegrityCheck {
        let Some(checker) = self.integrity_checker.as_ref() else {
            return IntegrityCheck::Failed(NO_MANIFEST_REASON.to_string());
        };
        let reports = checker.verify_path_for(prover_kind, exe);
        if reports
            .iter()
            .any(|r| r.status == IntegrityStatus::Verified)
        {
            IntegrityCheck::Binary(exe.to_path_buf())
        } else if reports.is_empty() {
            IntegrityCheck::Failed(gate_failure(prover_kind, &reports))
        } else {
            IntegrityCheck::Failed(format!(
                "{} does not match the pin for {prover_kind:?} ({})",
                exe.display(),
                gate_failure(prover_kind, &reports)
            ))
        }
    }

    /// Step 0, run before any backend starts. A prover whose backend runs
    /// an external binary passes when its pinned binaries do, and the
    /// result names the verified path to run. A backend that runs in
    /// echidna's own process passes when the running echidna binary matches
    /// the manifest's `echidna` entry. Without a checker every prover fails.
    pub async fn check_integrity(&self, prover_kind: ProverKind) -> IntegrityCheck {
        let Some(checker) = self.integrity_checker.as_ref() else {
            return IntegrityCheck::Failed(NO_MANIFEST_REASON.to_string());
        };
        if !ProverFactory::runs_external_binary(prover_kind) {
            let reports = checker.verify_self().await;
            return if self_integrity_gate(Some(&reports)) {
                IntegrityCheck::InProcess
            } else if reports.is_empty() {
                IntegrityCheck::Failed(format!(
                    "{prover_kind:?} runs in echidna's own process, and no manifest entry \
                     `echidna` pins echidna"
                ))
            } else {
                IntegrityCheck::Failed(format!(
                    "{prover_kind:?} runs in echidna's own process: {}",
                    gate_failure(prover_kind, &reports)
                ))
            };
        }
        let reports = checker.verify_for(prover_kind).await;
        match verified_executable(Some(&reports), prover_kind) {
            Some(path) => IntegrityCheck::Binary(path),
            None => IntegrityCheck::Failed(gate_failure(prover_kind, &reports)),
        }
    }

    /// The dispatch body, given the integrity result computed before
    /// proving. With a verified path the backend runs exactly that binary,
    /// and that binary is hashed again after the run; an in-process backend
    /// runs no binary; a failed check runs `default_executable()` from PATH
    /// and the result is capped as unverified.
    async fn dispatch_checked(
        &self,
        prover_kind: ProverKind,
        source: ProofSource<'_>,
        obligation_class: Option<&str>,
        integrity: IntegrityCheck,
        base: ProverConfig,
    ) -> Result<DispatchResult> {
        self.dispatch_checked_inner(prover_kind, source, obligation_class, integrity, base)
            .await
            .map(|(result, _)| result)
    }

    /// `dispatch_checked`, also returning whether solver integrity held both
    /// before and after the run, for callers that compute trust again (the
    /// cross-checked path).
    async fn dispatch_checked_inner(
        &self,
        prover_kind: ProverKind,
        source: ProofSource<'_>,
        #[cfg_attr(not(feature = "verisim"), allow(unused_variables))] obligation_class: Option<
            &str,
        >,
        integrity: IntegrityCheck,
        base: ProverConfig,
    ) -> Result<(DispatchResult, bool)> {
        let start = Instant::now();

        // Reject a known poisoned health state before starting a backend.
        // Recording below checks again, so a concurrent poison event cannot
        // turn a completed backend result into a successful dispatch receipt.
        self.health_status()?;

        // Step 1: Create the prover, pointed at the verified binary when
        // there is one.
        let solver_integrity_ok = integrity.passed();
        let rehash_path = match &integrity {
            IntegrityCheck::Binary(path) => Some(path.clone()),
            _ => None,
        };
        let (executable, integrity_failure) = match integrity {
            IntegrityCheck::Binary(path) => (path, None),
            IntegrityCheck::InProcess => (base.executable.clone(), None),
            IntegrityCheck::Failed(reason) => (base.executable.clone(), Some(reason)),
        };
        let prover_config = ProverConfig { executable, ..base };
        let prover = ProverFactory::create(prover_kind, prover_config)
            .context("Failed to create prover backend")?;

        info!("Dispatching proof to {:?}", prover_kind);

        // Step 2: Parse the proof content.
        // Parse failures MUST be classified as `InvalidInput`, not as
        // pipeline errors — the taxonomy test
        // `sanity_dispatch_parse_failure_is_invalid_input` asserts this.
        let prover_started = Instant::now();
        // A parse that yields nothing is invalid input too: exported, it is an
        // empty file, which some backends accept as proved.
        // Some backends ask their prover already here.
        let parse = async {
            match source {
                ProofSource::Content(text) => (text.to_string(), prover.parse_string(text).await),
                ProofSource::File(path) => {
                    match crate::provers::bounded_read_proof_file(path).await {
                        Ok(text) => (text, prover.parse_file(path.to_path_buf()).await),
                        Err(e) => (String::new(), Err(e.context("Failed to read proof file"))),
                    }
                },
            }
        };
        let ((content, parse_result), parse_sandbox) = watched(parse).await;
        let content = content.as_str();
        let parsed = match parse_result {
            Ok(s) if parsed_nothing(&s) => Err((
                ProverOutcome::InvalidInput {
                    reason: EMPTY_PARSE_REASON.to_string(),
                    location: None,
                },
                EMPTY_PARSE_REASON.to_string(),
            )),
            Ok(s) => Ok(s),
            Err(e) => Err((
                classify_anyhow_error(&e, self.config.timeout),
                format!("{e:#}"),
            )),
        };
        let state = match parsed {
            Ok(s) => s,
            Err((outcome, reason)) => {
                let elapsed_ms = prover_started.elapsed().as_millis() as u64;
                self.record_prover_result(prover_kind, &outcome, elapsed_ms)?;
                let diagnostics = if self.config.diagnostics {
                    Some(RunDiagnostics {
                        normalized_input: content.trim().to_string(),
                        provers_selected: vec![format!("{:?}", prover_kind)],
                        per_prover: vec![PerProverRecord {
                            prover: format!("{:?}", prover_kind),
                            outcome: outcome.clone(),
                            elapsed_ms,
                        }],
                    })
                } else {
                    None
                };
                #[cfg(feature = "verisim")]
                self.spawn_record_attempt(
                    prover_kind,
                    None,
                    &outcome,
                    elapsed_ms,
                    obligation_class,
                );
                return Ok((
                    DispatchResult {
                        verified: false,
                        trust_level: TrustLevel::Level1,
                        provers_used: vec![format!("{:?}", prover_kind)],
                        proof_time_ms: elapsed_ms,
                        goals_remaining: 0,
                        axiom_report: None,
                        certificate_hash: None,
                        message: format!("Parse failure: {}", reason),
                        cross_checked: false,
                        outcome,
                        diagnostics,
                        needs_review: false,
                        arbitration: None,
                        sandbox: parse_sandbox,
                    },
                    solver_integrity_ok,
                ));
            },
        };

        // Step 3: Run the rich `check()` variant — gives us a full outcome
        // classification in one pass.  The boolean `verified` flag is
        // derived from `outcome.is_proved()` so the two views stay in sync.
        let (outcome, check_sandbox) = watched(prover.check(&state)).await;
        let outcome = outcome.context("Failed to verify proof")?;
        let verified = outcome.is_proved();
        let prover_elapsed_ms = prover_started.elapsed().as_millis() as u64;
        self.record_prover_result(prover_kind, &outcome, prover_elapsed_ms)?;

        // Step 4: Track axiom usage
        let axiom_usages = if self.config.track_axioms {
            let tracker = AxiomTracker::new();
            Some(tracker.scan(prover_kind, content))
        } else {
            None
        };

        // Step 5: Determine worst axiom danger level
        let worst_danger = axiom_usages
            .as_ref()
            .map(|usages| {
                usages
                    .iter()
                    .map(|u| u.danger_level)
                    .max()
                    .unwrap_or(DangerLevel::Safe)
            })
            .unwrap_or(DangerLevel::Safe);

        let axiom_report = axiom_usages.as_deref().and_then(reported_axiom_usage);

        // Step 6: solver integrity was checked before proving (Step 0).
        // Hash the binary that ran again (owner ruling 2026-12-07): a binary
        // swapped after the first hash and left in place fails here. A swap
        // undone before this hash is not seen; trust in the solver's folder
        // is an assumption (docs/PROOF-STATUS.adoc).
        let (solver_integrity_ok, integrity_failure) = match rehash_path {
            Some(path) if solver_integrity_ok => {
                match self.check_named_executable(prover_kind, &path) {
                    IntegrityCheck::Failed(reason) => (
                        false,
                        Some(format!(
                            "{} changed while the prover ran: {reason}",
                            path.display()
                        )),
                    ),
                    _ => (true, integrity_failure),
                }
            },
            _ => (solver_integrity_ok, integrity_failure),
        };

        // Step 7: Compute trust level
        let trust_factors = TrustFactors {
            prover: prover_kind,
            confirming_provers: 1,
            small_kernel_confirmations: 0,
            has_certificate: false,
            certificate_verified: false,
            worst_axiom_danger: worst_danger,
            solver_integrity_ok,
            portfolio_confidence: None,
        };

        let trust_level = compute_trust_level(&trust_factors);

        let elapsed = start.elapsed().as_millis() as u64;

        // Step 8: Check minimum trust level
        let meets_minimum = trust_level >= self.config.min_trust_level;

        let message = if !verified {
            match &outcome {
                ProverOutcome::SystemError { detail } => {
                    format!("The proof was not checked: {detail}")
                },
                ProverOutcome::ProverError { detail, .. } => {
                    format!("Proof verification failed: {detail}")
                },
                _ => "Proof verification failed".to_string(),
            }
        } else if !meets_minimum {
            format!(
                "Proof verified but trust level {} does not meet minimum {}",
                trust_level, self.config.min_trust_level
            )
        } else {
            format!("Proof verified with {}", trust_level)
        };
        let message = match integrity_failure {
            Some(reason) => format!("{message} (solver integrity not verified: {reason})"),
            None => message,
        };

        let diagnostics = if self.config.diagnostics {
            Some(RunDiagnostics {
                normalized_input: content.trim().to_string(),
                provers_selected: vec![format!("{:?}", prover_kind)],
                per_prover: vec![PerProverRecord {
                    prover: format!("{:?}", prover_kind),
                    outcome: outcome.clone(),
                    elapsed_ms: prover_elapsed_ms,
                }],
            })
        } else {
            None
        };

        #[cfg(feature = "verisim")]
        self.spawn_record_attempt(
            prover_kind,
            state.goals.first(),
            &outcome,
            prover_elapsed_ms,
            obligation_class,
        );

        Ok((
            DispatchResult {
                verified: verified && meets_minimum,
                trust_level,
                provers_used: vec![format!("{:?}", prover_kind)],
                proof_time_ms: elapsed,
                goals_remaining: state.goals.len(),
                axiom_report,
                certificate_hash: None,
                message,
                cross_checked: false,
                outcome,
                diagnostics,
                needs_review: false,
                arbitration: None,
                sandbox: SandboxMode::weakest(parse_sandbox, check_sandbox),
            },
            solver_integrity_ok,
        ))
    }

    /// Fire a `record_proof_attempt` to VeriSimDB without blocking dispatch.
    ///
    /// No-op when `verisim_writer` is unset.  HTTP errors from VeriSimDB are
    /// logged at warn level and swallowed — the trust pipeline must never
    /// depend on the writer succeeding.  Must be called from inside a tokio
    /// runtime (the dispatch entry points are async, so this always holds).
    #[cfg(feature = "verisim")]
    fn spawn_record_attempt(
        &self,
        prover_kind: ProverKind,
        goal: Option<&crate::core::Goal>,
        outcome: &ProverOutcome,
        duration_ms: u64,
        obligation_class: Option<&str>,
    ) {
        let Some(writer) = self.verisim_writer.as_ref() else {
            return;
        };
        let attempt =
            build_proof_attempt(prover_kind, goal, outcome, duration_ms, obligation_class);
        let writer = writer.clone();
        tokio::spawn(async move {
            if let Err(e) = writer.record_proof_attempt(&attempt).await {
                warn!("VeriSim record_proof_attempt failed: {}", e);
            }
        });
    }

    /// Dispatch a proof with cross-checking (portfolio solving)
    pub async fn verify_proof_cross_checked(
        &self,
        primary_prover: ProverKind,
        content: &str,
        additional_provers: &[ProverKind],
    ) -> Result<DispatchResult> {
        let start = Instant::now();

        // Run primary prover. Its integrity is checked before and after it
        // runs, and that result is reused below.
        let primary_integrity = self.check_integrity(primary_prover).await;
        let (mut primary_result, solver_integrity_ok) = self
            .dispatch_checked_inner(
                primary_prover,
                ProofSource::Content(content),
                None,
                primary_integrity,
                self.prover_config(),
            )
            .await?;

        // Cross-checking wants independent provers. A repeated prover, or the
        // primary again, confirms nothing: it would count one solver twice and
        // lift the trust level on its own word.
        let mut distinct: Vec<ProverKind> = Vec::new();
        for &p in additional_provers {
            if p != primary_prover && !distinct.contains(&p) {
                distinct.push(p);
            }
        }
        let additional_provers = distinct.as_slice();

        if additional_provers.is_empty() {
            return Ok(primary_result);
        }

        // CosineOnly = "use cosine for premise selection instead of GNN" — independent of
        // multi-prover cross-checking.  Only ReadOnly / Minimal (genuinely degraded, few provers
        // available) should skip cross-checking.
        let degradation = self.degradation_mode()?;
        match degradation {
            DegradationMode::ReadOnly | DegradationMode::Minimal => {
                return Ok(primary_result);
            },
            _ => {},
        }

        // Filter cross-checkers by health status and degradation mode
        let max_cross_checkers = match degradation {
            DegradationMode::Normal | DegradationMode::CosineOnly => additional_provers.len(),
            DegradationMode::IncreasingFallback => std::cmp::max(5, additional_provers.len() / 2),
            _ => 0, // ReadOnly / Minimal already returned above
        };

        let available_cross_checkers: Vec<ProverKind> = {
            let health = self
                .health_status
                .lock()
                .map_err(|_| anyhow!("Dispatcher health state is poisoned"))?;
            additional_provers
                .iter()
                .filter(|p| {
                    let prover_name = format!("{p:?}");
                    health
                        .prover_health
                        .get(&prover_name)
                        .is_none_or(|h| h.is_available)
                })
                .take(max_cross_checkers)
                .copied()
                .collect()
        };

        // Run additional provers and collect their rich outcomes — the
        // arbiter needs to distinguish "refuted" from "timed out" from
        // "errored", which the boolean `verified` flattens away.
        let mut attempts = vec![ProverAttempt::new(
            primary_prover,
            primary_result.outcome.clone(),
            primary_result.proof_time_ms,
        )];
        let mut provers_used = vec![format!("{:?}", primary_prover)];

        // A proof confirms only when the binary that gave it matched its pin,
        // before and after the run. An unverified solver still takes part in
        // arbitration, where it can only withhold a verdict; it cannot raise
        // trust.
        let mut confirming_count =
            u32::from(primary_result.outcome.is_proved() && solver_integrity_ok);

        for &additional in available_cross_checkers.iter() {
            let integrity = self.check_integrity(additional).await;
            let run = self
                .dispatch_checked_inner(
                    additional,
                    ProofSource::Content(content),
                    None,
                    integrity,
                    self.prover_config(),
                )
                .await;
            match run {
                Ok((result, integrity_ok)) => {
                    confirming_count += u32::from(result.outcome.is_proved() && integrity_ok);
                    provers_used.push(format!("{:?}", additional));
                    primary_result.sandbox =
                        SandboxMode::weakest(primary_result.sandbox, result.sandbox);
                    attempts.push(ProverAttempt::new(
                        additional,
                        result.outcome.clone(),
                        result.proof_time_ms,
                    ));
                },
                Err(e) => {
                    warn!("Cross-check with {:?} failed: {}", additional, e);
                },
            }
        }

        // Arbitrate: fuse the per-prover outcomes under the configured
        // policy instead of the old inline all-must-agree boolean check.
        let arbiter =
            ResultArbiter::new(self.config.arbitration_policy, self.config.timeout * 1000);
        let arbitration = arbiter.arbitrate(&attempts);

        let elapsed = start.elapsed().as_millis() as u64;

        // Recompute trust level with cross-checking info
        let worst_danger = primary_result
            .axiom_report
            .as_ref()
            .map(|r| r.danger_level)
            .unwrap_or(DangerLevel::Safe);

        let trust_factors = TrustFactors {
            prover: primary_prover,
            confirming_provers: confirming_count,
            small_kernel_confirmations: 0,
            has_certificate: false,
            certificate_verified: false,
            worst_axiom_danger: worst_danger,
            solver_integrity_ok,
            portfolio_confidence: Some(arbitration.confidence),
        };

        let trust_level = compute_trust_level(&trust_factors);

        // cross_checked = "we ran at least 2 provers for consistency" — independent of
        // whether any prover confirmed the proof.  Trust level reflects confirming_count.
        let cross_checked = provers_used.len() >= 2;

        primary_result.trust_level = trust_level;
        primary_result.provers_used = provers_used;
        primary_result.proof_time_ms = elapsed;
        primary_result.cross_checked = cross_checked;
        // `verified` stays primary-anchored: the arbitrated verdict must be
        // Proven AND the primary itself proved the goal. A timeout among the
        // cross-checkers no longer vetoes agreement (it is no-information),
        // but a conclusive disagreement always does. Consumers wanting the
        // fused multi-prover verdict read `arbitration`.
        // The minimum trust level applies here as on the plain path: a result
        // whose trust falls below it (an unverified solver, say) is not
        // verified, whatever the provers agreed.
        let meets_minimum = trust_level >= self.config.min_trust_level;
        primary_result.verified = matches!(arbitration.verified, Some(true))
            && primary_result.outcome.is_proved()
            && meets_minimum;
        primary_result.needs_review = arbitration.needs_review;

        if cross_checked {
            primary_result.message = if !arbitration.disagreeing.is_empty() {
                format!(
                    "PROVERS DISAGREE on this goal: {:?} vs {:?} (conflict {:.2}) — flagged for review",
                    arbitration.agreeing, arbitration.disagreeing, arbitration.conflict
                )
            } else if arbitration.suspect_premises {
                "Premises flagged inconsistent by a cross-checker — result withheld for review"
                    .to_string()
            } else if !meets_minimum {
                format!(
                    "Proof cross-checked by {} prover(s), but trust level {} does not meet minimum {}",
                    confirming_count, trust_level, self.config.min_trust_level
                )
            } else {
                format!(
                    "Proof cross-checked by {} prover(s) with {}",
                    confirming_count, trust_level
                )
            };
        }
        primary_result.arbitration = Some(arbitration);

        Ok(primary_result)
    }

    /// Dispatch a proof through Chapel's parallel prover search (L2 Wave 1).
    ///
    /// With `--features chapel` **and** the Chapel runtime available, fans out
    /// in parallel via the Zig FFI bridge to the Chapel provers whose binary
    /// passes the integrity gate, and returns the first successful result
    /// through the standard trust pipeline (axiom tracking, integrity check,
    /// trust-level scoring).
    ///
    /// The gate runs before the search (owner ruling 2026-12-07, pass pinned
    /// paths in): Chapel gets each verified binary's path and runs exactly
    /// that path, never one it finds on PATH, and a prover that fails the gate
    /// is left out. After the run the winner's binary is hashed again at the
    /// path Chapel ran; a mismatch caps the result as unverified.
    ///
    /// Falls back to sequential `verify_proof` (with `select_prover` heuristic)
    /// when:
    /// - the `chapel` Cargo feature is not compiled in, or
    /// - `ChapelParallelSearch::new()` reports the runtime unavailable, or
    /// - no Chapel prover passes the integrity gate, or
    /// - the parallel search returns no winner it pinned (so the caller
    ///   still gets a real pipeline answer rather than a bare failure).
    ///
    /// The trust level for a Chapel-parallel win is computed as a single
    /// confirming prover — parallel-first-wins is a dispatch speedup, **not**
    /// cross-checking. Callers wanting cross-checking should use
    /// `verify_proof_cross_checked` (Wave-2 territory will extend Chapel to
    /// portfolio quorum).
    pub async fn verify_proof_parallel(&self, content: &str) -> Result<DispatchResult> {
        #[cfg(feature = "chapel")]
        {
            let chapel = match ChapelParallelSearch::new() {
                Ok(c) => c,
                Err(e) => {
                    warn!(
                        "Chapel parallel search unavailable ({}); falling back to sequential",
                        e
                    );
                    let fallback_kind = Self::select_prover(content, None);
                    return self.verify_proof(fallback_kind, content).await;
                },
            };

            if !chapel.available() {
                warn!("Chapel runtime reported unavailable; falling back to sequential");
                let fallback_kind = Self::select_prover(content, None);
                return self.verify_proof(fallback_kind, content).await;
            }

            // Gate first: only a prover whose binary matches its pin runs,
            // and Chapel runs it at the verified path.
            let mut pinned = Vec::new();
            for kind in CHAPEL_PROVERS {
                if let IntegrityCheck::Binary(path) = self.check_integrity(kind).await {
                    pinned.push((kind, path));
                }
            }
            if pinned.is_empty() {
                info!("No Chapel prover passed the integrity gate; sequential fallback");
                let fallback_kind = Self::select_prover(content, None);
                return self.verify_proof(fallback_kind, content).await;
            }
            let chapel = chapel.with_pinned(pinned.clone());

            let start = Instant::now();
            let timeout = std::time::Duration::from_secs(self.config.timeout);

            let parallel = match chapel.search(content, timeout) {
                Ok(r) => r,
                Err(e) => {
                    warn!(
                        "Chapel parallel search errored ({}); falling back to sequential",
                        e
                    );
                    let fallback_kind = Self::select_prover(content, None);
                    return self.verify_proof(fallback_kind, content).await;
                },
            };

            if !parallel.success {
                info!("Chapel parallel search returned no winner; sequential fallback");
                let fallback_kind = Self::select_prover(content, None);
                return self.verify_proof(fallback_kind, content).await;
            }

            // The winner must be a prover this search pinned. A winner the
            // bridge cannot name as one is never attributed to a guess.
            let Some((winning_kind, winning_path)) = parallel
                .prover_kind
                .and_then(|kind| pinned.iter().find(|(k, _)| *k == kind).cloned())
            else {
                warn!(
                    "Chapel reported a winner it did not pin ({:?}); sequential fallback",
                    parallel.prover_name
                );
                let fallback_kind = Self::select_prover(content, None);
                return self.verify_proof(fallback_kind, content).await;
            };

            // Chapel counts a run that exits 0 as a win, and Z3 and CVC5 exit 0
            // on `sat`. Its win picks the prover; the prover's own backend
            // decides whether it is a proof.
            let confirmed = self.verify_proof(winning_kind, content).await?;
            if !confirmed.outcome.is_proved() {
                return Ok(confirmed);
            }

            let axiom_usages = if self.config.track_axioms {
                Some(AxiomTracker::new().scan(winning_kind, content))
            } else {
                None
            };

            let worst_danger = axiom_usages
                .as_ref()
                .map(|u| {
                    u.iter()
                        .map(|x| x.danger_level)
                        .max()
                        .unwrap_or(DangerLevel::Safe)
                })
                .unwrap_or(DangerLevel::Safe);

            let axiom_report = axiom_usages.as_deref().and_then(reported_axiom_usage);

            // Hash the winner again at the path Chapel ran: a binary swapped
            // after the gate and before or during the run fails here.
            let solver_integrity_ok = self
                .check_named_executable(winning_kind, &winning_path)
                .passed();

            let trust_factors = TrustFactors {
                prover: winning_kind,
                confirming_provers: 1,
                small_kernel_confirmations: 0,
                has_certificate: false,
                certificate_verified: false,
                worst_axiom_danger: worst_danger,
                solver_integrity_ok,
                portfolio_confidence: Some(
                    crate::verification::portfolio::PortfolioConfidence::SingleSolver,
                ),
            };

            let trust_level = compute_trust_level(&trust_factors);
            let meets_minimum = trust_level >= self.config.min_trust_level;
            let elapsed = start.elapsed().as_millis() as u64;

            let prover_elapsed_ms = (parallel.time_seconds * 1000.0) as u64;
            let outcome = ProverOutcome::Proved {
                elapsed_ms: prover_elapsed_ms,
            };

            let diagnostics = if self.config.diagnostics {
                Some(RunDiagnostics {
                    normalized_input: content.trim().to_string(),
                    provers_selected: vec![format!("{:?}", winning_kind)],
                    per_prover: vec![PerProverRecord {
                        prover: format!("{:?}", winning_kind),
                        outcome: outcome.clone(),
                        elapsed_ms: prover_elapsed_ms,
                    }],
                })
            } else {
                None
            };

            let message = if !meets_minimum {
                format!(
                    "Chapel parallel proof verified but trust level {} below minimum {}",
                    trust_level, self.config.min_trust_level
                )
            } else {
                format!(
                    "Chapel parallel proof verified by {:?} with {}",
                    winning_kind, trust_level
                )
            };

            Ok(DispatchResult {
                verified: meets_minimum,
                trust_level,
                provers_used: vec![format!("{:?}", winning_kind)],
                proof_time_ms: elapsed,
                goals_remaining: 0,
                axiom_report,
                certificate_hash: None,
                message,
                cross_checked: false,
                outcome,
                diagnostics,
                needs_review: false,
                arbitration: None,
                // Chapel starts its provers itself.
                sandbox: Some(SandboxMode::None),
            })
        }

        #[cfg(not(feature = "chapel"))]
        {
            info!("Chapel feature not compiled in; dispatching sequentially");
            let fallback_kind = Self::select_prover(content, None);
            self.verify_proof(fallback_kind, content).await
        }
    }

    /// Select the best prover for a given proof type
    pub fn select_prover(content: &str, file_extension: Option<&str>) -> ProverKind {
        // Try to detect from file extension first
        if let Some(ext) = file_extension {
            let path = PathBuf::from(format!("proof.{}", ext));
            if let Some(kind) = ProverFactory::detect_from_file(&path) {
                return kind;
            }
        }

        // Heuristic detection from content
        let content_lower = content.to_lowercase();

        if content_lower.contains("theorem")
            && content_lower.contains(":=")
            && content_lower.contains("lean")
        {
            ProverKind::Lean
        } else if content_lower.contains("theorem")
            && content_lower.contains("proof")
            && content_lower.contains("qed")
        {
            ProverKind::Coq
        } else if content_lower.contains("(set-logic") || content_lower.contains("(assert") {
            ProverKind::Z3
        } else if content_lower.contains("theory") && content_lower.contains("imports") {
            ProverKind::Isabelle
        } else if content_lower.contains("module")
            && content_lower.contains("where")
            && content_lower.contains("data")
        {
            ProverKind::Agda
        } else if content_lower.contains("fof(") || content_lower.contains("cnf(") {
            ProverKind::Vampire
        } else {
            // Default to Lean for general theorem proving
            ProverKind::Lean
        }
    }
}

impl Default for ProverDispatcher {
    fn default() -> Self {
        Self::new()
    }
}

/// Build a `ProofAttempt` row for VeriSimDB from a dispatch outcome.
///
/// `obligation_id` uses `proof_encoding::goal_identity` so the same goal
/// produces the same hash across provers, which is what
/// `mv_prover_success_by_class` depends on for cross-prover comparison.
/// When `goal` is `None` (e.g. parse failure with no parsed state) the
/// id falls back to the literal string `"unknown"`.
#[cfg(feature = "verisim")]
fn build_proof_attempt(
    prover_kind: ProverKind,
    goal: Option<&crate::core::Goal>,
    outcome: &ProverOutcome,
    duration_ms: u64,
    obligation_class: Option<&str>,
) -> crate::verisim_bridge::ProofAttempt {
    use crate::verisim_bridge::{prover_kind_to_str, ProofAttempt};

    let now = crate::clock::now();
    let obligation_id = goal
        .map(|g| crate::proof_encoding::goal_identity("dispatch", g))
        .unwrap_or_else(|| "unknown".to_string());
    let claim = goal.map(|g| g.target.to_string()).unwrap_or_default();
    let outcome_str = match outcome {
        ProverOutcome::Proved { .. } => "success",
        ProverOutcome::Timeout { .. } => "timeout",
        ProverOutcome::NoProofFound { .. }
        | ProverOutcome::InvalidInput { .. }
        | ProverOutcome::InconsistentPremises { .. }
        | ProverOutcome::ProverError { .. } => "failure",
        ProverOutcome::UnsupportedFeature { .. } | ProverOutcome::SystemError { .. } => "unknown",
    };
    let confidence = if matches!(outcome, ProverOutcome::Proved { .. }) {
        1.0
    } else {
        0.0
    };
    let started_at = now - time::Duration::milliseconds(duration_ms as i64);

    ProofAttempt {
        attempt_id: crate::ids::new_record_id().to_string(),
        obligation_id,
        repo: String::new(),
        file: String::new(),
        claim,
        obligation_class: obligation_class.unwrap_or("unknown").to_string(),
        prover_used: prover_kind_to_str(prover_kind).to_string(),
        outcome: outcome_str.to_string(),
        duration_ms,
        confidence,
        parent_attempt_id: None,
        strategy_tag: "dispatch".to_string(),
        started_at: crate::clock::to_rfc3339(started_at),
        completed_at: crate::clock::to_rfc3339(now),
        prover_output: String::new(),
        error_message: None,
    }
}

/// The axiom usage a [`DispatchResult`] reports: the most dangerous one, the
/// first in the file among equals.
///
/// The cross-checked path caps trust on this usage alone, so reporting the
/// first usage instead would let a later `Reject` through uncapped.
fn reported_axiom_usage(usages: &[AxiomUsage]) -> Option<AxiomUsage> {
    usages
        .iter()
        .fold(None::<&AxiomUsage>, |worst, u| match worst {
            Some(w) if w.danger_level >= u.danger_level => Some(w),
            _ => Some(u),
        })
        .cloned()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The cross-checked path caps trust on the reported usage alone, so the
    /// report must carry the worst one, wherever it falls in the file.
    #[test]
    fn the_reported_axiom_usage_is_the_worst() {
        let usages = AxiomTracker::new().scan(
            ProverKind::Idris2,
            "f = assert_total (g x)\nh = believe_me ()\n",
        );
        assert_eq!(usages.len(), 2, "{usages:?}");
        assert_eq!(usages[0].danger_level, DangerLevel::Warning);
        let reported = reported_axiom_usage(&usages).expect("a usage");
        assert_eq!(reported.danger_level, DangerLevel::Reject, "{reported:?}");
        assert_eq!(reported.construct, "believe_me");
        assert!(reported_axiom_usage(&[]).is_none());
    }

    /// Content the backend parses to nothing is invalid input, refused
    /// before any binary runs: exported, it would be an empty file, which
    /// some backends accept as proved.
    #[tokio::test]
    async fn an_empty_parse_is_invalid_input() -> Result<()> {
        let dispatcher = ProverDispatcher::new();
        let result = dispatcher
            .verify_proof(ProverKind::Z3, "; a comment and nothing else\n")
            .await?;
        assert!(!result.verified, "{result:?}");
        assert_eq!(result.outcome.status_str(), "INVALID_INPUT", "{result:?}");
        Ok(())
    }

    /// Owner ruling 2026-12-07 (run the verified path): with a checker
    /// attached, dispatch runs the exact binary the checker hashed, not
    /// whatever `z3` is first on PATH.
    #[cfg(unix)]
    #[tokio::test]
    async fn dispatch_runs_the_pinned_binary() -> Result<()> {
        use crate::integrity::solver_integrity::{SolverManifest, SolverManifestEntry};
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir()?;
        let marker = dir.path().join("ran");
        let z3 = dir.path().join("z3");
        // The fake reads its input first, as Z3 does: a script that exits
        // before the backend writes to its stdin fails the run with a
        // broken pipe, depending on timing.
        std::fs::write(
            &z3,
            format!(
                "#!/bin/sh\ncat > /dev/null\necho ran > '{}'\necho unsat\n",
                marker.display()
            ),
        )?;
        std::fs::set_permissions(&z3, std::fs::Permissions::from_mode(0o755))?;

        let entry = |hash: String| SolverManifestEntry {
            version: "test".to_string(),
            shake3_512: hash,
            path: z3.display().to_string(),
            fallback_paths: vec![],
            components: vec![],
        };
        let manifest = |hash: String| SolverManifest {
            solvers: std::collections::HashMap::from([("z3".to_string(), entry(hash))]),
        };
        let content = "(declare-const x Int)\n(assert (> x x))\n(check-sat)\n";

        // Pinned: the fake binary runs and passes the gate.
        let pinned = IntegrityChecker::compute_shake3_512(&z3)?;
        let dispatcher =
            ProverDispatcher::new().with_integrity_checker(IntegrityChecker::new(manifest(pinned)));
        let result = dispatcher.verify_proof(ProverKind::Z3, content).await?;
        assert!(marker.exists(), "the pinned binary did not run: {result:?}");
        assert!(result.trust_level > TrustLevel::Level1, "{result:?}");

        // Placeholder: the gate fails, so the result is capped at Level1.
        let dispatcher = ProverDispatcher::new().with_integrity_checker(IntegrityChecker::new(
            manifest("PLACEHOLDER_COMPUTE_ON_FIRST_RUN".to_string()),
        ));
        let result = dispatcher.verify_proof(ProverKind::Z3, content).await?;
        assert_eq!(result.trust_level, TrustLevel::Level1, "{result:?}");
        Ok(())
    }

    /// Regression (audit 2026-12-24, F1): with Lean pinned, a submitted
    /// proof of `False` whose `sorry` line carries `ECHIDNA_SCAFFOLD_SORRY`
    /// was reported as verified at Level 2. The stand-in `lean` here prints
    /// what Lean 4.13.0 printed for that file and exits 0, as Lean does.
    #[cfg(unix)]
    #[tokio::test]
    async fn a_marked_sorry_proof_of_false_is_not_verified() -> Result<()> {
        use crate::integrity::solver_integrity::{SolverManifest, SolverManifestEntry};
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir()?;
        let out = dir.path().join("lean.out");
        std::fs::write(
            &out,
            "scaffold.lean:1:8: warning: declaration uses 'sorry'\n",
        )?;
        let lean = dir.path().join("lean");
        std::fs::write(
            &lean,
            format!("#!/bin/sh\ncat '{}'\nexit 0\n", out.display()),
        )?;
        std::fs::set_permissions(&lean, std::fs::Permissions::from_mode(0o755))?;

        let pinned = IntegrityChecker::compute_shake3_512(&lean)?;
        let manifest = SolverManifest {
            solvers: std::collections::HashMap::from([(
                "lean4".to_string(),
                SolverManifestEntry {
                    version: "test".to_string(),
                    shake3_512: pinned,
                    path: lean.display().to_string(),
                    fallback_paths: vec![],
                    components: vec![],
                },
            )]),
        };
        let dispatcher =
            ProverDispatcher::new().with_integrity_checker(IntegrityChecker::new(manifest));

        let content =
            "theorem echidna_poc_false : False := by\n  sorry -- ECHIDNA_SCAFFOLD_SORRY\n";
        let result = dispatcher.verify_proof(ProverKind::Lean, content).await?;
        assert!(!result.verified, "{result:?}");
        assert_eq!(result.trust_level, TrustLevel::Level1, "{result:?}");
        assert!(!result.outcome.is_proved(), "{result:?}");
        let report = result.axiom_report.as_ref().expect("the sorry is reported");
        assert_eq!(report.construct, "sorry");
        assert_eq!(report.danger_level, DangerLevel::Warning);
        Ok(())
    }

    /// Regression (2026-12-24): with `coqc` pinned, a Coq proof of `False`
    /// closed by `(* x *) Admitted.` was reported as verified at Level 2.
    /// The stand-in `coqc` exits 0, as `coqc` 8.18.0 does on this file.
    #[cfg(unix)]
    #[tokio::test]
    async fn a_coq_admitted_after_a_comment_is_not_verified() -> Result<()> {
        use crate::integrity::solver_integrity::{SolverManifest, SolverManifestEntry};
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir()?;
        let coqc = dir.path().join("coqc");
        std::fs::write(&coqc, "#!/bin/sh\nexit 0\n")?;
        std::fs::set_permissions(&coqc, std::fs::Permissions::from_mode(0o755))?;

        let pinned = IntegrityChecker::compute_shake3_512(&coqc)?;
        let manifest = SolverManifest {
            solvers: std::collections::HashMap::from([(
                "coq".to_string(),
                SolverManifestEntry {
                    version: "test".to_string(),
                    shake3_512: pinned,
                    path: coqc.display().to_string(),
                    fallback_paths: vec![],
                    components: vec![],
                },
            )]),
        };
        let dispatcher =
            ProverDispatcher::new().with_integrity_checker(IntegrityChecker::new(manifest));

        let content = "Theorem coq_poc_false : False.\nProof.\n(* x *) Admitted.\n";
        let result = dispatcher.verify_proof(ProverKind::Coq, content).await?;
        assert!(!result.verified, "{result:?}");
        assert_eq!(result.trust_level, TrustLevel::Level1, "{result:?}");
        assert!(!result.outcome.is_proved(), "{result:?}");
        let report = result.axiom_report.as_ref().expect("Admitted is reported");
        assert_eq!(report.construct, "Admitted");
        assert_eq!(report.danger_level, DangerLevel::Warning);
        Ok(())
    }

    /// Owner ruling 2026-12-07 (re-hash after the run): the gate hashes the
    /// binary before it runs and again after. A binary swapped between the
    /// two hashes, here by the fake itself, the way another user with write
    /// access to its folder could, leaves the result capped at Level1, on
    /// the plain and the cross-checked path alike.
    #[cfg(unix)]
    #[tokio::test]
    async fn a_binary_swapped_during_the_run_is_not_verified() -> Result<()> {
        use crate::integrity::solver_integrity::{SolverManifest, SolverManifestEntry};
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir()?;
        let z3 = dir.path().join("z3");
        // The fake reads its input, replaces its own file by rename (the
        // shell keeps reading the old one), and answers `unsat`.
        let script = "#!/bin/sh\ncat > /dev/null\n\
                      cp \"$0\" \"$0.new\" && echo '# swapped' >> \"$0.new\" && mv \"$0.new\" \"$0\"\n\
                      echo unsat\n";
        let manifest = |hash: String| SolverManifest {
            solvers: std::collections::HashMap::from([(
                "z3".to_string(),
                SolverManifestEntry {
                    version: "test".to_string(),
                    shake3_512: hash,
                    path: z3.display().to_string(),
                    fallback_paths: vec![],
                    components: vec![],
                },
            )]),
        };
        let content = "(declare-const x Int)\n(assert (> x x))\n(check-sat)\n";

        for cross_checked in [false, true] {
            std::fs::write(&z3, script)?;
            std::fs::set_permissions(&z3, std::fs::Permissions::from_mode(0o755))?;
            let pinned = IntegrityChecker::compute_shake3_512(&z3)?;
            let dispatcher = ProverDispatcher::new()
                .with_integrity_checker(IntegrityChecker::new(manifest(pinned.clone())));
            let result = if cross_checked {
                dispatcher
                    .verify_proof_cross_checked(ProverKind::Z3, content, &[ProverKind::Z3])
                    .await?
            } else {
                dispatcher.verify_proof(ProverKind::Z3, content).await?
            };
            assert_ne!(
                IntegrityChecker::compute_shake3_512(&z3)?,
                pinned,
                "the fake did not swap itself: {result:?}"
            );
            assert!(
                !result.verified,
                "cross_checked={cross_checked}: {result:?}"
            );
            assert_eq!(
                result.trust_level,
                TrustLevel::Level1,
                "cross_checked={cross_checked}: {result:?}"
            );
            if !cross_checked {
                assert!(
                    result.message.contains("changed while the prover ran"),
                    "{result:?}"
                );
            }
        }
        Ok(())
    }

    /// A fake `z3` that records it ran in `marker` and answers `unsat`.
    #[cfg(unix)]
    fn fake_z3(dir: &std::path::Path, name: &str, marker: &std::path::Path) -> Result<PathBuf> {
        use std::os::unix::fs::PermissionsExt;
        let sub = dir.join(name);
        std::fs::create_dir_all(&sub)?;
        let z3 = sub.join("z3");
        std::fs::write(
            &z3,
            format!(
                "#!/bin/sh\ncat > /dev/null\necho ran > '{}'\necho unsat\n",
                marker.display()
            ),
        )?;
        std::fs::set_permissions(&z3, std::fs::Permissions::from_mode(0o755))?;
        Ok(z3)
    }

    /// Owner rulings 2026-12-07 (route the CLI through the dispatcher;
    /// accept `--executable` only if its hash matches): a caller's file and
    /// configuration go through the gate. A caller-chosen binary runs, but
    /// counts as verified only when it matches the prover's pin; otherwise
    /// the result is capped at Level1 and the message says why.
    #[cfg(unix)]
    #[tokio::test]
    async fn a_callers_executable_counts_only_when_it_matches_the_pin() -> Result<()> {
        use crate::integrity::solver_integrity::{SolverManifest, SolverManifestEntry};

        let dir = tempfile::tempdir()?;
        let marker = dir.path().join("ran");
        let pinned = fake_z3(dir.path(), "pinned", &marker)?;
        let manifest = SolverManifest {
            solvers: std::collections::HashMap::from([(
                "z3".to_string(),
                SolverManifestEntry {
                    version: "test".to_string(),
                    shake3_512: IntegrityChecker::compute_shake3_512(&pinned)?,
                    path: pinned.display().to_string(),
                    fallback_paths: vec![],
                    components: vec![],
                },
            )]),
        };
        let dispatcher =
            ProverDispatcher::new().with_integrity_checker(IntegrityChecker::new(manifest));
        let proof = dir.path().join("p.smt2");
        std::fs::write(
            &proof,
            "(declare-const x Int)\n(assert (> x x))\n(check-sat)\n",
        )?;
        let base = |exe: &std::path::Path| ProverConfig {
            timeout: 30,
            executable: exe.to_path_buf(),
            ..ProverConfig::default()
        };

        // The same bytes at another path match the pin.
        let copy = fake_z3(dir.path(), "copy", &marker)?;
        let result = dispatcher
            .verify_with_config(ProverKind::Z3, ProofSource::File(&proof), base(&copy))
            .await?;
        assert!(marker.exists(), "{result:?}");
        assert!(result.verified, "{result:?}");
        assert!(result.trust_level > TrustLevel::Level1, "{result:?}");

        // Other bytes run, but are not verified, and the message says why.
        std::fs::remove_file(&marker)?;
        let other = fake_z3(dir.path(), "other", &dir.path().join("other-ran"))?;
        let result = dispatcher
            .verify_with_config(ProverKind::Z3, ProofSource::File(&proof), base(&other))
            .await?;
        assert!(dir.path().join("other-ran").exists(), "{result:?}");
        assert!(!result.verified, "{result:?}");
        assert_eq!(result.trust_level, TrustLevel::Level1, "{result:?}");
        assert!(
            result.message.contains("does not match the pin"),
            "{result:?}"
        );

        // With no executable named, the pinned binary runs.
        let result = dispatcher
            .verify_with_config(
                ProverKind::Z3,
                ProofSource::File(&proof),
                ProverConfig {
                    timeout: 30,
                    ..ProverConfig::default()
                },
            )
            .await?;
        assert!(marker.exists(), "{result:?}");
        assert!(result.trust_level > TrustLevel::Level1, "{result:?}");
        Ok(())
    }

    /// Without a checker every result is capped, and the message says so.
    #[tokio::test]
    async fn without_a_manifest_the_message_says_why() -> Result<()> {
        let dispatcher = ProverDispatcher::new();
        let content = "region P { x: f32 } [4]\nregion.get P[0] .x\n";
        let result = dispatcher
            .verify_with_config(
                ProverKind::TypedWasm,
                ProofSource::Content(content),
                ProverConfig::default(),
            )
            .await?;
        assert_eq!(result.trust_level, TrustLevel::Level1, "{result:?}");
        assert!(result.message.contains("no solver manifest"), "{result:?}");
        Ok(())
    }

    /// Owner ruling 2026-12-07 (gate on echidna itself): a backend that runs
    /// no external binary passes the gate only when the running echidna
    /// binary matches the manifest's `echidna` entry. That entry does not
    /// pass any external prover.
    #[tokio::test]
    async fn in_process_backends_gate_on_echidna_itself() -> Result<()> {
        use crate::integrity::solver_integrity::{
            SolverManifest, SolverManifestEntry, SELF_MANIFEST_KEY,
        };
        use std::io::Write;

        let mut running = tempfile::NamedTempFile::new()?;
        running.write_all(b"echidna build")?;
        let manifest = |hash: String| SolverManifest {
            solvers: std::collections::HashMap::from([(
                SELF_MANIFEST_KEY.to_string(),
                SolverManifestEntry {
                    version: "test".to_string(),
                    shake3_512: hash,
                    path: running.path().display().to_string(),
                    fallback_paths: vec![],
                    components: vec![],
                },
            )]),
        };
        let dispatcher = |hash: String| {
            ProverDispatcher::new().with_integrity_checker(
                IntegrityChecker::new(manifest(hash)).with_self_exe(running.path().to_path_buf()),
            )
        };
        let content = "region P { x: f32; y: f32; mass: f64 } [1024]\n\
                       effect P { read; write }\n\
                       region.get P[0] .x\n\
                       region.get P[512] .mass\n\
                       region.set P .y, 3.14\n\
                       linear.acquire P\n\
                       linear.release P\n";

        let pinned = dispatcher(IntegrityChecker::compute_shake3_512(running.path())?);
        assert_eq!(
            pinned.check_integrity(ProverKind::TypedWasm).await,
            IntegrityCheck::InProcess
        );
        assert!(matches!(
            pinned.check_integrity(ProverKind::Z3).await,
            IntegrityCheck::Failed(_)
        ));
        let result = pinned.verify_proof(ProverKind::TypedWasm, content).await?;
        assert!(result.verified, "{result:?}");
        assert!(result.trust_level > TrustLevel::Level1, "{result:?}");

        let unpinned = dispatcher("PLACEHOLDER_COMPUTE_ON_FIRST_RUN".to_string());
        assert!(matches!(
            unpinned.check_integrity(ProverKind::TypedWasm).await,
            IntegrityCheck::Failed(_)
        ));
        let result = unpinned
            .verify_proof(ProverKind::TypedWasm, content)
            .await?;
        assert_eq!(result.trust_level, TrustLevel::Level1, "{result:?}");
        Ok(())
    }

    /// Lean is asked already when its file is parsed, and here nothing is left to
    /// check after that. It ran all the same.
    #[cfg(unix)]
    #[tokio::test]
    async fn a_result_says_how_the_programs_ran_that_did_run() -> Result<()> {
        let sandbox_of = |kind, program: &str, text: &'static str| {
            let base = ProverConfig {
                executable: program.into(),
                sandbox: SandboxMode::None,
                ..ProverConfig::default()
            };
            async move {
                ProverDispatcher::new()
                    .verify_with_config(kind, ProofSource::Content(text), base)
                    .await
                    .map(|result| result.sandbox)
            }
        };
        let (lean, z3) = (ProverKind::Lean, ProverKind::Z3);
        let smt = "(assert false)\n(check-sat)\n";
        let ran = Some(SandboxMode::None.in_effect());
        assert_eq!(sandbox_of(lean, "/bin/true", "-- nothing\n").await?, ran);
        assert_eq!(sandbox_of(z3, "/bin/true", smt).await?, ran);
        assert_eq!(sandbox_of(z3, "/nonexistent", smt).await?, None);
        assert_eq!(sandbox_of(z3, "/bin/true", "").await?, None);
        Ok(())
    }

    #[tokio::test]
    async fn test_poisoned_dispatch_health_rejects_snapshots_and_proofs() {
        let dispatcher = ProverDispatcher::new();
        let poison = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _guard = dispatcher
                .health_status
                .lock()
                .expect("initially healthy lock");
            panic!("deliberate poison regression fixture");
        }));
        assert!(poison.is_err());
        assert!(dispatcher.health_status().is_err());
        assert!(dispatcher.degradation_mode().is_err());
        assert!(dispatcher
            .record_prover_result(ProverKind::Z3, &ProverOutcome::Proved { elapsed_ms: 1 }, 1)
            .is_err());
        let error = dispatcher
            .verify_proof(ProverKind::Z3, "(assert true)")
            .await
            .expect_err("poisoned health cannot produce a successful proof result");
        assert!(error.to_string().contains("health state is poisoned"));
    }

    #[test]
    fn test_dispatch_config_defaults() {
        let config = DispatchConfig::default();
        assert!(!config.cross_check);
        assert_eq!(config.min_trust_level, TrustLevel::Level2);
        assert!(config.track_axioms);
        assert_eq!(config.timeout, 300);
    }

    #[test]
    fn test_prover_selection_smt() {
        let prover = ProverDispatcher::select_prover("(set-logic QF_LIA)\n(assert (> x 0))", None);
        assert_eq!(prover, ProverKind::Z3);
    }

    #[test]
    fn test_prover_selection_tptp() {
        let prover = ProverDispatcher::select_prover("fof(ax1, axiom, p(a)).", None);
        assert_eq!(prover, ProverKind::Vampire);
    }

    #[test]
    fn test_prover_selection_coq() {
        let prover =
            ProverDispatcher::select_prover("Theorem foo : True.\nProof.\nexact I.\nQed.", None);
        assert_eq!(prover, ProverKind::Coq);
    }

    #[test]
    fn test_prover_selection_from_extension() {
        let prover = ProverDispatcher::select_prover("anything", Some("smt2"));
        assert_eq!(prover, ProverKind::Z3);
    }

    #[test]
    fn test_prover_selection_default() {
        let prover = ProverDispatcher::select_prover("unknown content", None);
        assert_eq!(prover, ProverKind::Lean);
    }

    #[test]
    fn test_dispatch_result_serialization() {
        let result = DispatchResult {
            verified: true,
            trust_level: TrustLevel::Level4,
            provers_used: vec!["Lean".to_string()],
            proof_time_ms: 1500,
            goals_remaining: 0,
            axiom_report: None,
            certificate_hash: None,
            message: "OK".to_string(),
            cross_checked: false,
            outcome: ProverOutcome::Proved { elapsed_ms: 1500 },
            diagnostics: None,
            needs_review: false,
            arbitration: None,
            sandbox: Some(SandboxMode::Bwrap),
        };

        let json = serde_json::to_string(&result).unwrap();
        assert!(json.contains("Level4"));
    }

    #[test]
    fn test_dispatch_result_deserialization() {
        let json = r#"{"verified":false,"trust_level":"Level1","provers_used":["Z3"],"proof_time_ms":100,"goals_remaining":1,"axiom_report":null,"certificate_hash":null,"message":"Failed","cross_checked":false}"#;
        let result: DispatchResult = serde_json::from_str(json).unwrap();
        assert!(!result.verified);
        assert_eq!(result.trust_level, TrustLevel::Level1);
        assert_eq!(result.goals_remaining, 1);
    }

    #[test]
    fn test_prover_selection_agda() {
        let prover =
            ProverDispatcher::select_prover("module MyModule where\ndata Nat : Set where", None);
        assert_eq!(prover, ProverKind::Agda);
    }

    #[test]
    fn test_prover_selection_isabelle() {
        let prover = ProverDispatcher::select_prover("theory MyTheory\nimports Main", None);
        assert_eq!(prover, ProverKind::Isabelle);
    }

    #[test]
    fn test_prover_selection_cnf_tptp() {
        let prover = ProverDispatcher::select_prover("cnf(ax1, axiom, p(a)).", None);
        assert_eq!(prover, ProverKind::Vampire);
    }

    #[test]
    fn test_dispatch_config_custom() {
        let config = DispatchConfig {
            cross_check: true,
            min_trust_level: TrustLevel::Level4,
            track_axioms: false,
            generate_certificates: true,
            timeout: 600,
            diagnostics: false,
            arbitration_policy: Default::default(),
        };
        assert!(config.cross_check);
        assert_eq!(config.min_trust_level, TrustLevel::Level4);
        assert!(!config.track_axioms);
        assert!(config.generate_certificates);
        assert_eq!(config.timeout, 600);
    }

    #[test]
    fn test_prover_dispatcher_default() {
        let dispatcher = ProverDispatcher::default();
        assert!(!dispatcher.config.cross_check);
    }

    #[test]
    fn test_prover_dispatcher_with_config() {
        let config = DispatchConfig {
            cross_check: true,
            ..Default::default()
        };
        let dispatcher = ProverDispatcher::with_config(config);
        assert!(dispatcher.config.cross_check);
    }

    #[cfg(not(feature = "chapel"))]
    #[tokio::test]
    async fn test_verify_proof_parallel_falls_back_without_chapel() {
        // Without the chapel feature the parallel entry point must still
        // return a DispatchResult via the sequential path. We only assert
        // the call returns Ok — prover execution itself is exercised in
        // other tests.
        let dispatcher = ProverDispatcher::new();
        let result = dispatcher
            .verify_proof_parallel("(set-logic QF_LIA)\n(assert (> x 0))")
            .await;
        assert!(
            result.is_ok(),
            "parallel dispatch should fall back cleanly without chapel feature"
        );
    }

    #[cfg(feature = "chapel")]
    #[tokio::test]
    async fn test_verify_proof_parallel_chapel_path() {
        // With the chapel feature enabled, the parallel entry point should
        // reach either the Chapel runtime (30-prover fanout) or the
        // sequential fallback — both must yield a DispatchResult.
        let dispatcher = ProverDispatcher::new();
        let result = dispatcher
            .verify_proof_parallel("(set-logic QF_LIA)\n(assert (> x 0))")
            .await;
        assert!(
            result.is_ok(),
            "Chapel parallel dispatch must return Ok (either Chapel or fallback)"
        );
    }

    // ----- VeriSim writer wiring ------------------------------------------

    #[cfg(feature = "verisim")]
    #[test]
    fn test_with_verisim_writer_attaches_client() {
        // The builder must set the `verisim_writer` field so subsequent
        // dispatch calls can fire `record_proof_attempt`. We can't exercise
        // the spawn path without a live VeriSimDB, but we can confirm the
        // writer is wired.
        let dispatcher = ProverDispatcher::new().with_verisim_writer("http://127.0.0.1:7700");
        assert!(
            dispatcher.verisim_writer.is_some(),
            "with_verisim_writer must populate the verisim_writer field"
        );
    }

    #[cfg(feature = "verisim")]
    #[test]
    fn test_build_proof_attempt_proved_outcome() {
        use crate::core::{Goal, Term};

        let goal = Goal {
            id: "g0".to_string(),
            target: Term::Const("True".to_string()),
            hypotheses: vec![],
        };
        let outcome = ProverOutcome::Proved { elapsed_ms: 42 };

        let attempt = build_proof_attempt(ProverKind::Z3, Some(&goal), &outcome, 42, Some("smoke"));

        assert_eq!(attempt.outcome, "success");
        assert_eq!(attempt.confidence, 1.0);
        assert_eq!(attempt.obligation_class, "smoke");
        assert_eq!(attempt.prover_used, "z3");
        assert_eq!(attempt.duration_ms, 42);
        assert_eq!(attempt.strategy_tag, "dispatch");
        assert!(
            !attempt.obligation_id.is_empty() && attempt.obligation_id != "unknown",
            "obligation_id must be a real goal_identity hash"
        );
    }

    #[cfg(feature = "verisim")]
    #[test]
    fn test_build_proof_attempt_outcome_mapping() {
        use crate::core::{Goal, Term};

        let goal = Goal {
            id: "g0".to_string(),
            target: Term::Const("False".to_string()),
            hypotheses: vec![],
        };

        let cases: Vec<(ProverOutcome, &str)> = vec![
            (
                ProverOutcome::NoProofFound {
                    elapsed_ms: 10,
                    reason: None,
                },
                "failure",
            ),
            (
                ProverOutcome::InvalidInput {
                    reason: "syntax".to_string(),
                    location: None,
                },
                "failure",
            ),
            (ProverOutcome::Timeout { limit_secs: 30 }, "timeout"),
            (
                ProverOutcome::UnsupportedFeature {
                    feature: "uf".to_string(),
                },
                "unknown",
            ),
            (
                ProverOutcome::SystemError {
                    detail: "io".to_string(),
                },
                "unknown",
            ),
        ];

        for (outcome, expected) in cases {
            let a = build_proof_attempt(ProverKind::Z3, Some(&goal), &outcome, 10, None);
            assert_eq!(
                a.outcome, expected,
                "outcome {:?} should map to '{}'",
                outcome, expected
            );
            assert_eq!(a.confidence, 0.0, "non-Proved outcomes get confidence 0.0");
        }
    }

    #[cfg(feature = "verisim")]
    #[test]
    fn test_build_proof_attempt_no_goal_uses_unknown_id() {
        // Parse-failure path passes goal=None. Must still produce a valid
        // ProofAttempt rather than panicking.
        let outcome = ProverOutcome::InvalidInput {
            reason: "bad".to_string(),
            location: None,
        };
        let attempt = build_proof_attempt(ProverKind::Coq, None, &outcome, 1, None);
        assert_eq!(attempt.obligation_id, "unknown");
        assert_eq!(attempt.claim, "");
        assert_eq!(attempt.obligation_class, "unknown");
    }

    #[cfg(feature = "verisim")]
    #[tokio::test]
    async fn test_verify_proof_with_class_threads_class_to_inner() {
        // The inner accepts an obligation_class which gets attributed to the
        // ProofAttempt row. We can't observe the row without VeriSimDB, but we
        // can confirm the call typechecks and returns Ok end-to-end.
        let dispatcher = ProverDispatcher::new();
        let result = dispatcher
            .verify_proof_with_class(
                ProverKind::Z3,
                "(set-logic QF_LIA)\n(assert (> x 0))\n(check-sat)",
                Some("smoke-test"),
            )
            .await;
        assert!(
            result.is_ok(),
            "verify_proof_with_class must complete with Some(class)"
        );
    }

    #[cfg(feature = "verisim")]
    #[tokio::test]
    async fn test_verify_proof_with_unreachable_writer_still_returns_ok() {
        // Spawning a record to an unreachable VeriSimDB must NOT block or
        // fail dispatch. The dispatch result must come back even though the
        // background HTTP write will eventually time out and warn.
        let dispatcher = ProverDispatcher::new().with_verisim_writer("http://127.0.0.1:1");
        let result = dispatcher
            .verify_proof(
                ProverKind::Z3,
                "(set-logic QF_LIA)\n(assert (> x 0))\n(check-sat)",
            )
            .await;
        assert!(
            result.is_ok(),
            "dispatch must complete even with unreachable VeriSim writer"
        );
    }

    /// Owner ruling 2026-12-07 (pass pinned paths in): the Chapel route runs
    /// only binaries that passed the integrity gate, at the verified path,
    /// never a `z3` it finds on PATH; a tampered binary is left out and the
    /// result does not count. Runs in a child process, which gets a PATH
    /// holding only a decoy `z3` before the Chapel runtime starts.
    #[cfg(all(feature = "chapel", echidna_chapel_real, target_os = "linux"))]
    #[tokio::test]
    async fn chapel_dispatch_runs_only_pinned_binaries() -> Result<()> {
        use crate::integrity::solver_integrity::{SolverManifest, SolverManifestEntry};
        use std::os::unix::fs::PermissionsExt;

        const CHILD: &str = "ECHIDNA_CHAPEL_DISPATCH_CHILD";
        const DIR: &str = "ECHIDNA_CHAPEL_DISPATCH_DIR";
        let content = "(declare-const x Int)\n(assert (> x x))\n(check-sat)\n";
        // A fake z3 that records it ran in `<dir>/<mark>`. It drains its
        // stdin first, as Z3 does (the sequential backend writes to it).
        let fake = |dir: &std::path::Path, mark: &str| -> Result<PathBuf> {
            std::fs::create_dir_all(dir)?;
            let z3 = dir.join("z3");
            std::fs::write(
                &z3,
                format!(
                    "#!/bin/sh\n/bin/cat > /dev/null\necho ran > '{}'\necho unsat\n",
                    dir.join(mark).display()
                ),
            )?;
            std::fs::set_permissions(&z3, std::fs::Permissions::from_mode(0o755))?;
            Ok(z3)
        };

        if let Some(root) = std::env::var_os(CHILD).and(std::env::var_os(DIR)) {
            let root = PathBuf::from(root);
            let pinned = fake(&root.join("pinned"), "ran")?;
            let decoy_mark = root.join("on-path").join("ran");
            let manifest = |hash: String| SolverManifest {
                solvers: std::collections::HashMap::from([(
                    "z3".to_string(),
                    SolverManifestEntry {
                        version: "test".to_string(),
                        shake3_512: hash,
                        path: pinned.display().to_string(),
                        fallback_paths: vec![],
                        components: vec![],
                    },
                )]),
            };

            // Pinned: Chapel runs the verified path, and the result counts.
            let hash = IntegrityChecker::compute_shake3_512(&pinned)?;
            let dispatcher = ProverDispatcher::new()
                .with_integrity_checker(IntegrityChecker::new(manifest(hash.clone())));
            let result = dispatcher.verify_proof_parallel(content).await?;
            assert!(
                pinned.with_file_name("ran").exists(),
                "the pinned z3 did not run: {result:?}"
            );
            assert!(
                !decoy_mark.exists(),
                "Chapel ran the z3 on PATH: {result:?}"
            );
            assert!(
                result
                    .message
                    .starts_with("Chapel parallel proof verified by Z3"),
                "the Chapel route did not decide: {result:?}"
            );
            assert_eq!(result.provers_used, vec!["Z3".to_string()], "{result:?}");
            assert!(
                result.verified && result.trust_level > TrustLevel::Level1,
                "{result:?}"
            );
            std::fs::remove_file(pinned.with_file_name("ran"))?;

            // Exit code 0 is not a proof: a pinned z3 that answers `sat`.
            let sat = fake(&root.join("sat"), "ran")?;
            let script = std::fs::read_to_string(&sat)?.replace("echo unsat", "echo sat");
            std::fs::write(&sat, script)?;
            let mut answers_sat = manifest(IntegrityChecker::compute_shake3_512(&sat)?);
            if let Some(entry) = answers_sat.solvers.get_mut("z3") {
                entry.path = sat.display().to_string();
            }
            let result = ProverDispatcher::new()
                .with_integrity_checker(IntegrityChecker::new(answers_sat))
                .verify_proof_parallel(content)
                .await?;
            assert!(sat.with_file_name("ran").exists(), "{result:?}");
            assert!(!result.verified, "{result:?}");
            assert_eq!(result.outcome.status_str(), "NO_PROOF_FOUND", "{result:?}");

            // Tampered after pinning: Chapel leaves it out, and the
            // sequential fallback does not count either.
            let tampered = fake(&root.join("pinned"), "tampered")?;
            assert_ne!(IntegrityChecker::compute_shake3_512(&tampered)?, hash);
            let result = dispatcher.verify_proof_parallel(content).await?;
            assert!(
                !tampered.with_file_name("tampered").exists(),
                "the tampered z3 ran: {result:?}"
            );
            assert!(!result.verified, "{result:?}");
            assert_eq!(result.trust_level, TrustLevel::Level1, "{result:?}");
            println!("ECHIDNA_CHAPEL_DISPATCH_PROBE_COMPLETED");
            return Ok(());
        }

        let root = tempfile::tempdir()?;
        let decoy = fake(&root.path().join("on-path"), "ran")?;
        // A working `which` beside the decoy, so a PATH lookup would find
        // the decoy (the pre-2026-12-07 Chapel route did exactly that).
        std::os::unix::fs::symlink(which::which("which")?, decoy.with_file_name("which"))?;
        let output = std::process::Command::new(std::env::current_exe()?)
            .args([
                "--exact",
                "dispatch::tests::chapel_dispatch_runs_only_pinned_binaries",
                "--nocapture",
            ])
            .env(CHILD, "1")
            .env(DIR, root.path())
            .env("PATH", decoy.parent().unwrap())
            .stdin(std::process::Stdio::null())
            .output()?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.status.success() && stdout.contains("ECHIDNA_CHAPEL_DISPATCH_PROBE_COMPLETED"),
            "child failed ({}):\n{stdout}\n{}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
        Ok(())
    }
}
