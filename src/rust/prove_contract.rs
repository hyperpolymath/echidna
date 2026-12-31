// SPDX-License-Identifier: MPL-2.0

//! Producer side of the `echidna.prove.result/1` contract.
//!
//! `echidna prove <file> --output json` runs one check through the
//! dispatcher, so the solver integrity gate and the trust level apply as
//! for every other route, and prints one [`ProveResult`] as JCS-canonical
//! I-JSON on stdout. The type and its serialiser live in `echidna-core`
//! ([`echidna_core::prove_result`]) so consumers share them; this module
//! turns a dispatcher run into that value.
//!
//! See `docs/PROVE-RESULT-CONTRACT.adoc` for the contract and the status
//! mapping.

use std::path::Path;
use std::time::Instant;

pub use echidna_core::prove_result::{ProveResult, ProveStatus, ProveTrust, SCHEMA};

use crate::dispatch::{DispatchResult, ProofSource, ProverDispatcher};
use crate::provers::{ProverConfig, ProverKind, ProverOutcome};
use crate::verification::axiom_tracker::AxiomTracker;

/// The version string this build writes into `echidna_version`.
pub const ECHIDNA_VERSION: &str = env!("CARGO_PKG_VERSION");

/// Names of the axioms and escape hatches the tracker finds in `content`.
///
/// Uses ECHIDNA's source-level [`AxiomTracker`] for `kind`; returns the
/// constructs only (sorted and de-duplicated by [`ProveResult::new`]).
pub fn axioms_in(kind: ProverKind, content: &str) -> Vec<String> {
    AxiomTracker::new()
        .scan(kind, content)
        .into_iter()
        .map(|u| u.construct)
        .collect()
}

/// Build the result for a backend run that produced `outcome`.
///
/// `confidence` stays `null`: a single-prover check verifies no proof
/// certificate, so there is no receipt-backed figure to report. `level` is
/// `null` too: this is the backend's verdict alone, which no dispatcher
/// has judged. [`result_from_dispatch`] is the judged form.
pub fn result_from_outcome(
    kind: ProverKind,
    goal: &str,
    outcome: &ProverOutcome,
    duration_ms: u64,
    axioms: Vec<String>,
) -> ProveResult {
    ProveResult::new(
        outcome.prove_status(),
        kind.to_string(),
        goal,
        duration_ms,
        outcome.to_string(),
        ProveTrust {
            confidence: None,
            axioms,
            level: None,
            sandbox: None,
        },
        ECHIDNA_VERSION,
    )
}

/// Build the result for a dispatcher run.
///
/// The status is `verified` only when the backend proved the goal and the
/// dispatcher counted it as verified. A goal the backend proved that the
/// dispatcher did not count (the trust level is below its minimum, for
/// example because the solver binary is not pinned) is `unknown`, and the
/// message is the dispatcher's, which says why. Otherwise the status and
/// message come from the backend's outcome. `trust.level` is the
/// dispatcher's trust level in every case.
pub fn result_from_dispatch(
    kind: ProverKind,
    goal: &str,
    dispatch: &DispatchResult,
    duration_ms: u64,
    axioms: Vec<String>,
) -> ProveResult {
    let mut result = result_from_outcome(kind, goal, &dispatch.outcome, duration_ms, axioms);
    if dispatch.outcome.is_proved() && !dispatch.verified {
        result.status = ProveStatus::Unknown;
        result.message = dispatch.message.clone();
    }
    result.trust.level = Some(dispatch.trust_level.value());
    result.trust.sandbox = dispatch.sandbox.map(|mode| mode.as_str().to_string());
    result
}

/// Build the `error` result for a run that failed before the backend check
/// (no backend for the file, unreadable or unparsable input, ...).
///
/// `kind` is the backend if one was selected; otherwise `prover` is empty.
pub fn result_from_error(
    kind: Option<ProverKind>,
    goal: &str,
    err: &anyhow::Error,
    duration_ms: u64,
) -> ProveResult {
    ProveResult::new(
        ProveStatus::Error,
        kind.map(|k| k.to_string()).unwrap_or_default(),
        goal,
        duration_ms,
        format!("{err:#}"),
        ProveTrust::default(),
        ECHIDNA_VERSION,
    )
}

/// Run `file` through `dispatcher` with the caller's `config` and build
/// the result.
///
/// Never fails: every failure becomes an `error` result. `duration_ms`
/// covers reading, parsing and the check. Also returns the backend's
/// [`ProverOutcome`] when the dispatcher ran (for `--diagnose`).
///
/// `config.executable` empty runs the binary the manifest pins; set, it
/// runs that binary, which counts as verified only when it matches the
/// pin ([`ProverDispatcher::verify_with_config`]).
pub async fn run_dispatched(
    dispatcher: &ProverDispatcher,
    kind: ProverKind,
    file: &Path,
    config: ProverConfig,
) -> (ProveResult, Option<ProverOutcome>) {
    let goal = file.display().to_string();
    let start = Instant::now();
    let elapsed = || u64::try_from(start.elapsed().as_millis()).unwrap_or(u64::MAX);

    let content = match crate::provers::bounded_read_proof_file(file).await {
        Ok(c) => c,
        Err(e) => return (result_from_error(Some(kind), &goal, &e, elapsed()), None),
    };
    let dispatch = match dispatcher
        .verify_with_config(kind, ProofSource::File(file), config)
        .await
    {
        Ok(d) => d,
        Err(e) => {
            let e = e.context("Failed to verify proof");
            return (result_from_error(Some(kind), &goal, &e, elapsed()), None);
        },
    };
    let result = result_from_dispatch(kind, &goal, &dispatch, elapsed(), axioms_in(kind, &content));
    (result, Some(dispatch.outcome))
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::verification::confidence::TrustLevel;

    /// Expected JCS line for a given status and message, with fixed fields.
    fn golden(status: &str, prover: &str, message: &str, axioms: &str) -> String {
        golden_at(status, prover, message, axioms, "null")
    }

    /// [`golden`] with a given `trust.level`. A run that has one was made in the
    /// sandbox here.
    fn golden_at(status: &str, prover: &str, message: &str, axioms: &str, level: &str) -> String {
        let sandbox = if level == "null" {
            "null"
        } else {
            r#""bwrap""#
        };
        format!(
            r#"{{"duration_ms":7,"echidna_version":"{ECHIDNA_VERSION}","goal":"g.lean","message":"{message}","prover":"{prover}","schema":"echidna.prove.result/1","status":"{status}","trust":{{"axioms":[{axioms}],"confidence":null,"level":{level},"sandbox":{sandbox}}}}}"#
        )
    }

    /// A dispatcher result with the given verdict, level and outcome.
    fn dispatched(verified: bool, level: TrustLevel, outcome: ProverOutcome) -> DispatchResult {
        DispatchResult {
            verified,
            trust_level: level,
            provers_used: vec!["Lean".into()],
            proof_time_ms: 7,
            goals_remaining: 0,
            axiom_report: None,
            certificate_hash: None,
            message: "Proof verified but trust level Level 1 does not meet minimum Level 2 \
                      (solver integrity not verified: no pin)"
                .into(),
            cross_checked: false,
            outcome,
            diagnostics: None,
            needs_review: false,
            arbitration: None,
            sandbox: Some(crate::provers::SandboxMode::Bwrap),
        }
    }

    /// The dispatcher's judgement decides `verified`: a proof the backend
    /// found but the dispatcher did not count is `unknown`, with the
    /// dispatcher's reason; the level is reported in every case.
    #[test]
    fn golden_output_for_dispatcher_runs() {
        let proved = || ProverOutcome::Proved { elapsed_ms: 7 };
        let counted = result_from_dispatch(
            ProverKind::Lean,
            "g.lean",
            &dispatched(true, TrustLevel::Level2, proved()),
            7,
            vec![],
        );
        assert_eq!(
            counted.to_jcs().unwrap(),
            golden_at("verified", "Lean", "PROVED in 7ms", "", "2")
        );
        let capped = result_from_dispatch(
            ProverKind::Lean,
            "g.lean",
            &dispatched(false, TrustLevel::Level1, proved()),
            7,
            vec![],
        );
        assert_eq!(capped.status, ProveStatus::Unknown);
        assert_eq!(
            capped.to_jcs().unwrap(),
            golden_at(
                "unknown",
                "Lean",
                "Proof verified but trust level Level 1 does not meet minimum Level 2 \
                 (solver integrity not verified: no pin)",
                "",
                "1"
            )
        );
        let refuted = result_from_dispatch(
            ProverKind::Lean,
            "g.lean",
            &dispatched(
                false,
                TrustLevel::Level1,
                ProverOutcome::NoProofFound {
                    elapsed_ms: 7,
                    reason: None,
                },
            ),
            7,
            vec![],
        );
        assert_eq!(
            refuted.to_jcs().unwrap(),
            golden_at("failed", "Lean", "NO_PROOF_FOUND in 7ms", "", "1")
        );
        // A `verified` flag without a proof is not trusted: the outcome rules.
        let inconsistent = result_from_dispatch(
            ProverKind::Lean,
            "g.lean",
            &dispatched(
                true,
                TrustLevel::Level2,
                ProverOutcome::Timeout { limit_secs: 3 },
            ),
            7,
            vec![],
        );
        assert_eq!(inconsistent.status, ProveStatus::Timeout);
        // A run without the sandbox says so.
        let mut free = dispatched(true, TrustLevel::Level2, proved());
        free.sandbox = Some(crate::provers::SandboxMode::None);
        let free = result_from_dispatch(ProverKind::Lean, "g.lean", &free, 7, vec![]);
        assert_eq!(free.trust.sandbox.as_deref(), Some("none"));
    }

    /// Golden JCS bytes for every contract status, via the outcome path.
    #[test]
    fn golden_output_for_each_outcome_status() {
        let cases = [
            (
                ProverOutcome::Proved { elapsed_ms: 7 },
                "verified",
                "PROVED in 7ms",
            ),
            (
                ProverOutcome::NoProofFound {
                    elapsed_ms: 7,
                    reason: None,
                },
                "failed",
                "NO_PROOF_FOUND in 7ms",
            ),
            (
                ProverOutcome::Timeout { limit_secs: 3 },
                "timeout",
                "TIMEOUT after 3s",
            ),
            (
                ProverOutcome::InconsistentPremises { detail: None },
                "unknown",
                "INCONSISTENT_PREMISES",
            ),
            (
                ProverOutcome::SystemError {
                    detail: "lean not found".into(),
                },
                "error",
                "SYSTEM_ERROR: lean not found",
            ),
        ];
        for (outcome, status, message) in cases {
            let r = result_from_outcome(
                ProverKind::Lean,
                "g.lean",
                &outcome,
                7,
                vec!["sorry".into(), "sorry".into()],
            );
            assert_eq!(
                r.to_jcs().unwrap(),
                golden(status, "Lean", message, r#""sorry""#)
            );
        }
    }

    /// A pre-check failure is an `error` with the full error chain.
    #[test]
    fn golden_output_for_pre_check_error() {
        let e = anyhow::anyhow!("no such file").context("Failed to parse proof file");
        let r = result_from_error(None, "g.lean", &e, 7);
        assert_eq!(
            r.to_jcs().unwrap(),
            golden("error", "", "Failed to parse proof file: no such file", "")
        );
    }

    /// The tracker's findings reach `trust.axioms`.
    #[test]
    fn axioms_are_reported_from_the_input() {
        let found = axioms_in(ProverKind::Lean, "theorem t : 1 = 1 := by\n  sorry\n");
        assert!(found.iter().any(|a| a == "sorry"), "{found:?}");
        assert!(axioms_in(ProverKind::Lean, "theorem t : 1 = 1 := rfl\n").is_empty());
    }
}
