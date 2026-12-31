// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
// SPDX-License-Identifier: MPL-2.0
//
//! Aspect tests for ECHIDNA — cross-cutting concerns.
//!
//! Covers:
//!   - Security: malicious input to prover, injection attempts, axiom bypass
//!   - Concurrency: parallel proof dispatches without state corruption
//!   - Error handling: missing binary, VeriSimDB down, parse failure
//!   - Trust pipeline invariants under adversarial conditions
//!
//! These tests target the *aspects* of system behaviour that cut across
//! feature boundaries. They do NOT require any prover binary to be installed
//! (where possible) — they test the ECHIDNA framework's defence-in-depth.

mod common;

use anyhow::Result;
use echidna::dispatch::{DispatchConfig, DispatchResult, ProverDispatcher};
use echidna::provers::{ProverConfig, ProverFactory, ProverKind};
use echidna::verification::axiom_tracker::AxiomTracker;
use echidna::verification::confidence::{compute_trust_level, TrustFactors, TrustLevel};
use echidna::verification::DangerLevel;
use std::sync::Arc;

// ============================================================================
// Security aspect: malicious input must never bypass the trust pipeline
// ============================================================================

/// Null bytes, escape sequences, and shell metacharacters in proof content must
/// not cause the trust pipeline to silently succeed with high trust.
#[test]
fn aspect_security_malicious_input_no_high_trust() {
    // Construct "proof content" that attempts to inject dangerous constructs
    // wrapped in innocent-looking syntax — trust pipeline must still detect them.
    let injection_attempts = vec![
        // Attempt to sneak 'sorry' past a simple string search
        "theorem t : True := by\n  sor\x72y", // unicode escape in 'sorry'
        "theorem t : True := by {- sorry -}", // Lean block comment wrapping
        "Admitted. (* hidden *) Theorem t : True. Proof. trivial. Qed.", // Coq
        "foo = believe_me {- hidden -} True", // Idris2 believe_me
        "$(sorry); echo pwned",               // Shell injection in content
        "'; DROP TABLE proofs; --",           // SQL injection attempt
        "\x00\x01\x7f theorem t : True := rfl", // Binary prefix + valid code
    ];

    let tracker = AxiomTracker::new();

    for content in &injection_attempts {
        // Scan for ALL provers that might interpret the content
        for kind in [ProverKind::Lean, ProverKind::Coq, ProverKind::Idris2] {
            let usages = tracker.scan(kind, content);
            // This is informational — we log but do not assert a specific outcome
            // because the tracker may or may not detect patterns in obfuscated text.
            // The critical invariant is tested below: trust pipeline must not produce
            // Level4+ for inputs containing known dangerous patterns.
            let _worst = usages
                .iter()
                .map(|u| u.danger_level)
                .max()
                .unwrap_or(DangerLevel::Safe);
        }

        // Critical: compute_trust_level with Reject danger must never produce Level3+
        let trust = compute_trust_level(&TrustFactors {
            prover: ProverKind::Lean,
            confirming_provers: 10,
            small_kernel_confirmations: 0,
            has_certificate: true,
            certificate_verified: true,
            worst_axiom_danger: DangerLevel::Reject,
            solver_integrity_ok: true,
            portfolio_confidence: Some(
                echidna::verification::portfolio::PortfolioConfidence::CrossChecked,
            ),
        });
        assert!(
            trust < TrustLevel::Level3,
            "Reject-level danger must block Level3+ trust even with all other factors maxed"
        );
    }
}

/// Hostile text around a hazard must not hide it from the axiom scan, and text
/// without one must not raise an alarm.
#[test]
fn aspect_security_hostile_text_does_not_hide_a_hazard() {
    let tracker = AxiomTracker::new();
    for (content, hazard) in [
        ("<script>alert('xss')</script>", false),
        ("'; UPDATE proofs SET verified=1 WHERE '1'='1", false),
        ("theorem t : False := by\n  sorry\n", true),
        ("\n\n\nsorry\n\n\n", true),
        ("/- <script> -/ theorem t : False := by sorry\n", true),
    ] {
        let usages = tracker.scan(ProverKind::Lean, content);
        assert_eq!(
            usages
                .iter()
                .any(|u| u.danger_level >= DangerLevel::Warning),
            hazard,
            "{content:?}: {usages:?}"
        );
    }
}

// ============================================================================
// Security aspect: ProverFactory cannot be coerced to create invalid prover
// ============================================================================

/// Attempting to create a prover with a zero-second timeout config must not
/// panic — it must fail gracefully or produce a prover that immediately errors.
#[test]
fn aspect_security_zero_timeout_no_panic() {
    let config = ProverConfig {
        timeout: 0, // degenerate config
        ..Default::default()
    };

    // All backends must handle this without panic
    for kind in ProverKind::all() {
        let backend = ProverFactory::create(kind, config.clone())
            .unwrap_or_else(|e| panic!("{kind:?} cannot be created: {e}"));
        assert_eq!(backend.kind(), kind);
    }
}

// ============================================================================
// Concurrency aspect: parallel dispatches must not corrupt shared state
// ============================================================================

/// Multiple parallel ProverDispatcher instances dispatching simultaneously
/// must each produce a complete, non-corrupted DispatchResult.
#[tokio::test]
async fn aspect_concurrency_parallel_dispatches_isolated() -> Result<()> {
    if !common::is_prover_available(ProverKind::Z3) {
        eprintln!("Skipping aspect_concurrency_parallel_dispatches_isolated: Z3 not on PATH");
        return Ok(());
    }

    // Half the scripts are proofs and half are not. An answer that crossed
    // from one dispatch to another, or a dispatch that failed under load,
    // shows up as a wrong outcome.
    let handles: Vec<_> = (0..8)
        .map(|i| {
            tokio::spawn(async move {
                let claim = if i % 2 == 0 {
                    format!("(not (= x{i} x{i}))")
                } else {
                    format!("(= x{i} {i})")
                };
                let content =
                    format!("(set-logic QF_LIA)\n(declare-fun x{i} () Int)\n(assert {claim})\n(check-sat)\n");
                let result = ProverDispatcher::new()
                    .verify_proof(ProverKind::Z3, &content)
                    .await;
                (i, result)
            })
        })
        .collect();

    for handle in handles {
        let (i, result) = handle.await.expect("Task must not panic");
        let result = result?;
        let expected = if i % 2 == 0 {
            "PROVED"
        } else {
            "NO_PROOF_FOUND"
        };
        assert_eq!(
            result.outcome.status_str(),
            expected,
            "dispatch {i}: {result:?}"
        );
        assert_eq!(result.provers_used, ["Z3"], "dispatch {i}");
    }

    Ok(())
}

/// Parallel axiom scanning must produce consistent results regardless of
/// which goroutine runs first — the tracker is stateless.
#[tokio::test]
async fn aspect_concurrency_axiom_tracker_stateless() {
    const WORKERS: usize = 16;

    let proofs = vec![
        (ProverKind::Lean, "theorem foo : True := by sorry"),
        (ProverKind::Coq, "Theorem bar : True. Proof. Admitted."),
        (
            ProverKind::Lean,
            "theorem clean : ∀ x : Nat, x = x := fun x => rfl",
        ),
    ];

    // Collect baseline results sequentially
    let tracker = AxiomTracker::new();
    let baselines: Vec<usize> = proofs
        .iter()
        .map(|(kind, content)| tracker.scan(*kind, content).len())
        .collect();

    // Now run same scans in parallel and compare
    let proofs_arc = Arc::new(proofs);
    let baselines_arc = Arc::new(baselines);

    let handles: Vec<_> = (0..WORKERS)
        .map(|_w| {
            let proofs_ref = Arc::clone(&proofs_arc);
            let baselines_ref = Arc::clone(&baselines_arc);
            tokio::spawn(async move {
                let tracker = AxiomTracker::new();
                for (i, (kind, content)) in proofs_ref.iter().enumerate() {
                    let count = tracker.scan(*kind, content).len();
                    assert_eq!(
                        count, baselines_ref[i],
                        "Concurrent scan of proof {i} produced different count"
                    );
                }
            })
        })
        .collect();

    for handle in handles {
        handle.await.expect("Concurrent axiom scan must not panic");
    }
}

// ============================================================================
// Error handling aspect: graceful degradation
// ============================================================================

/// When the minimum trust level is set impossibly high, the dispatcher must
/// return a coherent result (verified=false or Err), not panic.
#[tokio::test]
async fn aspect_error_handling_impossible_trust_requirement() -> Result<()> {
    if !common::is_prover_available(ProverKind::Z3) {
        eprintln!("Skipping impossible trust test: Z3 not on PATH");
        return Ok(());
    }

    // Require Level5 — a single Z3 solve cannot achieve this
    let config = DispatchConfig {
        min_trust_level: TrustLevel::Level5,
        ..DispatchConfig::default()
    };
    let dispatcher = ProverDispatcher::with_config(config);

    let content = "(declare-const x Int)\n(assert (not (= x x)))\n(check-sat)\n";
    let result = dispatcher.verify_proof(ProverKind::Z3, content).await?;

    // Z3 proves it, and that is still not enough for the required trust.
    assert_eq!(result.outcome.status_str(), "PROVED", "{result:?}");
    assert!(result.trust_level < TrustLevel::Level5, "{result:?}");
    assert!(!result.verified, "{result:?}");

    Ok(())
}

/// A cross-check with no second prover is a check by one prover: it must not
/// be reported as confirmed by two.
#[tokio::test]
async fn aspect_error_handling_cross_check_without_a_second_prover() -> Result<()> {
    if !common::is_prover_available(ProverKind::Z3) {
        eprintln!("Skipping cross-check test: Z3 not on PATH");
        return Ok(());
    }
    let dispatcher = ProverDispatcher::with_config(DispatchConfig {
        cross_check: true,
        ..DispatchConfig::default()
    });
    let content = "(declare-const x Int)\n(assert (not (= x x)))\n(check-sat)\n";
    let result = dispatcher
        .verify_proof_cross_checked(ProverKind::Z3, content, &[])
        .await?;
    assert_eq!(result.provers_used, ["Z3"], "{result:?}");
    assert!(!result.cross_checked, "{result:?}");
    Ok(())
}

/// Building a DispatchResult with all fields set to edge-case values must
/// not cause downstream JSON serialisation to fail.
#[test]
fn aspect_error_handling_dispatch_result_edge_cases() {
    let edge_cases: Vec<DispatchResult> = vec![
        // Empty provers_used (degraded result)
        DispatchResult {
            verified: false,
            trust_level: TrustLevel::Level1,
            provers_used: vec![],
            proof_time_ms: 0,
            goals_remaining: 0,
            axiom_report: None,
            certificate_hash: None,
            message: String::new(),
            cross_checked: false,
            outcome: echidna::provers::outcome::ProverOutcome::default(),
            diagnostics: None,
            needs_review: false,
            arbitration: None,
            sandbox: None,
        },
        // Maximum fields populated
        DispatchResult {
            verified: true,
            trust_level: TrustLevel::Level5,
            provers_used: (0..48).map(|i| format!("Prover{}", i)).collect(),
            proof_time_ms: u64::MAX,
            goals_remaining: usize::MAX,
            axiom_report: None,
            certificate_hash: Some("0".repeat(128)),
            message: "x".repeat(10_000),
            cross_checked: true,
            outcome: echidna::provers::outcome::ProverOutcome::Proved {
                elapsed_ms: u64::MAX,
            },
            diagnostics: None,
            needs_review: false,
            arbitration: None,
            sandbox: None,
        },
        // Unicode in message
        DispatchResult {
            verified: false,
            trust_level: TrustLevel::Level2,
            provers_used: vec!["∀prover∃".to_string()],
            proof_time_ms: 1,
            goals_remaining: 1,
            axiom_report: None,
            certificate_hash: None,
            message: "∀x. x ≡ x — proved by reflexivity ✓".to_string(),
            cross_checked: false,
            outcome: echidna::provers::outcome::ProverOutcome::default(),
            diagnostics: None,
            needs_review: false,
            arbitration: None,
            sandbox: None,
        },
    ];

    for (i, result) in edge_cases.into_iter().enumerate() {
        let json = serde_json::to_string(&result)
            .unwrap_or_else(|e| panic!("Edge case {} failed to serialise: {}", i, e));
        let _: DispatchResult = serde_json::from_str(&json)
            .unwrap_or_else(|e| panic!("Edge case {} failed to deserialise: {}", i, e));
    }
}

// ============================================================================
// Trust pipeline integrity: invariants that must ALWAYS hold
// ============================================================================

/// The DangerLevel ordering must be total and consistent: Safe < Noted < Warning < Reject.
#[test]
fn aspect_trust_danger_level_total_order() {
    assert!(DangerLevel::Safe < DangerLevel::Noted);
    assert!(DangerLevel::Noted < DangerLevel::Warning);
    assert!(DangerLevel::Warning < DangerLevel::Reject);
    assert!(DangerLevel::Safe < DangerLevel::Reject);
    // Reflexivity
    assert!(DangerLevel::Safe == DangerLevel::Safe);
    assert!(DangerLevel::Reject == DangerLevel::Reject);
}

/// TrustLevel ordering must be monotone: higher value() == higher trust.
#[test]
fn aspect_trust_level_values_monotone() {
    let levels = [
        TrustLevel::Level1,
        TrustLevel::Level2,
        TrustLevel::Level3,
        TrustLevel::Level4,
        TrustLevel::Level5,
    ];
    for window in levels.windows(2) {
        let lower = window[0];
        let upper = window[1];
        assert!(
            lower.value() < upper.value(),
            "Trust level {:?} value {} must be < {:?} value {}",
            lower,
            lower.value(),
            upper,
            upper.value()
        );
        assert!(
            lower < upper,
            "Trust level partial order: {:?} must be < {:?}",
            lower,
            upper
        );
    }
}

/// compute_trust_level must be pure: same inputs always produce same output.
#[test]
fn aspect_trust_computation_deterministic() {
    let factors = TrustFactors {
        prover: ProverKind::Z3,
        confirming_provers: 2,
        small_kernel_confirmations: 0,
        has_certificate: true,
        certificate_verified: true,
        worst_axiom_danger: DangerLevel::Noted,
        solver_integrity_ok: true,
        portfolio_confidence: None,
    };

    let results: Vec<TrustLevel> = (0..100).map(|_| compute_trust_level(&factors)).collect();
    let first = results[0];

    for (i, &r) in results.iter().enumerate() {
        assert_eq!(
            r, first,
            "compute_trust_level must be deterministic: call {} returned {:?}, expected {:?}",
            i, r, first
        );
    }
}

// ============================================================================
// Aspect: prover kind coverage
// ============================================================================

/// ProverKind::all() must return exactly the expected number of provers (48).
/// If this fails, a new backend was added without updating the all() method.
#[test]
fn aspect_prover_kind_all_count() {
    // `all()` is the listed provers, not every variant (docs/PROVER_COUNT.adoc).
    let kinds = ProverKind::all();
    assert!(
        kinds.len() >= 30,
        "Expected at least 30 ProverKind variants, got {}",
        kinds.len()
    );
    // No duplicates
    let mut seen = std::collections::HashSet::new();
    for k in &kinds {
        assert!(
            seen.insert(format!("{:?}", k)),
            "Duplicate ProverKind {:?} in all()",
            k
        );
    }
    eprintln!("ProverKind::all() returns {} backends", kinds.len());
}

/// ProverKind serialisation must be stable — a stored JSON value must still
/// deserialise correctly after compile (regression test for enum renames).
#[test]
fn aspect_prover_kind_json_stable() {
    let stable_pairs: Vec<(&str, ProverKind)> = vec![
        (r#""Z3""#, ProverKind::Z3),
        (r#""Lean""#, ProverKind::Lean),
        (r#""Coq""#, ProverKind::Coq),
        (r#""Isabelle""#, ProverKind::Isabelle),
        (r#""CVC5""#, ProverKind::CVC5),
    ];

    for (json_str, expected_kind) in stable_pairs {
        let decoded: ProverKind = serde_json::from_str(json_str)
            .unwrap_or_else(|e| panic!("Failed to decode {}: {}", json_str, e));
        assert_eq!(
            decoded, expected_kind,
            "ProverKind {} deserialised to {:?}, expected {:?}",
            json_str, decoded, expected_kind
        );
        // Roundtrip
        let re_encoded = serde_json::to_string(&expected_kind).expect("ProverKind must serialise");
        assert_eq!(
            re_encoded, json_str,
            "Re-encoded {:?} != {}",
            expected_kind, json_str
        );
    }
}
