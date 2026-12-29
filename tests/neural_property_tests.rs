// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
//
//! Property-based (P2P) tests for neural-foundations/echidna core invariants.
//!
//! Uses `proptest` to verify:
//!   - Trust level monotonicity: more confirming provers never lowers trust
//!   - Axiom danger level ordering: ordering is total and transitive
//!   - ProverKind enumeration: all() has no duplicates and stable ordering

mod common;

use echidna::provers::ProverKind;
use echidna::verification::axiom_tracker::DangerLevel;
use echidna::verification::confidence::{compute_trust_level, TrustFactors, TrustLevel};
use proptest::prelude::*;

// ---------------------------------------------------------------------------
// Property: trust level monotonicity
// ---------------------------------------------------------------------------

proptest! {
    /// More confirming provers must never produce a lower trust level.
    #[test]
    fn prop_trust_level_monotone_with_confirming_provers(
        base_count in 1u32..5,
        extra in 1u32..5
    ) {
        let base_factors = TrustFactors {
            prover: ProverKind::Z3,
            confirming_provers: base_count,
            small_kernel_confirmations: 0,
            has_certificate: false,
            certificate_verified: false,
            worst_axiom_danger: DangerLevel::Safe,
            solver_integrity_ok: true,
            portfolio_confidence: None,
        };
        let more_factors = TrustFactors {
            confirming_provers: base_count + extra,
            small_kernel_confirmations: 0,
            ..base_factors.clone()
        };
        let base_trust = compute_trust_level(&base_factors);
        let more_trust = compute_trust_level(&more_factors);
        prop_assert!(
            more_trust >= base_trust,
            "More confirming provers must not lower trust: {:?} < {:?}",
            more_trust, base_trust
        );
    }

    /// Dangerous axioms must never result in higher trust than safe axioms.
    #[test]
    fn prop_dangerous_axioms_cannot_raise_trust(
        confirming in 1u32..10,
        has_cert in proptest::bool::ANY
    ) {
        let safe_factors = TrustFactors {
            prover: ProverKind::Lean,
            confirming_provers: confirming,
            small_kernel_confirmations: 0,
            has_certificate: has_cert,
            certificate_verified: has_cert,
            worst_axiom_danger: DangerLevel::Safe,
            solver_integrity_ok: true,
            portfolio_confidence: None,
        };
        let dangerous_factors = TrustFactors {
            worst_axiom_danger: DangerLevel::Reject,
            ..safe_factors.clone()
        };
        let safe_trust = compute_trust_level(&safe_factors);
        let dangerous_trust = compute_trust_level(&dangerous_factors);

        prop_assert!(
            dangerous_trust <= safe_trust,
            "Dangerous axioms must not yield higher trust: {:?} > {:?}",
            dangerous_trust, safe_trust
        );
        prop_assert_eq!(
            dangerous_trust, TrustLevel::Level1,
            "Reject axioms must always yield Level1, got {:?}",
            dangerous_trust
        );
    }
}

// ---------------------------------------------------------------------------
// Property: DangerLevel ordering is total and transitive
// ---------------------------------------------------------------------------

proptest! {
    #[test]
    fn prop_danger_level_ordering_transitive(
        a_val in 0usize..4,
        b_val in 0usize..4,
        c_val in 0usize..4
    ) {
        let levels = [
            DangerLevel::Safe,
            DangerLevel::Noted,
            DangerLevel::Warning,
            DangerLevel::Reject,
        ];
        let (a, b, c) = (levels[a_val], levels[b_val], levels[c_val]);
        if a <= b && b <= c {
            prop_assert!(a <= c, "DangerLevel ordering must be transitive");
        }
    }
}

// ---------------------------------------------------------------------------
// Deterministic unit property tests (non-proptest)
// ---------------------------------------------------------------------------

/// ProverKind::all() must contain no duplicate variants.
#[test]
fn prop_prover_kind_all_no_duplicates() {
    let all = ProverKind::all();
    let mut seen = std::collections::HashSet::new();
    for kind in &all {
        let key = format!("{:?}", kind);
        assert!(
            seen.insert(key.clone()),
            "ProverKind::all() duplicate: {}",
            key
        );
    }
    // Verify count is consistent (the exact number is 49 per current implementation).
    assert_eq!(
        all.len(),
        seen.len(),
        "ProverKind::all() must have no duplicates: {} variants, {} unique",
        all.len(),
        seen.len()
    );
    // Must have at least 30 backends (as documented).
    assert!(
        all.len() >= 30,
        "ProverKind::all() must have at least 30 variants, got {}",
        all.len()
    );
}

/// DangerLevel::Reject must be the maximum, DangerLevel::Safe the minimum.
#[test]
fn prop_danger_level_extremes() {
    for level in [DangerLevel::Noted, DangerLevel::Warning, DangerLevel::Safe] {
        assert!(DangerLevel::Reject > level, "Reject must be > {:?}", level);
    }
    for level in [
        DangerLevel::Noted,
        DangerLevel::Warning,
        DangerLevel::Reject,
    ] {
        assert!(DangerLevel::Safe < level, "Safe must be < {:?}", level);
    }
}

proptest! {
    /// ProverKind list is stable: same index always returns same kind.
    #[test]
    fn prop_prover_kind_list_stable(idx in 0usize..49) {
        let all = ProverKind::all();
        let k1 = all[idx];
        let k2 = ProverKind::all()[idx];
        prop_assert_eq!(
            format!("{:?}", k1),
            format!("{:?}", k2),
            "ProverKind list must be stable across calls"
        );
    }
}
