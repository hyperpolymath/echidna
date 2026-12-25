// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! Shared helpers for the connection-method prover family
//! (MleanCoP / ileanCoP / nanoCoP).
//!
//! These three Prolog-based backends share TPTP-shaped input,
//! SZS-marker output, and the same SWI-Prolog spawn pattern.  This
//! module factors out the common pieces so each backend file is a
//! thin wrapper.

#![allow(dead_code)]

use super::{tptp_output, verdict, ProverConfig};
use crate::core::ProofState;
use anyhow::Result;
use tokio::process::Command;

/// Convert a `ProofState` into a TPTP fof-formatted input.
///
/// Same shape as `metitarski::to_tptp` but factored here so the
/// connection-method trio share a single serialiser.
pub(crate) fn to_tptp(state: &ProofState) -> String {
    let mut tptp = String::new();
    for (i, axiom) in state.context.axioms.iter().enumerate() {
        tptp.push_str(&format!("fof(axiom_{}, axiom, {}).\n", i, axiom));
    }
    for (i, def) in state.context.definitions.iter().enumerate() {
        tptp.push_str(&format!("fof(definition_{}, axiom, {}).\n", i, def));
    }
    if let Some(goal) = state.goals.first() {
        tptp.push_str(&format!("fof(conjecture, conjecture, {}).\n", goal.target));
    }
    tptp
}

/// Verdict of a leanCoP-family run.
///
/// The SZS status decides when there is one. Otherwise the verdict is a line
/// `<file> is a Theorem` or `<file> is a Non-Theorem`, which is what
/// `leancop_main.pl` of leanCoP 2.1 prints, or a line that is exactly
/// `Matrix proof found` or `Proof found`.
///
/// Returns `Ok(true)` for theorem-status outputs, `Ok(false)` for
/// counter-satisfiable / refuted, and `Err` for inconclusive
/// (`GaveUp`, timeout, parse error).
pub(crate) fn parse_szs_or_native(output: &str) -> Result<bool> {
    if output.to_ascii_lowercase().contains("szs status gave") {
        return Err(anyhow::anyhow!(
            "Connection-method prover gave up: {}",
            verdict::excerpt(output)
        ));
    }
    let native: Vec<bool> = output.lines().filter_map(native_verdict).collect();
    if !native.is_empty() {
        return Ok(native.iter().all(|proved| *proved)
            && (!output.contains("SZS status ") || tptp_output::parse_szs_status(output)?));
    }
    tptp_output::parse_szs_refutation("Connection-method prover", output)
}

/// The verdict a single line states in the family's own words, if any.
fn native_verdict(line: &str) -> Option<bool> {
    let line = line.trim();
    if line.ends_with(" is a Theorem") {
        return Some(true);
    }
    if line.ends_with(" is a Non-Theorem") {
        return Some(false);
    }
    match line.trim_end_matches('.').to_ascii_lowercase().as_str() {
        "matrix proof found" | "proof found" => Some(true),
        "no proof" | "no proof found" | "not a theorem" => Some(false),
        _ => None,
    }
}

/// Prove the whole obligation with a leanCoP-family prover that reads one TPTP
/// problem from standard input.
pub(crate) async fn verify(
    prover: &str,
    config: &ProverConfig,
    state: &ProofState,
) -> Result<bool> {
    // The original source is preferred: `to_tptp` rebuilds the problem from a
    // line-based reading that loses anything it did not recognise.
    let problems = tptp_output::problems(prover, state, "tptp_source", |goal| Ok(to_tptp(goal)))?;
    tptp_output::prove_each(
        prover,
        &problems,
        config.timeout + 5,
        || Command::new(&config.executable),
        parse_szs_or_native,
    )
    .await
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::{Goal, Term};

    #[test]
    fn test_to_tptp_emits_axioms_and_conjecture() {
        let mut state = ProofState::default();
        state.context.axioms.push("p | ~ p".to_string());
        state.goals.push(Goal {
            id: "g0".to_string(),
            target: Term::Const("p".to_string()),
            hypotheses: vec![],
        });
        let tptp = to_tptp(&state);
        assert!(tptp.contains("fof(axiom_0, axiom, p | ~ p)."));
        assert!(tptp.contains("fof(conjecture, conjecture, p)."));
    }

    #[test]
    fn test_parse_szs_theorem() {
        let r = parse_szs_or_native("% SZS status Theorem\n").expect("expected Ok");
        assert!(r);
    }

    #[test]
    fn test_parse_szs_countersatisfiable() {
        let r = parse_szs_or_native("% SZS status CounterSatisfiable\n").expect("expected Ok");
        assert!(!r);
    }

    #[test]
    fn test_parse_szs_gaveup_is_err() {
        assert!(parse_szs_or_native("% SZS status GaveUp\n").is_err());
    }

    #[test]
    fn test_parse_native_proof_found() {
        let r = parse_szs_or_native("Matrix proof found").expect("expected Ok");
        assert!(r);
    }

    #[test]
    fn test_parse_native_no_proof() {
        let r = parse_szs_or_native("No proof.\n").expect("expected Ok");
        assert!(!r);
    }

    /// `<file> is a Theorem` is what `leancop_main.pl` of leanCoP 2.1 prints.
    #[test]
    fn verdict_line_decides() {
        for (output, want) in [
            ("t.p is a Theorem\nStart of proof for t.p", Some(true)),
            ("t.p is a Non-Theorem", Some(false)),
            ("% SZS status Theorem for t.p", Some(true)),
            ("no matrix proof found", None),
            ("No proof found.", Some(false)),
            ("fof(proof_found, axiom, p).", None),
            ("Timeout", None),
            (
                "t.p is a Theorem\n% SZS status CounterSatisfiable",
                Some(false),
            ),
        ] {
            assert_eq!(parse_szs_or_native(output).ok(), want, "{output}");
        }
    }
}
