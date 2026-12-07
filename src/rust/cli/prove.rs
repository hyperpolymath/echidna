// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2025 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

//! `echidna` CLI: prove. Moved verbatim from main.rs (hotspot split).

use super::*;
use crate::output::OutputFormatter;
use anyhow::{Context, Result};
use echidna::{
    diagnostics::proof_failure::diagnose_from_outcome, dispatch::ProofSource, ProverKind,
};
use std::path::PathBuf;
use tracing::info;

/// Prove command implementation
#[allow(clippy::too_many_arguments)]
pub(crate) async fn prove_command(
    file: PathBuf,
    prover_kind: Option<ProverKind>,
    timeout: u64,
    neural: bool,
    executable: Option<PathBuf>,
    library: Vec<PathBuf>,
    diagnose: bool,
    project_root: Option<PathBuf>,
    sandbox: String,
    formatter: &OutputFormatter,
) -> Result<()> {
    info!("Starting proof for: {}", file.display());

    let kind = detect_prover(prover_kind, &file)?;
    // An empty executable lets the dispatcher run the pinned binary; a named
    // one runs, and counts as verified only when it matches the pin.
    let mut config = create_config(
        kind,
        timeout,
        neural,
        executable.clone(),
        library,
        project_root,
        &sandbox,
    )?;
    config.executable = executable.unwrap_or_default();

    let pb = create_progress_bar("Proving...");
    let result = cli_dispatcher(timeout)
        .verify_with_config(kind, ProofSource::File(&file), config)
        .await
        .context("Failed to verify proof")?;
    pb.finish_and_clear();

    let verified = report_dispatch(
        &result,
        &format!("Proof verified for {}", file.display()),
        &format!("Proof not verified for {}", file.display()),
        formatter,
    )?;
    if !verified {
        if diagnose {
            emit_outcome_diagnostic(kind, &result.outcome, formatter);
        }
        std::process::exit(1);
    }

    Ok(())
}

/// `echidna prove --output json`: print one `echidna.prove.result/1` object.
///
/// The check runs through the dispatcher, as `prove` does, so the solver
/// integrity gate and the trust level apply: a goal the prover proved that
/// falls below the minimum trust level is `unknown`, and `trust.level`
/// carries the level. Every failure, including a missing backend or
/// unreadable file, becomes an `error` result rather than a non-JSON
/// message. Exits 0 when the status is `verified` and 1 otherwise. With `--diagnose`, the diagnostic report for a
/// non-verified run goes to stderr.
#[allow(clippy::too_many_arguments)]
pub(crate) async fn prove_json_command(
    file: PathBuf,
    prover_kind: Option<ProverKind>,
    timeout: u64,
    neural: bool,
    executable: Option<PathBuf>,
    library: Vec<PathBuf>,
    diagnose: bool,
    project_root: Option<PathBuf>,
    sandbox: String,
) {
    use echidna::prove_contract::{self, ProveStatus};

    let goal = file.display().to_string();
    let start = std::time::Instant::now();
    let since =
        |start: std::time::Instant| u64::try_from(start.elapsed().as_millis()).unwrap_or(u64::MAX);

    let kind = match detect_prover(prover_kind, &file) {
        Ok(k) => k,
        Err(e) => {
            let r = prove_contract::result_from_error(prover_kind, &goal, &e, since(start));
            emit_prove_result(&r);
        },
    };
    let config = match create_config(
        kind,
        timeout,
        neural,
        executable.clone(),
        library,
        project_root,
        &sandbox,
    ) {
        Ok(mut config) => {
            // As for `prove`: empty runs the pinned binary; a named one runs
            // and counts only when it matches the pin.
            config.executable = executable.unwrap_or_default();
            config
        },
        Err(e) => {
            let r = prove_contract::result_from_error(Some(kind), &goal, &e, since(start));
            emit_prove_result(&r);
        },
    };

    let (result, outcome) =
        prove_contract::run_dispatched(&cli_dispatcher(timeout), kind, &file, config).await;
    if let (true, Some(outcome)) = (diagnose && result.status != ProveStatus::Verified, outcome) {
        eprintln!("--- Proof Failure Diagnostic ---");
        eprintln!("{}", diagnose_from_outcome(kind, &outcome).display());
    }
    emit_prove_result(&result);
}

/// Print `result` as its one JCS line on stdout and exit (0 iff verified).
///
/// If the value cannot be serialised (it never should), a minimal `error`
/// object is printed instead, so stdout always carries one contract object.
pub(crate) fn emit_prove_result(result: &echidna::prove_contract::ProveResult) -> ! {
    use echidna::prove_contract::{self, ProveStatus};
    let line = result.to_jcs().unwrap_or_else(|e| {
        let e = anyhow::anyhow!("could not serialise prove result: {e}");
        prove_contract::result_from_error(None, &result.goal, &e, 0)
            .to_jcs()
            .expect("an error result with no numbers out of range serialises")
    });
    println!("{line}");
    std::process::exit(if result.status == ProveStatus::Verified {
        0
    } else {
        1
    });
}

/// Display the structured diagnostic report for a dispatch outcome.
pub(crate) fn emit_outcome_diagnostic(
    kind: ProverKind,
    outcome: &echidna::provers::ProverOutcome,
    formatter: &OutputFormatter,
) {
    let report = diagnose_from_outcome(kind, outcome);
    let _ = formatter.info("\n--- Proof Failure Diagnostic ---");
    let _ = formatter.info(&report.display());
}
