// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2025 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

//! `echidna` CLI: verify. Moved verbatim from main.rs (hotspot split).

use super::*;
use crate::output::OutputFormatter;
use anyhow::{Context, Result};
use echidna::{dispatch::ProofSource, ProverKind};
use std::path::PathBuf;
use tracing::info;

/// Verify command implementation
pub(crate) async fn verify_command(
    file: PathBuf,
    prover_kind: Option<ProverKind>,
    timeout: u64,
    executable: Option<PathBuf>,
    library: Vec<PathBuf>,
    diagnose: bool,
    formatter: &OutputFormatter,
) -> Result<()> {
    info!("Verifying proof: {}", file.display());

    let kind = detect_prover(prover_kind, &file)?;
    // An empty executable lets the dispatcher run the pinned binary; a named
    // one runs, and counts as verified only when it matches the pin.
    let mut config = create_config(
        kind,
        timeout,
        true,
        executable.clone(),
        library,
        None,
        "none",
    )?;
    config.executable = executable.unwrap_or_default();

    let pb = create_progress_bar("Verifying proof...");
    let result = cli_dispatcher(timeout)
        .verify_with_config(kind, ProofSource::File(&file), config)
        .await
        .context("Failed to verify proof")?;
    pb.finish_and_clear();

    let verified = report_dispatch(
        &result,
        &format!("Proof is valid: {}", file.display()),
        &format!("Proof is not verified: {}", file.display()),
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
