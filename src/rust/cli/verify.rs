// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2025 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

//! `echidna` CLI: verify. Moved verbatim from main.rs (hotspot split).

use super::*;
use crate::output::OutputFormatter;
use anyhow::Result;
use echidna::ProverKind;
use std::path::PathBuf;
use tracing::info;

/// Verify command implementation
#[allow(clippy::too_many_arguments)]
pub(crate) async fn verify_command(
    file: PathBuf,
    prover_kind: Option<ProverKind>,
    timeout: u64,
    executable: Option<PathBuf>,
    library: Vec<PathBuf>,
    prover_args: Vec<String>,
    diagnose: bool,
    formatter: &OutputFormatter,
) -> Result<()> {
    info!("Verifying proof: {}", file.display());

    let kind = detect_prover(prover_kind, &file)?;
    let mut config = dispatch_config(kind, timeout, true, executable, library, None, "none")?;
    config.args = prover_args;
    let labels = RunLabels {
        progress: "Verifying proof...",
        ok: &format!("Proof is valid: {}", file.display()),
        failed: &format!("Proof is not verified: {}", file.display()),
    };
    dispatch_and_report(kind, &file, timeout, config, labels, diagnose, formatter).await
}
