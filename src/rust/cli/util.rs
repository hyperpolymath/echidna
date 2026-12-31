// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2025 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

//! `echidna` CLI: util. Moved verbatim from main.rs (hotspot split).

use anyhow::Result;
use echidna::{ProverConfig, ProverKind};
use indicatif::{ProgressBar, ProgressStyle};
use std::io::IsTerminal;
use std::path::PathBuf;

/// Initialize tracing/logging; logs go to stderr when `to_stderr` is set.
pub(crate) fn init_tracing(verbose: bool, to_stderr: bool) {
    use tracing_subscriber::filter::EnvFilter;
    use tracing_subscriber::{fmt, prelude::*};

    let filter = if verbose {
        EnvFilter::new("echidna=debug,info")
    } else {
        EnvFilter::new("echidna=info,warn")
    };

    let registry = tracing_subscriber::registry().with(filter);
    // Colours are for a terminal; a file or a screen reader gets the text alone.
    let plain = std::env::var_os("NO_COLOR").is_some_and(|set| !set.is_empty());
    if to_stderr {
        let ansi = !plain && std::io::stderr().is_terminal();
        let layer = fmt::layer().with_ansi(ansi).with_writer(std::io::stderr);
        registry.with(layer).init();
    } else {
        let ansi = !plain && std::io::stdout().is_terminal();
        registry.with(fmt::layer().with_ansi(ansi)).init();
    }
}

/// The dispatcher the CLI proves through, with the solver manifest at
/// `default_manifest_path()` (`$ECHIDNA_SOLVER_MANIFEST`) when it can be
/// read. Without one no binary is pinned, so every result is unverified
/// (Level 1); a note on stderr says so.
pub(crate) fn cli_dispatcher(timeout: u64) -> echidna::dispatch::ProverDispatcher {
    use echidna::dispatch::{DispatchConfig, ProverDispatcher};
    use echidna::integrity::solver_integrity::{default_manifest_path, IntegrityChecker};

    let dispatcher = ProverDispatcher::with_config(DispatchConfig {
        timeout,
        ..DispatchConfig::default()
    });
    let manifest = default_manifest_path();
    match IntegrityChecker::from_manifest_file(&manifest) {
        Ok(checker) => dispatcher.with_integrity_checker(checker),
        Err(e) => {
            eprintln!(
                "note: no solver manifest ({e:#}); results are unverified (Level 1). \
                 Set ECHIDNA_SOLVER_MANIFEST and pin it with `echidna integrity pin`."
            );
            dispatcher
        },
    }
}

/// Print a dispatch result in human form: the verdict, the trust level and
/// the dispatcher's message, which says why when the binary is not
/// verified. Returns whether the proof counts as verified.
pub(crate) fn report_dispatch(
    result: &echidna::dispatch::DispatchResult,
    ok: &str,
    failed: &str,
    formatter: &crate::output::OutputFormatter,
) -> Result<bool> {
    if result.verified {
        formatter.success(&format!("✓ {ok}"))?;
    } else {
        // The reason goes on the error line too, so a run whose stderr is
        // all that is kept (a missing file, a failed gate) still says why.
        formatter.error(&format!("✗ {failed}: {}", result.message))?;
    }
    formatter.info(&format!("Trust: {}", result.trust_level))?;
    if result.sandbox == Some(echidna::provers::SandboxMode::None) {
        formatter.info("Sandbox: none, the prover ran with your rights")?;
    }
    formatter.info(&result.message)?;
    Ok(result.verified)
}

/// The prover configuration for a dispatched CLI run, as [`create_config`]
/// builds it, except the executable: empty unless the caller named one.
/// Empty lets the dispatcher run the pinned binary; a named one runs, and
/// counts as verified only when it matches the pin.
pub(crate) fn dispatch_config(
    kind: ProverKind,
    timeout: u64,
    neural: bool,
    executable: Option<PathBuf>,
    library: Vec<PathBuf>,
    project_root: Option<PathBuf>,
    sandbox: Option<&str>,
) -> Result<ProverConfig> {
    let mut config = create_config(
        kind,
        timeout,
        neural,
        executable.clone(),
        library,
        project_root,
        sandbox,
    )?;
    config.executable = executable.unwrap_or_default();
    Ok(config)
}

/// What a dispatched CLI run prints: the progress text, and the verdict
/// lines for a verified and an unverified proof.
pub(crate) struct RunLabels<'a> {
    pub(crate) progress: &'a str,
    pub(crate) ok: &'a str,
    pub(crate) failed: &'a str,
}

/// Dispatch `file`, print the result in human form, and exit 1 when the
/// proof is not verified (after the diagnostic, with `diagnose`).
pub(crate) async fn dispatch_and_report(
    kind: ProverKind,
    file: &std::path::Path,
    timeout: u64,
    config: ProverConfig,
    labels: RunLabels<'_>,
    diagnose: bool,
    formatter: &crate::output::OutputFormatter,
) -> Result<()> {
    use anyhow::Context;
    let pb = create_progress_bar(labels.progress);
    let result = cli_dispatcher(timeout)
        .verify_with_config(kind, echidna::dispatch::ProofSource::File(file), config)
        .await
        .context("Failed to verify proof")?;
    pb.finish_and_clear();
    if !report_dispatch(&result, labels.ok, labels.failed, formatter)? {
        if diagnose {
            super::emit_outcome_diagnostic(kind, &result.outcome, formatter);
        }
        std::process::exit(1);
    }
    Ok(())
}

/// Detect prover from file extension or use specified prover
pub(crate) fn detect_prover(
    prover_kind: Option<ProverKind>,
    file: &std::path::Path,
) -> Result<ProverKind> {
    if let Some(kind) = prover_kind {
        return Ok(kind);
    }

    echidna::provers::ProverFactory::detect_from_file(file).ok_or_else(|| {
        anyhow::anyhow!(
            "Could not detect prover from file extension: {}. Please specify with --prover",
            file.display()
        )
    })
}

/// Create prover configuration
pub(crate) fn create_config(
    kind: ProverKind,
    timeout: u64,
    neural: bool,
    executable: Option<PathBuf>,
    library: Vec<PathBuf>,
    project_root: Option<PathBuf>,
    sandbox: Option<&str>,
) -> Result<ProverConfig> {
    let sandbox_mode = match sandbox {
        Some(mode) => mode.parse().map_err(|e: String| anyhow::anyhow!(e))?,
        None => echidna::provers::SandboxMode::default(),
    };

    let config = ProverConfig {
        timeout,
        neural_enabled: neural,
        executable: executable.unwrap_or_else(|| get_default_executable(kind)),
        library_paths: if library.is_empty() {
            ProverConfig::default().library_paths
        } else {
            library
        },
        project_root,
        sandbox: sandbox_mode,
        ..ProverConfig::default()
    };

    Ok(config)
}

/// Get default executable path for a prover
pub(crate) fn get_default_executable(kind: ProverKind) -> PathBuf {
    match kind {
        ProverKind::Agda => PathBuf::from("agda"),
        ProverKind::Coq => PathBuf::from("coqtop"),
        ProverKind::Lean => PathBuf::from("lean"),
        ProverKind::Isabelle => PathBuf::from("isabelle"),
        ProverKind::Z3 => PathBuf::from("z3"),
        ProverKind::CVC5 => PathBuf::from("cvc5"),
        ProverKind::Metamath => PathBuf::from("metamath"),
        ProverKind::HOLLight => PathBuf::from("ocaml"),
        ProverKind::Mizar => PathBuf::from("verifier"),
        ProverKind::PVS => PathBuf::from("pvs"),
        ProverKind::ACL2 => PathBuf::from("acl2"),
        ProverKind::HOL4 => PathBuf::from("hol"),
        ProverKind::Idris2 => PathBuf::from("idris2"),
        ProverKind::Vampire => PathBuf::from("vampire"),
        ProverKind::EProver => PathBuf::from("eprover"),
        ProverKind::SPASS => PathBuf::from("SPASS"),
        ProverKind::AltErgo => PathBuf::from("alt-ergo"),
        ProverKind::FStar => PathBuf::from("fstar.exe"),
        ProverKind::Dafny => PathBuf::from("dafny"),
        ProverKind::Why3 => PathBuf::from("why3"),
        ProverKind::TLAPS => PathBuf::from("tlapm"),
        ProverKind::Twelf => PathBuf::from("twelf-server"),
        ProverKind::Nuprl => PathBuf::from("nuprl"),
        ProverKind::Minlog => PathBuf::from("minlog"),
        ProverKind::Imandra => PathBuf::from("imandra"),
        ProverKind::GLPK => PathBuf::from("glpsol"),
        ProverKind::SCIP => PathBuf::from("scip"),
        ProverKind::MiniZinc => PathBuf::from("minizinc"),
        ProverKind::Chuffed => PathBuf::from("fzn-chuffed"),
        ProverKind::ORTools => PathBuf::from("ortools_solve"),
        ProverKind::TypedWasm => PathBuf::from("idris2"),
        ProverKind::SPIN => PathBuf::from("spin"),
        ProverKind::CBMC => PathBuf::from("cbmc"),
        ProverKind::CaDiCaL => PathBuf::from("cadical"),
        ProverKind::Kissat => PathBuf::from("kissat"),
        ProverKind::MiniSat => PathBuf::from("minisat"),
        ProverKind::NuSMV => PathBuf::from("nuXmv"),
        ProverKind::TLC => PathBuf::from("tlc2.TLC"),
        ProverKind::Alloy => PathBuf::from("alloy"),
        ProverKind::Prism => PathBuf::from("prism"),
        ProverKind::UPPAAL => PathBuf::from("verifyta"),
        ProverKind::FramaC => PathBuf::from("frama-c"),
        ProverKind::SeaHorn => PathBuf::from("seahorn"),
        ProverKind::Viper => PathBuf::from("viper"),
        ProverKind::Tamarin => PathBuf::from("tamarin-prover"),
        ProverKind::ProVerif => PathBuf::from("proverif"),
        ProverKind::KeY => PathBuf::from("key"),
        ProverKind::DReal => PathBuf::from("dreal"),
        ProverKind::ABC => PathBuf::from("abc"),
        // HP ecosystem: route through the TypeLL kernel CLI, with two named
        // exceptions (katagoria, tropical-type-check). Mirrors provers/mod.rs
        // default_executable() — source of truth is that function.
        kind if kind.is_hp_ecosystem() => PathBuf::from(kind.default_executable()),
        _ => PathBuf::from(kind.default_executable()),
    }
}

/// Create a progress bar with standard styling
pub(crate) fn create_progress_bar(message: &str) -> ProgressBar {
    let pb = ProgressBar::new_spinner();
    pb.set_style(
        ProgressStyle::default_spinner()
            .template("{spinner:.green} {msg}")
            .expect("Failed to set progress bar template"),
    );
    pb.set_message(message.to_string());
    pb.enable_steady_tick(std::time::Duration::from_millis(100));
    pb
}
