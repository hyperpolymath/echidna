// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

//! `echidna integrity`: pin solver binary hashes into the manifest, and
//! check the installed binaries against it.

use super::IntegrityOp;
use anyhow::{Context, Result};
use echidna::integrity::solver_integrity::{
    apply_pins, default_manifest_path, IntegrityChecker, IntegrityStatus, PinOutcome,
};
use std::path::PathBuf;

/// Integrity command.
///
/// # Errors
///
/// `pin` fails when the manifest cannot be read, parsed or written, when a
/// named solver is not in the manifest or its binary or a listed component
/// is not found, when a file cannot be read, or when a real hash differs
/// from the binary and `--force` was not given. It writes nothing in any
/// of these cases. `check` fails when the manifest cannot be read or when
/// any entry is `Tampered`.
pub(crate) async fn integrity_command(op: IntegrityOp) -> Result<()> {
    match op {
        IntegrityOp::Pin {
            manifest,
            solver,
            force,
            dry_run,
        } => pin(
            manifest.unwrap_or_else(default_manifest_path),
            &solver,
            force,
            dry_run,
        ),
        IntegrityOp::Check { manifest } => {
            check(manifest.unwrap_or_else(default_manifest_path)).await
        },
    }
}

fn pin(path: PathBuf, solver: &[String], force: bool, dry_run: bool) -> Result<()> {
    let checker = IntegrityChecker::from_manifest_file(&path)?;
    let outcomes = checker.pin_entries(solver, force)?;

    let mut pins = std::collections::BTreeMap::new();
    let mut failures = Vec::new();
    for (name, outcome) in &outcomes {
        match outcome {
            PinOutcome::Pinned { hash, path } => {
                println!("{name}: pinned {} ({})", short(hash), path.display());
            },
            PinOutcome::Unchanged { path } => {
                println!("{name}: unchanged ({})", path.display());
            },
            PinOutcome::Repinned { old, hash, path } => {
                println!(
                    "{name}: REPINNED {} -> {} ({}, --force)",
                    short(old),
                    short(hash),
                    path.display()
                );
            },
            PinOutcome::Refused {
                old,
                computed,
                path,
            } => {
                println!(
                    "{name}: REFUSED: manifest {} but binary {} ({})",
                    short(old),
                    short(computed),
                    path.display()
                );
                failures.push(format!(
                    "{name}: the binary differs from its pinned hash (possible tampering); \
                     re-pin with --force only if the change is expected"
                ));
            },
            PinOutcome::NotFound => {
                println!("{name}: not found, left as is");
                if solver.contains(name) {
                    failures.push(format!("{name}: no binary found"));
                }
            },
            PinOutcome::ComponentNotFound { path, component } => {
                println!(
                    "{name}: component {} not found (binary {}), left as is",
                    component.display(),
                    path.display()
                );
                if solver.contains(name) {
                    failures.push(format!(
                        "{name}: component {} not found",
                        component.display()
                    ));
                }
            },
            PinOutcome::Unreadable { path, error } => {
                println!("{name}: UNREADABLE ({}): {error}", path.display());
                failures.push(format!("{name}: a file to hash cannot be read"));
            },
        }
        if let Some(hash) = outcome.new_hash() {
            pins.insert(name.clone(), hash.to_string());
        }
    }

    if !failures.is_empty() {
        anyhow::bail!(
            "integrity pin wrote nothing to {}:\n  {}",
            path.display(),
            failures.join("\n  ")
        );
    }
    if pins.is_empty() {
        println!("nothing to pin in {}", path.display());
        return Ok(());
    }
    if dry_run {
        println!(
            "dry run: {} hash(es) not written to {}",
            pins.len(),
            path.display()
        );
        return Ok(());
    }
    let text = std::fs::read_to_string(&path)
        .with_context(|| format!("Failed to read solver manifest: {}", path.display()))?;
    let updated = apply_pins(&text, &pins)?;
    std::fs::write(&path, updated)
        .with_context(|| format!("Failed to write solver manifest: {}", path.display()))?;
    println!("wrote {} hash(es) to {}", pins.len(), path.display());
    Ok(())
}

async fn check(path: PathBuf) -> Result<()> {
    let checker = IntegrityChecker::from_manifest_file(&path)?;
    let mut reports = checker.verify_all().await?;
    reports.sort_by(|a, b| a.name.cmp(&b.name));
    let mut tampered = Vec::new();
    for r in &reports {
        let at = r
            .actual_path
            .as_ref()
            .map(|p| format!(" ({})", p.display()))
            .unwrap_or_default();
        println!("{}: {:?}{at}", r.name, r.status);
        if r.status == IntegrityStatus::Tampered {
            tampered.push(r.name.clone());
        }
    }
    if !tampered.is_empty() {
        anyhow::bail!("tampered solver binaries: {}", tampered.join(", "));
    }
    Ok(())
}

fn short(hash: &str) -> &str {
    hash.get(..16).unwrap_or(hash)
}
