// SPDX-License-Identifier: MPL-2.0

//! End-to-end tests of `echidna prove --output json` (the
//! `echidna.prove.result/1` contract) against the real binary.
//!
//! The TypedWasm backend is pure Rust, so these runs need no external
//! prover. They run with no solver manifest, so nothing is pinned: a proof
//! the checker accepts is `unknown` at trust level 1, and a rejected one is
//! `failed`. The pinned `verified` run is in
//! `tests/cli_prove_dispatch_test.rs`. `error` is produced by a missing file
//! and by a file with no detectable backend. `timeout` and the
//! inconsistent-premises `unknown` need a backend that times out or reports
//! them; the golden tests in `src/rust/prove_contract.rs` and `echidna-core`
//! cover them.

use echidna_core::prove_result::{ProveResult, ProveStatus, SCHEMA};
use std::path::Path;
use std::process::{Command, Output};

const OK_TWASM: &str = "region Particles { x: f32; y: f32; mass: f64 } [1024]\n\
effect Particles { read; write }\n\
region.get Particles[0] .x\n\
linear.acquire Particles\n\
linear.release Particles\n";

const BAD_TWASM: &str = "region Foo { bar: i32 } [10]\nregion.get Foo[0] .nonexistent\n";

/// Run the echidna binary with `args` in `dir`, with no solver manifest.
fn echidna(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_echidna"))
        .current_dir(dir)
        .env_remove("ECHIDNA_SOLVER_MANIFEST")
        .args(args)
        .output()
        .expect("run echidna")
}

/// Assert the contract's stdout shape and return the parsed result.
fn contract_result(out: &Output) -> ProveResult {
    let stdout = String::from_utf8(out.stdout.clone()).expect("stdout is UTF-8");
    assert!(
        stdout.ends_with('\n'),
        "stdout must end with one newline: {stdout:?}"
    );
    assert_eq!(
        stdout.matches('\n').count(),
        1,
        "exactly one line: {stdout:?}"
    );
    // parse() also checks the line is byte-identical to its JCS form.
    let r = ProveResult::parse(&stdout).unwrap_or_else(|e| panic!("{e}: {stdout:?}"));
    assert_eq!(r.schema, SCHEMA);
    assert_eq!(r.echidna_version, env!("CARGO_PKG_VERSION"));
    r
}

/// A proof the TypedWasm checker accepts, with nothing pinned, is
/// `unknown` at trust level 1, says why, and exits 1.
#[test]
fn unpinned_proof_prints_one_canonical_unknown_object() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("ok.twasm"), OK_TWASM).unwrap();
    let out = echidna(
        dir.path(),
        &[
            "prove",
            "ok.twasm",
            "--prover",
            "typed-wasm",
            "--output",
            "json",
        ],
    );
    let r = contract_result(&out);
    assert_eq!(r.status, ProveStatus::Unknown);
    assert_eq!(r.prover, "TypedWasm");
    assert_eq!(r.goal, "ok.twasm");
    assert_eq!(r.trust.confidence, None);
    assert_eq!(r.trust.level, Some(1));
    assert!(r.message.contains("no solver manifest"), "{}", r.message);
    assert_eq!(out.status.code(), Some(1));
}

/// A proof the checker rejects is `failed` and exits 1.
#[test]
fn failed_run_is_reported_as_failed() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("bad.twasm"), BAD_TWASM).unwrap();
    let out = echidna(
        dir.path(),
        &[
            "prove",
            "bad.twasm",
            "--prover",
            "typed-wasm",
            "--output",
            "json",
        ],
    );
    let r = contract_result(&out);
    assert_eq!(r.status, ProveStatus::Failed);
    assert_eq!(r.trust.level, Some(1));
    assert_eq!(out.status.code(), Some(1));
}

/// A missing file is an `error` object, not a non-JSON message.
#[test]
fn missing_file_is_an_error_object() {
    let dir = tempfile::tempdir().unwrap();
    let out = echidna(
        dir.path(),
        &[
            "prove",
            "nope.twasm",
            "--prover",
            "typed-wasm",
            "--output",
            "json",
        ],
    );
    let r = contract_result(&out);
    assert_eq!(r.status, ProveStatus::Error);
    assert_eq!(r.trust.level, None);
    assert!(!r.message.is_empty());
    assert_eq!(out.status.code(), Some(1));
}

/// No detectable backend is an `error` object with an empty `prover`.
#[test]
fn undetectable_backend_is_an_error_object() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("x.unknownext"), "x").unwrap();
    let out = echidna(dir.path(), &["prove", "x.unknownext", "--output", "json"]);
    let r = contract_result(&out);
    assert_eq!(r.status, ProveStatus::Error);
    assert_eq!(r.trust.level, None);
    assert_eq!(r.prover, "");
    assert_eq!(out.status.code(), Some(1));
}

/// Without `--output json` the report is human text, not a contract object.
/// The run has no solver manifest (the temporary directory holds none), so
/// the dispatcher reports the proof unverified at Level 1 and says why
/// (owner ruling 2026-12-07; `tests/cli_prove_dispatch_test.rs` covers the
/// pinned run).
#[test]
fn human_output_stays_the_default() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("ok.twasm"), OK_TWASM).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_echidna"))
        .current_dir(dir.path())
        .env_remove("ECHIDNA_SOLVER_MANIFEST")
        .args(["prove", "ok.twasm", "--prover", "typed-wasm", "--no-color"])
        .output()
        .expect("run echidna");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("Trust: Level 1"), "{stdout}");
    assert!(stdout.contains("no solver manifest"), "{stdout}");
    assert!(ProveResult::parse(&stdout).is_err());
    assert_eq!(out.status.code(), Some(1));
}

/// `prove --help` advertises `--output`, which is how consumers detect it.
#[test]
fn help_advertises_the_output_flag() {
    let dir = tempfile::tempdir().unwrap();
    let out = echidna(dir.path(), &["prove", "--help"]);
    let help = String::from_utf8_lossy(&out.stdout);
    assert!(help.split_whitespace().any(|t| t == "--output"), "{help}");
}
