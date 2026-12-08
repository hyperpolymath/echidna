// SPDX-License-Identifier: MPL-2.0

//! The interactive REPL goes through the dispatcher for its verdict (owner
//! ruling 2026-12-07, route the CLI through the dispatcher). Closing the
//! goals in the REPL is the backend's answer only; `:verify` runs the proof
//! through the dispatcher and its solver-integrity gate and reports the
//! trust level. The TypedWasm backend runs in echidna's own process, so it
//! is gated on the manifest's `echidna` entry and the test needs no
//! external prover. The REPL reads piped stdin line by line.

use std::io::Write;
use std::path::Path;
use std::process::{Command, Output, Stdio};

const OK_TWASM: &str = "region Particles { x: f32; y: f32; mass: f64 } [1024]\n\
effect Particles { read; write }\n\
region.get Particles[0] .x\n\
linear.acquire Particles\n\
linear.release Particles\n";

/// Run the REPL on `proof`, reading the manifest at `manifest`, and feed
/// it `:verify` then `:quit`.
fn repl_verify(manifest: &Path, proof: &Path) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_echidna"))
        .env("ECHIDNA_SOLVER_MANIFEST", manifest)
        .env("NO_COLOR", "1")
        .args(["interactive", "--prover", "typed-wasm"])
        .arg(proof)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start the REPL");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b":verify\n:quit\n")
        .unwrap();
    child.wait_with_output().expect("run the REPL")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
fn repl_verify_needs_the_pinned_binary() {
    let dir = tempfile::tempdir().unwrap();
    let proof = dir.path().join("ok.twasm");
    std::fs::write(&proof, OK_TWASM).unwrap();
    let manifest = dir.path().join("solver-manifest.toml");
    std::fs::write(
        &manifest,
        "[solvers.echidna]\nversion = \"test\"\n\
         shake3_512 = \"PLACEHOLDER_COMPUTE_ON_FIRST_RUN\"\npath = \"/app/bin/echidna\"\n",
    )
    .unwrap();

    // Unpinned: the REPL warns on start, and `:verify` does not count the
    // proof, says why, and reports Level 1.
    let out = repl_verify(&manifest, &proof);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(stderr.contains("Solver integrity not verified"), "{stderr}");
    assert!(stdout.contains("✗ Proof not verified"), "{stdout}");
    assert!(stdout.contains("Trust: Level 1"), "{stdout}");
    assert!(stdout.contains("solver integrity not verified"), "{stdout}");

    // Pinned: no warning, and `:verify` counts the proof at Level 2.
    let pin = Command::new(env!("CARGO_BIN_EXE_echidna"))
        .args(["integrity", "pin", "--manifest"])
        .arg(&manifest)
        .args(["--solver", "echidna"])
        .output()
        .unwrap();
    assert!(pin.status.success(), "{}", text(&pin.stdout));
    let out = repl_verify(&manifest, &proof);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(
        !stderr.contains("Solver integrity not verified"),
        "{stderr}"
    );
    assert!(stdout.contains("✓ Proof verified"), "{stdout}");
    assert!(stdout.contains("Trust: Level 2"), "{stdout}");
}
