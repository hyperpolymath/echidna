// SPDX-License-Identifier: MPL-2.0

//! The interactive REPL goes through the dispatcher for its verdict (owner
//! ruling 2026-12-07, route the CLI through the dispatcher). Closing the
//! goals in the REPL is the backend's answer only; `:verify` runs the proof
//! through the dispatcher and its solver-integrity gate and reports the
//! trust level. The TypedWasm backend runs in echidna's own process, so it
//! is gated on the manifest's `echidna` entry and the test needs no
//! external prover. The REPL reads piped stdin line by line.

mod common;

use std::io::Write;
use std::path::Path;
use std::process::{Command, Output, Stdio};

const OK_TWASM: &str = "region Particles { x: f32; y: f32; mass: f64 } [1024]\n\
effect Particles { read; write }\n\
region.get Particles[0] .x\n\
linear.acquire Particles\n\
linear.release Particles\n";

/// Run the REPL of `prover`, reading the manifest at `manifest`, on `input`.
fn repl(manifest: &Path, prover: &str, proof: Option<&Path>, input: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_echidna"))
        .env("ECHIDNA_SOLVER_MANIFEST", manifest)
        .env("NO_COLOR", "1")
        .args(["interactive", "--prover", prover])
        .args(proof)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start the REPL");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    child.wait_with_output().expect("run the REPL")
}

fn repl_verify(manifest: &Path, proof: &Path) -> Output {
    repl(manifest, "typed-wasm", Some(proof), ":verify\n:quit\n")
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

/// The place of `needle` in `text` after `from`.
fn after(text: &str, from: usize, needle: &str) -> usize {
    let found = text[from..].find(needle);
    from + found.unwrap_or_else(|| panic!("no `{needle}` after {}", &text[from..])) + needle.len()
}

/// A mistake is answered and does not end the session, each answer comes in
/// the order of its command, and the end of the input ends the session.
#[test]
fn a_session_survives_mistakes_and_ends_with_its_input() {
    let dir = tempfile::tempdir().unwrap();
    let file = |name: &str| dir.path().join(name);
    std::fs::write(file("m.toml"), "").unwrap();
    std::fs::write(file("ok.twasm"), OK_TWASM).unwrap();
    std::fs::write(file("bad"), "region P { x: f32 } [4]\nregion.get P[0] .y\n").unwrap();
    let input = format!(
        ":goals\n\n:\n:bogus\n:load {0}/missing\n:load {0}/ok.twasm\n:state\nsimplify\n\
         :load {0}/bad\n:goals\n:load\n",
        dir.path().display()
    );
    let out = repl(&file("m.toml"), "typed-wasm", None, &input);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    let mut at = after(&stdout, 0, "Type a tactic directly");
    for answer in [
        "No proof loaded",
        "Type :help",
        "ok.twasm",
        "Goals: 9",
        "✗ Tactic failed",
        "Loaded",
        "Field 'y' exists in region 'P'",
        "Goodbye!",
    ] {
        at = after(&stdout, at, answer);
    }
    let mut at = 0;
    for complaint in [
        "Unknown command: bogus",
        "Failed to parse file",
        "Usage: :load",
    ] {
        at = after(&stderr, at, complaint);
    }
}

/// `:verify` checks the file that was loaded last, whatever was done to the
/// one before it, and an exported proof is as good as its file.
#[test]
fn verify_checks_the_proof_that_is_loaded_now() {
    require_prover!(echidna::provers::ProverKind::Z3);
    let dir = tempfile::tempdir().unwrap();
    let file = |name: &str| dir.path().join(name);
    let manifest = file("solver-manifest.toml");
    let z3 = which::which("z3").unwrap();
    std::fs::write(
        &manifest,
        format!(
            "[solvers.z3]\nversion = \"test\"\nshake3_512 = \"PLACEHOLDER\"\npath = \"{}\"\n",
            z3.display()
        ),
    )
    .unwrap();
    let pin = Command::new(env!("CARGO_BIN_EXE_echidna"))
        .args(["integrity", "pin", "--manifest"])
        .arg(&manifest)
        .output()
        .unwrap();
    assert!(pin.status.success(), "{}", text(&pin.stderr));
    for (name, formula) in [
        ("first", "(and true false)"),
        ("proved", "false"),
        ("not", "true"),
    ] {
        let script = format!("(set-logic QF_LIA)\n(assert {formula})\n(check-sat)\n");
        std::fs::write(file(name), script).unwrap();
    }
    let input = format!(
        ":load {0}/first\nsimplify\n:verify\n:load {0}/proved\n:verify\n:load {0}/not\n:verify\n",
        dir.path().display()
    );
    let out = repl(&manifest, "z3", None, &input);
    let stdout = text(&out.stdout);
    let mut at = 0;
    for answer in [
        "✓ Tactic succeeded",
        "Checked: the exported proof\n✓ Proof verified",
        &format!("Checked: {}\n✓ Proof verified", file("proved").display()),
        &format!("Checked: {}\n✗ Proof not verified", file("not").display()),
    ] {
        at = after(&stdout, at, answer);
    }
}
