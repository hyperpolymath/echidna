// SPDX-License-Identifier: MPL-2.0

//! `echidna prove`, `echidna prove --output json` and `echidna verify` go
//! through the dispatcher and its solver-integrity gate (owner rulings
//! 2026-12-07: route the CLI through the dispatcher; a proof below the
//! minimum trust level is `unknown` in the JSON contract, with
//! `trust.level`). The TypedWasm backend runs in echidna's
//! own process, so it is gated on the manifest's `echidna` entry and the
//! test needs no external prover.

use echidna_core::prove_result::{ProveResult, ProveStatus};
use std::path::Path;
use std::process::{Command, Output};

const OK_TWASM: &str = "region Particles { x: f32; y: f32; mass: f64 } [1024]\n\
effect Particles { read; write }\n\
region.get Particles[0] .x\n\
linear.acquire Particles\n\
linear.release Particles\n";

/// Run the echidna binary with `args`, reading the manifest at `manifest`.
fn echidna(manifest: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_echidna"))
        .env("ECHIDNA_SOLVER_MANIFEST", manifest)
        .args(args)
        .output()
        .expect("run echidna")
}

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// Run `prove --output json` and parse the one contract object.
fn prove_json(manifest: &Path, proof: &str) -> (ProveResult, Option<i32>) {
    let out = echidna(
        manifest,
        &["prove", proof, "--prover", "typed-wasm", "--output", "json"],
    );
    let r = ProveResult::parse(&stdout(&out)).unwrap_or_else(|e| panic!("{e}: {}", stdout(&out)));
    (r, out.status.code())
}

#[test]
fn cli_prove_and_verify_need_the_pinned_binary() {
    let dir = tempfile::tempdir().unwrap();
    let proof = dir.path().join("ok.twasm");
    std::fs::write(&proof, OK_TWASM).unwrap();
    let proof = proof.to_str().unwrap();
    let manifest = dir.path().join("solver-manifest.toml");
    std::fs::write(
        &manifest,
        "[solvers.echidna]\nversion = \"test\"\n\
         shake3_512 = \"PLACEHOLDER_COMPUTE_ON_FIRST_RUN\"\npath = \"/app/bin/echidna\"\n",
    )
    .unwrap();

    // Unpinned: the backend proves it, but the result is not verified, and
    // the output says why.
    for cmd in ["prove", "verify"] {
        let out = echidna(&manifest, &[cmd, proof]);
        assert_eq!(out.status.code(), Some(1), "{cmd}: {}", stdout(&out));
        assert!(stdout(&out).contains("Level 1"), "{cmd}: {}", stdout(&out));
        assert!(
            stdout(&out).contains("solver integrity not verified"),
            "{cmd}: {}",
            stdout(&out)
        );
    }
    let (r, code) = prove_json(&manifest, proof);
    assert_eq!(r.status, ProveStatus::Unknown, "{r:?}");
    assert_eq!(r.trust.level, Some(1), "{r:?}");
    assert!(r.message.contains("solver integrity not verified"), "{r:?}");
    assert_eq!(code, Some(1));

    // Pinned: verified above Level 1.
    let pin = Command::new(env!("CARGO_BIN_EXE_echidna"))
        .args(["integrity", "pin", "--manifest"])
        .arg(&manifest)
        .args(["--solver", "echidna"])
        .output()
        .unwrap();
    assert!(pin.status.success(), "{}", stdout(&pin));
    for cmd in ["prove", "verify"] {
        let out = echidna(&manifest, &[cmd, proof]);
        assert_eq!(out.status.code(), Some(0), "{cmd}: {}", stdout(&out));
        assert!(stdout(&out).contains("Level 2"), "{cmd}: {}", stdout(&out));
    }
    let (r, code) = prove_json(&manifest, proof);
    assert_eq!(r.status, ProveStatus::Verified, "{r:?}");
    assert_eq!(r.trust.level, Some(2), "{r:?}");
    assert_eq!(code, Some(0));
}

/// A caller who asks for a sandbox does not get an unprotected run instead.
#[test]
fn a_sandbox_that_cannot_be_had_is_refused() {
    let dir = tempfile::tempdir().unwrap();
    let file = |name: &str| dir.path().join(name);
    std::fs::write(file("p.smt2"), "(assert false)\n(check-sat)\n").unwrap();
    std::fs::write(file("m.toml"), "").unwrap();
    // Stands for Z3 and leaves a mark when it is started.
    let fake = format!(
        "#!/bin/sh\necho > '{}'\necho unsat\n",
        file("ran").display()
    );
    std::fs::write(file("z3"), fake).unwrap();
    let made = Command::new("chmod").arg("755").arg(file("z3")).status();
    assert!(made.unwrap().success());
    // The PATH decides whether bubblewrap is found.
    let prove = |sandbox: &str, path: &std::path::Path, forced: &str| {
        let proof = file("p.smt2");
        let out = Command::new(env!("CARGO_BIN_EXE_echidna"))
            .env("ECHIDNA_SOLVER_MANIFEST", file("m.toml"))
            .env("PATH", path)
            .env("ECHIDNA_SANDBOX", forced)
            .args([
                "prove",
                "--prover",
                "z3",
                "--sandbox",
                sandbox,
                "--executable",
            ])
            .args([file("z3"), proof])
            .output()
            .unwrap();
        (String::from_utf8(out.stderr).unwrap(), out.status.code())
    };
    let nowhere = std::path::Path::new("/nonexistent");
    for (sandbox, forced, why) in [
        ("bwrap", "", "bubblewrap (bwrap) is not installed"),
        ("none", "bwrap", "bubblewrap (bwrap) is not installed"),
        // Not understood, so not taken for "none".
        ("none", "yes", "bubblewrap (bwrap) is not installed"),
        ("podman", "", "unknown sandbox mode: podman"),
    ] {
        let (stderr, code) = prove(sandbox, nowhere, forced);
        assert_eq!(code, Some(1), "{sandbox}, {forced}: {stderr}");
        assert!(stderr.contains(why), "{sandbox}, {forced}: {stderr}");
        assert!(!file("ran").exists(), "{sandbox}, {forced}: it was started");
    }
    let usual = std::path::PathBuf::from("/usr/bin:/bin");
    prove("none", &usual, "");
    assert!(file("ran").exists(), "the fake prover works");
}
