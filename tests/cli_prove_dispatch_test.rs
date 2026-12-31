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

/// `cargo test` opts out of the sandbox for tests and benchmarks, and for nothing
/// else: the echidna that `cargo run` starts may be a server.
#[cfg(unix)]
#[test]
fn only_tests_and_benchmarks_opt_out_of_the_sandbox() {
    assert!(std::env::var_os("ECHIDNA_SANDBOX").is_some(), "this one");
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let settings = std::fs::read_to_string(root.join(".cargo/config.toml")).unwrap();
    let settings: toml::Table = settings.parse().unwrap();
    assert!(!settings.contains_key("env"), "holds for cargo run too");

    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir_all(dir.path().join("deps/debug")).unwrap();
    let says = |program: &str, variable: Option<&str>| {
        let program = dir.path().join(program);
        // By a child: a program that this process holds open for writing cannot be started.
        let made = Command::new("cp").arg("/bin/sh").arg(&program).status();
        assert!(made.unwrap().success());
        let mut command = Command::new(root.join("scripts/cargo-runner.sh"));
        command.env_remove("ECHIDNA_SANDBOX");
        command.envs(variable.map(|value| ("ECHIDNA_SANDBOX", value)));
        let command = command.arg(program);
        let out = command
            .args(["-c", "echo \"${ECHIDNA_SANDBOX-unset}\""])
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        stdout(&out).trim().to_string()
    };
    assert_eq!(says("echidna", None), "unset");
    // What `cargo run` starts, if the build directory is in one called `deps`.
    assert_eq!(says("deps/debug/echidna", None), "unset");
    assert_eq!(says("deps/a_test-0123", None), "none");
    for own in ["bwrap", ""] {
        assert_eq!(says("echidna", Some(own)), own);
        assert_eq!(says("deps/a_test-0123", Some(own)), own);
    }
}

/// Nobody gets an unprotected run without asking for one, and one that was asked
/// for says so in its result.
#[test]
fn a_prover_runs_unconfined_only_when_asked() {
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
    let prove = |sandbox: Option<&str>, path: &str, variable: &str| {
        let proof = file("p.smt2");
        let out = Command::new(env!("CARGO_BIN_EXE_echidna"))
            .env("ECHIDNA_SOLVER_MANIFEST", file("m.toml"))
            .env("PATH", path)
            .env("ECHIDNA_SANDBOX", variable)
            .args(["prove", "--prover", "z3", "--output", "json"])
            .args(sandbox.iter().flat_map(|mode| ["--sandbox", mode]))
            .arg("--executable")
            .args([file("z3"), proof])
            .output()
            .unwrap();
        assert!(!out.status.success(), "z3 is not pinned");
        let answer: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        let started = std::fs::remove_file(file("ran")).is_ok();
        (answer, started)
    };
    let nowhere = "/nonexistent";
    let missing = "install bubblewrap";
    for (sandbox, variable, why) in [
        // Nobody said anything.
        (None, "", missing),
        (Some("bwrap"), "", missing),
        // What is given on the command line beats an opt-out for the process.
        (Some("bwrap"), "none", missing),
        // The variable can confine every prover.
        (Some("none"), "bwrap", missing),
        // Not understood, so not taken for "none".
        (None, "yes", missing),
        (Some("podman"), "", "unknown sandbox mode: podman"),
    ] {
        let (answer, started) = prove(sandbox, nowhere, variable);
        let case = format!("{sandbox:?}, {variable:?}: {answer}");
        assert!(!started, "{case}");
        assert_eq!(answer["status"], "error", "{case}");
        assert!(answer["message"].as_str().unwrap().contains(why), "{case}");
    }
    for (sandbox, variable) in [(Some("none"), ""), (Some("none"), "none"), (None, "off")] {
        let (answer, started) = prove(sandbox, "/usr/bin:/bin", variable);
        assert!(started, "{sandbox:?}, {variable:?}: {answer}");
        assert_eq!(answer["trust"]["sandbox"], "none", "{answer}");
    }
}
