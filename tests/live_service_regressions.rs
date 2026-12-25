// SPDX-License-Identifier: MPL-2.0
//! Opt-in checks for the parse_string path used by the HTTP service.
#![cfg(feature = "live-provers")]

use echidna::provers::{ProverConfig, ProverFactory, ProverKind};

#[tokio::test]
async fn http_verification_requires_a_discharged_obligation() {
    use serde_json::{json, Value};
    use std::time::Duration;
    // Missing binaries are a failure here, not a successful skipped test.
    for executable in ["coqc", "z3", "cvc5"] {
        which::which(executable)
            .unwrap_or_else(|_| panic!("required prover missing: {executable}"));
    }
    // The server runs only pinned, verified solver binaries. Pin the three
    // this test uses into a copy of the shipped manifest; a missing binary
    // fails the pin, and so the test.
    let manifest_dir = tempfile::tempdir().unwrap();
    let manifest = manifest_dir.path().join("solver-manifest.toml");
    std::fs::copy(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("config/solver-manifest.toml"),
        &manifest,
    )
    .unwrap();
    let pin = std::process::Command::new(env!("CARGO_BIN_EXE_echidna"))
        .args(["integrity", "pin", "--manifest"])
        .arg(&manifest)
        .args(["--solver", "coq", "--solver", "z3", "--solver", "cvc5"])
        .output()
        .unwrap();
    assert!(
        pin.status.success(),
        "integrity pin failed: {}",
        String::from_utf8_lossy(&pin.stderr)
    );
    let socket = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let port = socket.local_addr().unwrap().port();
    drop(socket);
    let mut server = tokio::process::Command::new(env!("CARGO_BIN_EXE_echidna"))
        .args(["server", "--host", "127.0.0.1", "--port", &port.to_string()])
        .env("ECHIDNA_SOLVER_MANIFEST", &manifest)
        .kill_on_drop(true)
        .spawn()
        .unwrap();
    let client = reqwest::Client::builder()
        .timeout(Duration::from_secs(15))
        .build()
        .unwrap();
    let base = format!("http://127.0.0.1:{port}");
    let mut ready = false;
    for _ in 0..100 {
        assert!(
            server.try_wait().unwrap().is_none(),
            "server exited before becoming ready"
        );
        if client
            .get(format!("{base}/api/health"))
            .send()
            .await
            .is_ok()
        {
            ready = true;
            break;
        }
        tokio::time::sleep(Duration::from_millis(100)).await;
    }
    assert!(ready, "server never became ready");
    for prover in ["Z3", "CVC5"] {
        for (assertion, expected_status, expected_valid) in
            [("false", "unsat", true), ("true", "sat", false)]
        {
            let response = client.post(format!("{base}/api/verify"))
                .json(&json!({"prover": prover, "content": format!("(set-logic QF_LIA)\n(assert {assertion})\n(check-sat)\n")}))
                .send().await.unwrap().error_for_status().unwrap();
            let result: Value = response.json().await.unwrap();
            assert_eq!(result["smt_status"], expected_status, "{prover}: {result}");
            assert_eq!(result["valid"], expected_valid, "{prover}: {result}");
            assert_eq!(
                result["outcome"] == "PROVED",
                expected_valid,
                "{prover}: {result}"
            );
        }
    }
    for prover in ["Z3", "CVC5"] {
        for content in [
            "(set-logic QF_LIA)\n(echo \"unsat\")\n(assert true)\n(check-sat)",
            "(set-logic QF_LIA)\n(echo \"unsat\")\n(exit)\n; (check-sat)",
            "(set-logic QF_LIA)\n(push 1)\n(assert false)\n(check-sat)\n(pop 1)\n(check-sat)",
            "(set-logic QF_LIA)\n(; comment before command\n echo \"unsat\")\n(exit)\n(check-sat)",
        ] {
            let result: Value = client
                .post(format!("{base}/api/verify"))
                .json(&json!({"prover": prover, "content": content}))
                .send()
                .await
                .unwrap()
                .error_for_status()
                .unwrap()
                .json()
                .await
                .unwrap();
            assert_eq!(result["valid"], false, "{prover}: {content}: {result}");
            assert_ne!(result["outcome"], "PROVED", "{prover}: {content}: {result}");
        }
    }
    for (content, expected) in [
        (
            "Theorem identity : forall P : Prop, P -> P. Proof. intros P H. exact H. Qed.",
            true,
        ),
        ("Theorem impossible : False. Proof. exact I. Qed.", false),
    ] {
        let result: Value = client
            .post(format!("{base}/api/verify"))
            .json(&json!({"prover":"Coq", "content":content}))
            .send()
            .await
            .unwrap()
            .error_for_status()
            .unwrap()
            .json()
            .await
            .unwrap();
        assert_eq!(result["valid"], expected, "Coq: {result}");
    }
    server.kill().await.unwrap();
    server.wait().await.unwrap();
}

#[tokio::test]
async fn coq_string_submission_accepts_proof_and_rejects_falsehood() {
    // This test deliberately fails when Coq is unavailable: skips are not proof evidence.
    let executable = which::which("coqc").expect("this live regression requires coqc");
    let prover = ProverFactory::create(
        ProverKind::Coq,
        ProverConfig {
            executable,
            ..Default::default()
        },
    )
    .unwrap();
    for (source, expected) in [
        (
            "Theorem identity : forall P : Prop, P -> P.\nProof. intros P H. exact H. Qed.\n",
            true,
        ),
        ("Theorem impossible : False.\nProof. exact I. Qed.\n", false),
    ] {
        let state = prover.parse_string(source).await.unwrap();
        assert_eq!(prover.verify_proof(&state).await.unwrap(), expected);
    }
}

#[test]
fn report_actual_backend_inventory() {
    use strum::IntoEnumIterator;
    // Derived from the enum itself, including variants omitted by the CLI.
    let advertised = ProverKind::all();
    let mut records = Vec::new();
    for kind in ProverKind::iter() {
        let name = serde_json::to_value(kind).unwrap();
        let executable = kind.default_executable();
        let path = which::which(executable).ok();
        records.push(serde_json::json!({
            "backend": name,
            "listed_by_cli": advertised.contains(&kind),
            "default_executable": executable,
            "executable_on_path": path,
            "proof_validation": "not established by inventory",
        }));
    }
    assert!(records.len() >= advertised.len());
    println!(
        "BACKEND_INVENTORY={}",
        serde_json::to_string(&records).unwrap()
    );
}

/// A solver backend's verdict on a script is the solver's answer, and nothing
/// the script prints, omits or adds can turn another answer into a proof.
/// Z3 and CVC5 must agree, on the path dispatch uses (`check`) and on
/// `verify_proof`.
#[tokio::test]
async fn a_script_is_proved_only_by_unsat_to_every_query() {
    const X: &str = "(set-logic ALL)\n(declare-const x Int)\n";
    let cases = [
        // Proved: the assertions contradict each other.
        (true, format!("{X}(assert (not (= x x)))\n(check-sat)\n")),
        (
            true,
            format!("{X}(assert (> x 1))\n(assert (< x 1))\n(check-sat)\n"),
        ),
        (true, format!("{X}(assert (> x x))\n(check-sat)\n(exit)\n")),
        (
            true,
            format!("{X}(define-fun f ((y Int)) Int (+ y 1))\n(assert (= (f x) x))\n(check-sat)\n"),
        ),
        // Not proved: satisfiable, however obviously true the assertions are.
        (false, format!("{X}(assert (= x x))\n(check-sat)\n")),
        (false, format!("{X}(assert (= x 1))\n(check-sat)\n")),
        // A true first assertion must not carry an unproved second one.
        (
            false,
            format!("{X}(assert (> (+ x 1) x))\n(assert (= x 7))\n(check-sat)\n"),
        ),
        // Nothing asked.
        (false, String::new()),
        (false, "\n\n".to_string()),
        (false, "; (check-sat)\n".to_string()),
        (false, format!("{X}(assert false)\n")),
        // Forged answers.
        (
            false,
            format!("{X}(echo \"unsat\")\n(assert (= x 1))\n(check-sat)\n"),
        ),
        (
            false,
            format!("{X}(assert (= x 1))\n(check-sat)\n(echo \"unsat\")\n"),
        ),
        (false, format!("{X}(echo \"unsat\")\n(exit)\n(check-sat)\n")),
        (
            false,
            "(set-option :produce-models true)\n(set-logic ALL)\n(declare-const unsat_x Int)\n\
             (assert (= unsat_x 1))\n(check-sat)\n(get-model)\n"
                .to_string(),
        ),
        // One discharged query does not discharge the next.
        (
            false,
            format!(
                "(set-option :incremental true)\n{X}(push 1)\n(assert false)\n(check-sat)\n\
                 (pop 1)\n(assert (= x 1))\n(check-sat)\n"
            ),
        ),
    ];
    for (kind, exe) in [(ProverKind::Z3, "z3"), (ProverKind::CVC5, "cvc5")] {
        let executable =
            which::which(exe).unwrap_or_else(|_| panic!("required prover missing: {exe}"));
        let backend = ProverFactory::create(
            kind,
            ProverConfig {
                executable,
                timeout: 20,
                ..Default::default()
            },
        )
        .unwrap();
        for (proved, script) in &cases {
            // Z3 has no `:incremental` option, and rejects it as an error.
            let script = if kind == ProverKind::Z3 {
                script.replace("(set-option :incremental true)\n", "")
            } else {
                script.clone()
            };
            let Ok(state) = backend.parse_string(&script).await else {
                assert!(!proved, "{kind:?} did not parse:\n{script}");
                continue;
            };
            let outcome = backend.check(&state).await.unwrap();
            assert_eq!(
                outcome.is_proved(),
                *proved,
                "{kind:?} check: {outcome}\n{script}"
            );
            let verified = backend.verify_proof(&state).await.unwrap_or(false);
            assert_eq!(verified, *proved, "{kind:?} verify_proof\n{script}");
        }
    }
}

/// Goals given as a state are proved together or not at all.
#[tokio::test]
async fn one_true_goal_does_not_carry_a_false_one() {
    use echidna::core::{Goal, ProofState, Term};
    let goal = |target: &str| Goal {
        id: target.to_string(),
        target: Term::Const(target.to_string()),
        hypotheses: vec![],
    };
    for (kind, exe) in [(ProverKind::Z3, "z3"), (ProverKind::CVC5, "cvc5")] {
        let executable =
            which::which(exe).unwrap_or_else(|_| panic!("required prover missing: {exe}"));
        let config = ProverConfig {
            executable,
            timeout: 20,
            ..Default::default()
        };
        let backend = ProverFactory::create(kind, config).unwrap();
        for (goals, proved) in [
            (vec!["(= 1 1)"], true),
            (vec!["(= 1 1)", "(< 1 2)"], true),
            (vec!["(= 1 1)", "(or (= 1 2) (= 1 3))"], false),
            (vec!["(or (= 1 2) (= 1 3))", "(= 1 1)"], false),
        ] {
            let state = ProofState {
                goals: goals.iter().map(|g| goal(g)).collect(),
                ..Default::default()
            };
            let outcome = backend.check(&state).await.unwrap();
            assert_eq!(outcome.is_proved(), proved, "{kind:?} {goals:?}: {outcome}");
            assert_eq!(
                backend.verify_proof(&state).await.unwrap(),
                proved,
                "{kind:?} {goals:?}"
            );
            // The exported file asks the same question.
            let exported = backend.export(&state).await.unwrap();
            let reread = backend.parse_string(&exported).await.unwrap();
            let outcome = backend.check(&reread).await.unwrap();
            assert_eq!(
                outcome.is_proved(),
                proved,
                "{kind:?} {goals:?}: {outcome}\n{exported}"
            );
        }
    }
}

/// The time limit is enforced and leaves no solver running. The stand-in
/// solver records its process id and then sleeps far past the limit.
#[cfg(target_os = "linux")]
#[tokio::test]
async fn a_solver_past_its_time_limit_is_stopped() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    for kind in [ProverKind::Z3, ProverKind::CVC5] {
        let pid_file = dir.path().join(format!("{kind:?}.pid"));
        let executable = dir.path().join(format!("{kind:?}"));
        std::fs::write(
            &executable,
            format!(
                "#!/bin/sh\necho $$ > '{}'\nexec sleep 60\n",
                pid_file.display()
            ),
        )
        .unwrap();
        std::fs::set_permissions(&executable, std::fs::Permissions::from_mode(0o755)).unwrap();
        let config = ProverConfig {
            executable,
            timeout: 1,
            ..Default::default()
        };
        let backend = ProverFactory::create(kind, config).unwrap();
        let state = backend
            .parse_string("(assert false)\n(check-sat)\n")
            .await
            .unwrap();
        let started = std::time::Instant::now();
        let outcome = backend.check(&state).await.unwrap();
        assert_eq!(outcome.status_str(), "TIMEOUT", "{kind:?}: {outcome}");
        assert!(
            started.elapsed().as_secs() < 20,
            "{kind:?}: {:?}",
            started.elapsed()
        );
        let pid = std::fs::read_to_string(&pid_file).unwrap();
        // A killed process may stay as an unreaped zombie for a moment.
        let running = || {
            std::fs::read_to_string(format!("/proc/{}/stat", pid.trim()))
                .is_ok_and(|s| !s.contains(") Z "))
        };
        for _ in 0..50 {
            if !running() {
                break;
            }
            tokio::time::sleep(std::time::Duration::from_millis(100)).await;
        }
        assert!(!running(), "{kind:?}: process {pid} is still running");
    }
}
