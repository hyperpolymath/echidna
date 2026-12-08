// SPDX-License-Identifier: MPL-2.0
//! `POST /api/prove` runs through the dispatcher's integrity gate (owner
//! ruling 2026-12-07: route every bypass through the dispatcher).
//!
//! No real prover is needed: a fake `z3` that prints `unsat` is pinned into a
//! temporary manifest and put first on the server's PATH. The test then
//! changes the fake's bytes without changing what it prints. Only the gate can
//! tell the two runs apart, so a route that bypasses it answers `success: true`
//! both times.

use serde_json::{json, Value};
use std::os::unix::fs::PermissionsExt;
use std::time::Duration;

const CONTENT: &str = "(declare-const x Int)\n(assert (> x x))\n(check-sat)\n";

fn write_fake_z3(path: &std::path::Path, marker: &std::path::Path, variant: &str) {
    std::fs::write(
        path,
        format!(
            "#!/bin/sh\ncat > /dev/null\n# {variant}\necho ran > '{}'\necho unsat\n",
            marker.display()
        ),
    )
    .unwrap();
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755)).unwrap();
}

#[tokio::test]
async fn api_prove_needs_the_pinned_binary() {
    let dir = tempfile::tempdir().unwrap();
    let bin = dir.path().join("bin");
    std::fs::create_dir(&bin).unwrap();
    let z3 = bin.join("z3");
    let marker = dir.path().join("ran");
    write_fake_z3(&z3, &marker, "original");

    let manifest = dir.path().join("solver-manifest.toml");
    std::fs::write(
        &manifest,
        format!(
            "[solvers.z3]\nversion = \"test\"\nshake3_512 = \"PLACEHOLDER\"\npath = \"{}\"\n",
            z3.display()
        ),
    )
    .unwrap();
    let pin = tokio::process::Command::new(env!("CARGO_BIN_EXE_echidna"))
        .args(["integrity", "pin", "--manifest"])
        .arg(&manifest)
        .args(["--solver", "z3"])
        .output()
        .await
        .unwrap();
    assert!(
        pin.status.success(),
        "integrity pin failed: {}",
        String::from_utf8_lossy(&pin.stderr)
    );

    let socket = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let port = socket.local_addr().unwrap().port();
    drop(socket);
    let path = format!(
        "{}:{}",
        bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let mut server = tokio::process::Command::new(env!("CARGO_BIN_EXE_echidna"))
        .args(["server", "--host", "127.0.0.1", "--port", &port.to_string()])
        .env("ECHIDNA_SOLVER_MANIFEST", &manifest)
        .env("PATH", &path)
        .kill_on_drop(true)
        .spawn()
        .unwrap();
    let client = reqwest::Client::builder()
        .timeout(Duration::from_secs(30))
        .build()
        .unwrap();
    let base = format!("http://127.0.0.1:{port}");
    let mut ready = false;
    for _ in 0..200 {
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

    let prove = || async {
        client
            .post(format!("{base}/api/prove"))
            .json(&json!({ "prover": "Z3", "content": CONTENT }))
            .send()
            .await
            .unwrap()
            .json::<Value>()
            .await
            .unwrap()
    };

    // Pinned: the fake runs and the proof passes the trust pipeline.
    let pinned = prove().await;
    assert!(marker.exists(), "the pinned binary did not run: {pinned}");
    assert_eq!(pinned["success"], json!(true), "{pinned}");
    assert!(pinned["trust_level"].as_u64().unwrap_or(0) >= 2, "{pinned}");

    // Same output, different bytes: the gate fails, so the proof does not.
    write_fake_z3(&z3, &marker, "altered");
    let altered = prove().await;
    assert_eq!(altered["success"], json!(false), "{altered}");
    assert_eq!(altered["trust_level"], json!(1), "{altered}");
}
