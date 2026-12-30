// SPDX-License-Identifier: MPL-2.0
//! What the running server says of a proof is what the prover said.
#![cfg(unix)]

use serde_json::{json, Value};
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::time::Duration;

struct Server {
    process: Child,
    base: String,
    client: reqwest::Client,
}

impl Server {
    /// A server that finds a `coqc` which accepts every file but one that says
    /// `1 = 2`.
    async fn start() -> Self {
        let bin = Path::new(env!("CARGO_TARGET_TMPDIR")).join("rest-verdicts");
        std::fs::create_dir_all(&bin).unwrap();
        let coqc = bin.join("coqc");
        let script = "#!/bin/sh\nfor last; do :; done\n! grep -q '1 = 2' \"$last\"\n";
        std::fs::write(&coqc, script).unwrap();
        std::fs::set_permissions(&coqc, std::fs::Permissions::from_mode(0o755)).unwrap();
        let socket = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let address = socket.local_addr().unwrap().to_string();
        drop(socket);
        let path = std::env::var("PATH").unwrap_or_default();
        let process = Command::new(env!("CARGO_BIN_EXE_echidna-rest"))
            .env("ECHIDNA_REST_ADDR", &address)
            .env("ECHIDNA_SANDBOX", "none")
            .env("PATH", format!("{}:{path}", bin.display()))
            .stdout(Stdio::null())
            .spawn()
            .unwrap();
        let server = Self {
            process,
            base: format!("http://{address}"),
            client: reqwest::Client::builder().no_proxy().build().unwrap(),
        };
        for _ in 0..300 {
            let health = server.client.get(format!("{}/health", server.base));
            if health.send().await.is_ok() {
                return server;
            }
            tokio::time::sleep(Duration::from_millis(50)).await;
        }
        panic!("the server never answered");
    }

    async fn submit(&self, prover: &str, goal: &str) -> (u16, Value) {
        let request = self.client.post(format!("{}/api/v1/proofs", self.base));
        let proof = json!({ "prover": prover, "goal": goal });
        let answer = request.json(&proof).send().await.unwrap();
        let status = answer.status().as_u16();
        (status, answer.json().await.unwrap_or(Value::Null))
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
    }
}

#[tokio::test]
async fn only_what_the_prover_accepts_is_a_success() {
    let server = Server::start().await;
    for (statement, status) in [("1 = 1", "success"), ("1 = 2", "failed")] {
        let goal = format!("Theorem t : {statement}. Proof. reflexivity. Qed.");
        let (code, proof) = server.submit("coq", &goal).await;
        assert_eq!((code, &proof["status"]), (201, &json!(status)), "{proof}");
        // The session keeps it, with the reason.
        let id = proof["id"].as_str().unwrap();
        let kept = server
            .client
            .get(format!("{}/api/v1/proofs/{id}", server.base));
        let kept: Value = kept.send().await.unwrap().json().await.unwrap();
        assert_eq!(kept["status"], status);
        assert_eq!(
            kept["error_message"].is_string(),
            status == "failed",
            "{kept}"
        );
    }
}

#[tokio::test]
async fn a_text_that_states_nothing_is_refused() {
    let server = Server::start().await;
    for prover in ["vampire", "e_prover", "metamath", "spass", "hol4", "acl2"] {
        let (code, answer) = server.submit(prover, "nonsense").await;
        assert!(
            code == 400 || (code == 201 && answer["status"] != "success"),
            "{prover}: {code} {answer}"
        );
    }
}
