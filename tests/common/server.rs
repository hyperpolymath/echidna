// SPDX-License-Identifier: MPL-2.0
//! The real program in a place of its own, for tests and benchmarks that try it
//! from outside. No prover is needed: stand-ins are pinned.
//! Taken in with `#[path]`, as not every user needs all of it.
#![allow(dead_code)]

use serde_json::Value;
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

pub const ECHIDNA: &str = env!("CARGO_BIN_EXE_echidna");

/// A directory with a pinned `z3`, `lean` and `coqc` in `bin`, and an empty `tmp`.
pub struct Place(tempfile::TempDir);

impl Place {
    pub fn new() -> Self {
        let place = Self(tempfile::tempdir().unwrap());
        for dir in ["bin", "tmp"] {
            std::fs::create_dir(place.path(dir)).unwrap();
        }
        let mut manifest = String::new();
        for (name, program, script) in [
            ("z3", "z3", "cat > /dev/null\necho unsat"),
            ("lean4", "lean", "exit 0"),
            ("coq", "coqc", "exit 0"),
        ] {
            let path = place.path("bin").join(program);
            std::fs::write(&path, format!("#!/bin/sh\n{script}\n")).unwrap();
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
            manifest += &format!(
                "[solvers.{name}]\nversion = \"test\"\nshake3_512 = \"PLACEHOLDER\"\npath = \"{}\"\n",
                path.display()
            );
        }
        std::fs::write(place.path("manifest.toml"), manifest).unwrap();
        let pinned = place.run(&[
            "integrity",
            "pin",
            "--solver",
            "z3",
            "--solver",
            "lean4",
            "--solver",
            "coq",
        ]);
        assert!(pinned.status.success(), "{}", said(&pinned));
        place
    }

    pub fn path(&self, name: &str) -> PathBuf {
        self.0.path().join(name)
    }

    pub fn file(&self, name: &str, text: &str) -> String {
        std::fs::write(self.path(name), text).unwrap();
        self.path(name).display().to_string()
    }

    pub fn command(&self, args: &[&str]) -> Command {
        let mut command = Command::new(ECHIDNA);
        let path = std::env::var("PATH").unwrap_or_default();
        command
            .args(args)
            .env("ECHIDNA_SOLVER_MANIFEST", self.path("manifest.toml"))
            .env("PATH", format!("{}:{path}", self.path("bin").display()))
            .env("TMPDIR", self.path("tmp"))
            .env_remove("NO_PROXY")
            .env_remove("no_proxy");
        command
    }

    pub fn run(&self, args: &[&str]) -> Output {
        self.command(args).output().unwrap()
    }
}

/// Everything a run printed.
pub fn said(output: &Output) -> String {
    let text = [&*output.stdout, &*output.stderr].concat();
    String::from_utf8(text).unwrap()
}

/// `echidna server` on a free port, its log in a file.
pub struct Server {
    pub process: std::process::Child,
    pub base: String,
    pub client: reqwest::Client,
    /// From its launch to its first answer.
    pub startup: Duration,
}

impl Server {
    pub async fn start(place: &Place, settings: &[(&str, &str)]) -> Self {
        let socket = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let port = socket.local_addr().unwrap().port().to_string();
        drop(socket);
        let log = std::fs::File::create(place.path("log")).unwrap();
        let launch = Instant::now();
        let process = place
            .command(&["server", "--host", "127.0.0.1", "--port", &port])
            .envs(settings.iter().copied())
            .stdout(log.try_clone().unwrap())
            .stderr(log)
            .stdin(Stdio::null())
            .spawn()
            .unwrap();
        let client = reqwest::Client::builder()
            .no_proxy()
            .timeout(Duration::from_secs(60))
            .build()
            .unwrap();
        let mut server = Self {
            process,
            base: format!("http://127.0.0.1:{port}"),
            client,
            startup: Duration::ZERO,
        };
        for _ in 0..4_000 {
            let health = server.client.get(format!("{}/api/health", server.base));
            if health.send().await.is_ok() {
                server.startup = launch.elapsed();
                return server;
            }
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        panic!("the server never answered");
    }

    /// A figure of `/proc/<pid>/status`, in kB.
    pub fn memory(&self, figure: &str) -> u64 {
        let status = format!("/proc/{}/status", self.process.id());
        let status = std::fs::read_to_string(status).unwrap();
        let line = status.lines().find(|line| line.starts_with(figure));
        let value = line.unwrap().split_whitespace().nth(1);
        value.unwrap().parse().unwrap()
    }

    pub async fn ask(&self, method: &str, path: &str, body: Option<&Value>) -> (u16, Value) {
        let method = method.parse().unwrap();
        let mut request = self.client.request(method, format!("{}{path}", self.base));
        if let Some(body) = body {
            request = request.json(body);
        }
        let answer = request.send().await.unwrap();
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
