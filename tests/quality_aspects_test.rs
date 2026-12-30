// SPDX-License-Identifier: MPL-2.0
//! Aspects of the testing taxonomy (standards, Part II) that no other test covers:
//! functionality, interoperability, observability, privacy, reproducibility,
//! usability and versability. Each is tried on the real program, from outside.
//!
//! No prover is needed: a `z3` that says `unsat` to everything is pinned, and a
//! `lean` and a `coqc` that find no fault.
#![cfg(target_os = "linux")]

use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::Duration;

const ECHIDNA: &str = env!("CARGO_BIN_EXE_echidna");
const ROOT: &str = env!("CARGO_MANIFEST_DIR");

fn read(path: &str) -> String {
    std::fs::read_to_string(Path::new(ROOT).join(path)).unwrap()
}

/// A directory with a pinned `z3`, `lean` and `coqc` in `bin`, and an empty `tmp`.
struct Place(tempfile::TempDir);

impl Place {
    fn new() -> Self {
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

    fn path(&self, name: &str) -> PathBuf {
        self.0.path().join(name)
    }

    fn file(&self, name: &str, text: &str) -> String {
        std::fs::write(self.path(name), text).unwrap();
        self.path(name).display().to_string()
    }

    fn command(&self, args: &[&str]) -> Command {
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

    fn run(&self, args: &[&str]) -> Output {
        self.command(args).output().unwrap()
    }
}

/// Everything a run printed.
fn said(output: &Output) -> String {
    let text = [&*output.stdout, &*output.stderr].concat();
    String::from_utf8(text).unwrap()
}

/// `echidna server` on a free port, its log in a file.
struct Server {
    process: std::process::Child,
    base: String,
    client: reqwest::Client,
}

impl Server {
    async fn start(place: &Place, settings: &[(&str, &str)]) -> Self {
        let socket = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let port = socket.local_addr().unwrap().port().to_string();
        drop(socket);
        let log = std::fs::File::create(place.path("log")).unwrap();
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
        let server = Self {
            process,
            base: format!("http://127.0.0.1:{port}"),
            client,
        };
        for _ in 0..200 {
            let health = server.client.get(format!("{}/api/health", server.base));
            if health.send().await.is_ok() {
                return server;
            }
            tokio::time::sleep(Duration::from_millis(100)).await;
        }
        panic!("the server never answered");
    }

    async fn ask(&self, method: &str, path: &str, body: Option<&Value>) -> (u16, Value) {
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

// ─── FUN: functionality ─────────────────────────────────────────────────────

const API: &str = "site/docs/api/core.adoc";

/// `GET /api/x` for every route that `text` names as one.
fn routes_in(text: &str) -> BTreeSet<String> {
    let words: Vec<&str> = text
        .split(|c: char| c.is_whitespace() || "`+,".contains(c))
        .filter(|word| !word.is_empty())
        .collect();
    words
        .windows(2)
        .filter(|pair| ["GET", "POST"].contains(&pair[0]) && pair[1].starts_with('/'))
        .map(|pair| format!("{} {}", pair[0], pair[1].split('?').next().unwrap()))
        .collect()
}

#[test]
fn every_route_is_documented_and_every_documented_route_is_there() {
    let source = read("src/rust/server/mod.rs");
    let served: BTreeSet<String> = source
        .lines()
        .filter_map(|line| line.trim().strip_prefix(".route(\""))
        .map(|line| {
            let (path, rest) = line.split_once("\", ").unwrap();
            let method = rest.split('(').next().unwrap().to_uppercase();
            format!("{method} {path}")
        })
        .collect();
    assert!(served.len() > 10, "{served:?}");
    assert_eq!(routes_in(&read(API)), served);
}

/// The JSON examples of the section under `title`.
fn examples(title: &str) -> Vec<Value> {
    let page = read(API);
    let section = page
        .split("\n==== ")
        .find(|section| section.starts_with(title))
        .unwrap_or_else(|| panic!("no section {title}"));
    let mut parts = section.split("\n[source,json]\n----\n");
    parts.next();
    parts
        .map(|part| serde_json::from_str(part.split("\n----").next().unwrap()).unwrap())
        .collect()
}

/// The names and the types of what is in an object, and in the first element of
/// an array.
fn shape(value: &Value) -> Value {
    match value {
        Value::Object(fields) => fields.iter().map(|(k, v)| (k.clone(), shape(v))).collect(),
        Value::Array(items) => items.iter().take(1).map(shape).collect(),
        Value::String(_) => json!("string"),
        Value::Number(_) => json!("number"),
        Value::Bool(_) => json!("boolean"),
        Value::Null => json!("null"),
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn the_documented_requests_get_the_documented_answers() {
    let place = Place::new();
    let server = Server::start(&place, &[]).await;
    let one = |title: &str| examples(title).remove(0);

    let (status, health) = server.ask("GET", "/api/health", None).await;
    assert_eq!((status, &health), (200, &one("Health")));
    let (_, provers) = server.ask("GET", "/api/provers", None).await;
    assert_eq!(shape(&provers), shape(&one("List provers")));

    // The answers of a proof hold in full, not only in their form.
    let [query, answer, other, other_answer] = &examples("Verify a proof or SMT script")[..] else {
        panic!("two requests with their answers");
    };
    for (query, answer) in [(query, answer), (other, other_answer)] {
        let mut answer = answer.clone();
        answer["sandbox"] = json!(sandbox());
        let (status, said) = server.ask("POST", "/api/verify", Some(query)).await;
        assert_eq!((status, said), (200, answer), "{query}");
    }

    let (_, raw) = server.ask("POST", "/api/verify_raw", Some(query)).await;
    assert_eq!(shape(&raw), shape(&one("Verify with raw prover output")));

    for (title, path) in [
        ("Prove a goal", "/api/prove"),
        ("Suggest tactics", "/api/suggest"),
        ("Create a session", "/api/session/create"),
    ] {
        let [request, answer] = &examples(title)[..] else {
            panic!("{title}: a request and its answer");
        };
        let (status, said) = server.ask("POST", path, Some(request)).await;
        assert_eq!(status, 200, "{title}: {said}");
        assert_eq!(shape(&said), shape(answer), "{title}: {said}");
    }
    let [request, answer] = &examples("Suggest tactics")[..] else {
        panic!("a request and its answer");
    };
    let (_, said) = server.ask("POST", "/api/suggest", Some(request)).await;
    assert_eq!(&said, answer, "not only in its form");
    let (status, _) = server.ask("GET", "/api/search", None).await;
    assert_eq!(status, 400, "a search needs `q`");
}

/// How provers are confined here, for this process and those it starts.
fn sandbox() -> &'static str {
    match std::env::var("ECHIDNA_SANDBOX").as_deref() {
        Ok("none" | "off") => "none",
        _ => "bwrap",
    }
}

// ─── IOP: interoperability ──────────────────────────────────────────────────

/// A program that is not echidna, and not in Rust, reads the result and writes it
/// again byte for byte. So it is JSON, and in the canonical form.
#[test]
fn another_program_reads_the_result_as_it_was_meant() {
    let place = Place::new();
    let proof = place.file("p.smt2", "(assert false)\n(check-sat)\n");
    let result = place.run(&["prove", &proof, "--prover", "z3", "--output", "json"]);
    let mut jq = Command::new("jq")
        .args(["--compact-output", "--sort-keys", "."])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("this test needs jq");
    std::io::Write::write_all(&mut jq.stdin.take().unwrap(), &result.stdout).unwrap();
    let again = jq.wait_with_output().unwrap();
    assert!(again.status.success());
    assert_eq!(
        String::from_utf8(again.stdout).unwrap(),
        String::from_utf8(result.stdout.clone()).unwrap()
    );

    // And it has the fields of the contract, no more and no less.
    let result: Value = serde_json::from_slice(&result.stdout).unwrap();
    let contract = read("docs/PROVE-RESULT-CONTRACT.adoc");
    let documented: BTreeSet<&str> = contract
        .lines()
        .filter_map(|line| line.strip_prefix("| `")?.split_once("` | "))
        .filter(|(_, rest)| {
            ["string", "integer", "number", "array"]
                .iter()
                .any(|t| rest.starts_with(t))
        })
        .map(|(name, _)| name)
        .collect();
    let mut fields = BTreeSet::new();
    for (name, value) in result.as_object().unwrap() {
        match value.as_object() {
            Some(inner) => fields.extend(inner.keys().map(|key| format!("{name}.{key}"))),
            None => drop(fields.insert(name.clone())),
        }
    }
    let fields: BTreeSet<&str> = fields.iter().map(String::as_str).collect();
    assert_eq!(documented, fields);
}

// ─── OBS: observability ─────────────────────────────────────────────────────

/// From outside one can see that a prover worked, that it stopped working, and why.
#[tokio::test(flavor = "multi_thread")]
async fn a_failing_prover_can_be_found_from_outside() {
    let place = Place::new();
    let server = Server::start(&place, &[("RUST_LOG", "info")]).await;
    let proof = json!({ "prover": "Z3", "content": "(assert false)\n(check-sat)\n" });
    let health = || async {
        let (_, all) = server.ask("GET", "/api/diagnostics/health", None).await;
        all["prover_health"]["Z3"].clone()
    };

    let (_, answer) = server.ask("POST", "/api/prove", Some(&proof)).await;
    assert_eq!(answer["success"], json!(true), "{answer}");
    let before = health().await;
    assert!(before["last_successful_proof"].is_string(), "{before}");

    std::fs::write(place.path("bin/z3"), "#!/bin/sh\necho broken >&2\nexit 3\n").unwrap();
    let (_, answer) = server.ask("POST", "/api/prove", Some(&proof)).await;
    assert_eq!(answer["success"], json!(false), "{answer}");
    // Who may ask is not told why, for that can name a path. The log says it.
    let after = health().await;
    let failures = |health: &Value| health["consecutive_failures"].as_u64().unwrap();
    assert!(
        failures(&after) > failures(&before),
        "{before} then {after}"
    );

    let log = std::fs::read_to_string(place.path("log")).unwrap();
    let colours = regex::Regex::new("\u{1b}\\[[0-9;]*m").unwrap();
    let log = colours.replace_all(&log, "");
    let form = regex::Regex::new(r"^\S+T\S+Z\s+(ERROR|WARN) \S+: .*\bz3\b").unwrap();
    assert!(
        log.lines()
            .any(|line| form.is_match(line) && line.contains("integrity")),
        "no line with a time and a level says what is wrong with z3:\n{log}"
    );
}

// ─── PRI: privacy ───────────────────────────────────────────────────────────

/// A proof is its author's. The server writes none of it into its log, leaves none
/// of it on the disk, and tells nobody: neither the proxy, though it asks the ML
/// service on this machine, nor, without the `verisim` feature, VeriSimDB.
#[tokio::test(flavor = "multi_thread")]
async fn a_proof_stays_private() {
    let lemma = "unpublished_lemma";
    let place = Place::new();
    let listen = || {
        let socket = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        socket.set_nonblocking(true).unwrap();
        let url = format!("http://{}", socket.local_addr().unwrap());
        (socket, url)
    };
    let ((proxy, proxy_url), (database, database_url)) = (listen(), listen());
    let settings = [
        ("RUST_LOG", "trace"),
        ("VERISIM_URL", &*database_url),
        ("HTTP_PROXY", &*proxy_url),
        ("http_proxy", &*proxy_url),
        ("HTTPS_PROXY", &*proxy_url),
        ("ALL_PROXY", &*proxy_url),
    ];
    let server = Server::start(&place, &settings).await;
    let content = format!(
        "(declare-const {lemma} Bool)\n(assert (and {lemma} (not {lemma})))\n(check-sat)\n"
    );
    let proof = json!({ "prover": "Z3", "content": content });
    for route in ["/api/verify", "/api/verify_raw", "/api/prove"] {
        let (status, answer) = server.ask("POST", route, Some(&proof)).await;
        assert_eq!(status, 200, "{route}: {answer}");
    }
    let goal = json!({ "goal": format!("Lemma {lemma} : True."), "prover": "Coq" });
    server
        .ask("POST", "/api/tactics/suggest", Some(&goal))
        .await;
    server.ask("POST", "/api/suggest", Some(&proof)).await;

    let log = std::fs::read(place.path("log")).unwrap();
    let log = String::from_utf8_lossy(&log);
    assert!(log.contains("Z3"), "the log was on");
    let leaks: Vec<_> = log.lines().filter(|line| line.contains(lemma)).collect();
    assert!(leaks.is_empty(), "in the log: {leaks:#?}");
    let left: Vec<_> = std::fs::read_dir(place.path("tmp")).unwrap().collect();
    assert!(left.is_empty(), "on the disk: {left:?}");
    assert!(proxy.accept().is_err(), "the proxy was told");
    if cfg!(not(feature = "verisim")) {
        assert!(database.accept().is_err(), "VeriSimDB was told");
    }
}

// ─── RPR: reproducibility ───────────────────────────────────────────────────

/// The same proof gets the same result, but for the time it took, and the order in
/// which things are listed does not change either.
#[test]
fn the_same_run_gives_the_same_result() {
    let place = Place::new();
    let proof = place.file("p.smt2", "(assert false)\n(check-sat)\n");
    let sorry = place.file(
        "p.lean",
        "axiom b : False\naxiom a : False\ntheorem t : 1 = 2 := by sorry\n",
    );
    let times = regex::Regex::new(r#""duration_ms":\d+|\bin \d+ms\b"#).unwrap();
    for args in [
        &["prove", &*proof, "--prover", "z3", "--output", "json"][..],
        &["prove", &*sorry, "--prover", "lean", "--output", "json"],
        &["list-provers"],
        &["--help"],
    ] {
        let runs: BTreeSet<String> = (0..5)
            .map(|_| String::from_utf8(place.run(args).stdout).unwrap())
            .map(|out| times.replace_all(&out, "").into_owned())
            .collect();
        assert_eq!(runs.len(), 1, "{args:?}: {runs:#?}");
    }
}

// ─── USA: usability ─────────────────────────────────────────────────────────

/// Whoever makes one of the usual mistakes is told what is wrong and what to do.
#[test]
fn a_mistake_gets_an_answer_that_helps() {
    let place = Place::new();
    let proof = place.file("p.smt2", "(assert false)\n(check-sat)\n");
    let odd = place.file("p.unknown", "?\n");
    let gone = place.path("gone.smt2").display().to_string();
    let cases: [(&[&str], &[&str]); 7] = [
        (&["prove", &gone], &["gone.smt2", "No such file"]),
        (&["prove", &odd], &["p.unknown", "--prover"]),
        (
            &["prove", &proof, "--prover", "zee3"],
            &["zee3", "list-provers"],
        ),
        (
            &["prove", &proof, "--sandbox", "podman"],
            &["podman", "bwrap"],
        ),
        (
            &["prove", &proof, "--timeout", "soon"],
            &["soon", "--timeout"],
        ),
        (&["proof", &proof], &["proof", "prove"]),
        (&["prove"], &["<FILE>", "--help"]),
    ];
    for (args, helpful) in cases {
        let output = place.run(args);
        let said = said(&output);
        assert!(!output.status.success(), "{args:?}");
        for word in helpful {
            assert!(
                said.contains(word),
                "{args:?} does not say `{word}`:\n{said}"
            );
        }
        assert!(!said.contains("panicked"), "{args:?}:\n{said}");
    }

    // No sandbox: with only this directory to look in, bubblewrap is missing.
    let output = place
        .command(&["prove", &proof, "--prover", "z3", "--sandbox", "bwrap"])
        .env("PATH", place.path("bin"))
        .output()
        .unwrap();
    let said = said(&output);
    assert!(!output.status.success());
    assert!(said.contains("install bubblewrap"), "{said}");
}

// ─── VER: versability ───────────────────────────────────────────────────────

/// One version everywhere, which the changelog describes, and a changelog whose
/// versions go up and never repeat.
#[test]
fn the_version_is_the_same_everywhere() {
    let version = env!("CARGO_PKG_VERSION");
    let place = Place::new();
    let shown = String::from_utf8(place.run(&["--version"]).stdout).unwrap();
    assert_eq!(shown.trim(), format!("echidna {version}"));
    let proof = place.file("p.smt2", "(assert false)\n(check-sat)\n");
    let result = place.run(&["prove", &proof, "--prover", "z3", "--output", "json"]);
    let result: Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(result["echidna_version"], json!(version));

    let heading = regex::Regex::new(r"(?m)^=== \[(\d+)\.(\d+)\.(\d+)\]").unwrap();
    let changelog = read("CHANGELOG.adoc");
    let released: Vec<[u32; 3]> = heading
        .captures_iter(&changelog)
        .map(|found| [1, 2, 3].map(|part| found[part].parse().unwrap()))
        .collect();
    assert!(released.len() > 1, "{released:?}");
    assert!(
        released.is_sorted_by(|newer, older| newer > older),
        "{released:?}"
    );
    let [major, minor, patch] = released[0];
    assert_eq!(
        format!("{major}.{minor}.{patch}"),
        version,
        "the newest release"
    );
    let first = changelog.find("=== [").unwrap();
    assert!(changelog[first..].starts_with("=== [Unreleased]"));
}

/// What a reader of the first version of the result contract relies on is still so.
/// A change to this list breaks them and needs `echidna.prove.result/2`.
#[test]
fn version_one_of_the_result_keeps_its_fields() {
    let place = Place::new();
    let proof = place.file("p.smt2", "(assert false)\n(check-sat)\n");
    let result = place.run(&["prove", &proof, "--prover", "z3", "--output", "json"]);
    let result: Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(result["schema"], json!("echidna.prove.result/1"));
    let of_the_first: BTreeMap<&str, &str> = [
        ("status", "string"),
        ("prover", "string"),
        ("goal", "string"),
        ("duration_ms", "number"),
        ("message", "string"),
        ("echidna_version", "string"),
    ]
    .into();
    for (name, kind) in of_the_first {
        assert_eq!(shape(&result[name]), json!(kind), "{name}");
    }
    assert!(result["trust"]["axioms"].is_array());
    assert!(result["trust"].get("confidence").is_some());
}
