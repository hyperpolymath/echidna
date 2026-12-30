// SPDX-License-Identifier: MPL-2.0
//! What echidna 2.3.0 wrote can still be read, and a client that was made for its
//! server still gets what it asks for. The old files are in `tests/fixtures/v2.3.0`.
#![cfg(target_os = "linux")]

use echidna::core::ProofState;
use echidna::provers::ProverKind;
use echidna::verification::statistics::StatisticsTracker;
use serde_json::Value;
use std::path::PathBuf;

#[path = "common/server.rs"]
mod server;
use server::{said, Place, Server};

fn old(name: &str) -> PathBuf {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    root.join("tests/fixtures/v2.3.0").join(name)
}

fn read(name: &str) -> String {
    std::fs::read_to_string(old(name)).unwrap()
}

/// Where `new` lacks something of `old`, or has something of another type. More than
/// there was is no loss, and values may differ.
fn lost(old: &Value, new: &Value, at: &str, found: &mut Vec<String>) {
    match (old, new) {
        (Value::Null, _) => {},
        (Value::Object(old), Value::Object(new)) => {
            for (key, value) in old {
                match new.get(key) {
                    Some(new) => lost(value, new, &format!("{at}.{key}"), found),
                    None => found.push(format!("{at}.{key} is gone")),
                }
            }
        },
        (Value::Array(old), Value::Array(new)) => {
            if let (Some(old), Some(new)) = (old.first(), new.first()) {
                lost(old, new, &format!("{at}[]"), found);
            }
        },
        _ if std::mem::discriminant(old) == std::mem::discriminant(new) => {},
        _ => found.push(format!("{at} was {old} and is {new}")),
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn a_client_of_the_old_server_gets_what_it_asks_for() {
    let place = Place::new();
    let server = Server::start(&place, &[]).await;
    let mut session = String::new();
    let mut found = Vec::new();
    let mut asked = 0;
    for line in read("api.jsonl").lines() {
        let old: Value = serde_json::from_str(line).unwrap();
        let (method, path) = (
            old["method"].as_str().unwrap(),
            old["path"].as_str().unwrap(),
        );
        let body = Some(&old["request"]).filter(|body| !body.is_null());
        let now = path.replace("SESSION", &session);
        let (status, answer) = server.ask(method, &now, body).await;
        if old["status"] != status {
            found.push(format!(
                "{path}: {} is now {status}: {answer}",
                old["status"]
            ));
        }
        lost(&old["response"], &answer, path, &mut found);
        if let Some(id) = answer["session_id"].as_str() {
            session = id.to_string();
        }
        asked += 1;
    }
    assert!(asked > 15, "{asked}");
    assert!(found.is_empty(), "{found:#?}");
}

/// Every prover that 2.3.0 listed is still there, under its name.
#[test]
fn no_prover_lost_its_name() {
    let api = read("api.jsonl");
    let list = api
        .lines()
        .find(|line| line.contains(r#""path":"/api/provers""#));
    let list: Value = serde_json::from_str(list.unwrap()).unwrap();
    let names = list["response"]["provers"].as_array().unwrap();
    assert!(names.len() > 10, "{}", names.len());
    for prover in names {
        let name = prover["name"].as_str().unwrap();
        let kind: ProverKind = name.parse().unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(format!("{kind:?}"), name);
    }
}

/// Nothing of a proof is lost by reading and writing it again.
#[test]
fn an_old_proof_is_read_whole() {
    for name in ["coq", "lean", "z3"] {
        let written: Value = serde_json::from_str(&read(&format!("{name}.json"))).unwrap();
        let state: ProofState = serde_json::from_value(written.clone()).unwrap();
        let mut found = Vec::new();
        lost(
            &written,
            &serde_json::to_value(&state).unwrap(),
            name,
            &mut found,
        );
        assert!(found.is_empty(), "{found:#?}");

        #[cfg(feature = "verisim")]
        {
            let bytes = std::fs::read(old(&format!("{name}.cbor"))).unwrap();
            let decoded = echidna::proof_encoding::decode_proof_state_cbor(&bytes).unwrap();
            assert_eq!(
                serde_json::to_value(&decoded).unwrap(),
                serde_json::to_value(&state).unwrap()
            );
        }
    }
}

#[test]
fn old_statistics_go_on_counting() {
    let mut statistics = StatisticsTracker::from_json(&read("statistics.json")).unwrap();
    assert_eq!(statistics.total_attempts(), 4);
    statistics.record_success(ProverKind::Z3, "algebra", 100);
    let z3 = statistics.get_global_stats(ProverKind::Z3).unwrap();
    assert_eq!((z3.attempts, z3.successes), (3, 3));
}

/// The command line works on an old index, and an old manifest can be read.
#[test]
fn the_command_line_takes_old_files() {
    let place = Place::new();
    let index = old("corpus.json").display().to_string();
    let octads = place.path("octads.jsonl").display().to_string();
    for (args, word) in [
        (&["corpus", "stats", "--index", &index][..], "2"),
        (&["corpus", "query", "Nat", "--index", &index], "Small.Nat"),
        (
            &[
                "corpus",
                "export-octads",
                "--index",
                &index,
                "--out",
                &octads,
            ],
            "2 octad",
        ),
    ] {
        let output = place.run(args);
        let text = said(&output);
        assert!(
            output.status.success() && text.contains(word),
            "{args:?}: {text}"
        );
    }
    let mut found = Vec::new();
    let new = std::fs::read_to_string(&octads).unwrap();
    for (old, new) in read("octads.jsonl").lines().zip(new.lines()) {
        let [old, new]: [Value; 2] = [old, new].map(|line| serde_json::from_str(line).unwrap());
        lost(&old, &new, "octad", &mut found);
    }
    assert!(found.is_empty(), "{found:#?}");
}

#[test]
fn an_old_solver_manifest_is_read() {
    let file = old("solver-manifest.toml");
    let read = echidna::integrity::solver_integrity::IntegrityChecker::from_manifest_file(&file);
    assert!(read.is_ok(), "{:?}", read.err());
}
