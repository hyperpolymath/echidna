// SPDX-License-Identifier: MPL-2.0
//! Coarse time limits for prover backends. The limits are far above the
//! normal cost, so that only a real regression crosses them (a backend that
//! starts a process when it is created, a parser that goes quadratic); the
//! measured figures come from `cargo bench`.

use echidna::provers::{ProverConfig, ProverFactory, ProverKind};
use std::time::{Duration, Instant};

#[cfg(target_os = "linux")]
#[path = "common/server.rs"]
mod server;

#[tokio::test]
async fn test_prover_creation_performance() {
    let start = Instant::now();
    for kind in ProverKind::all() {
        ProverFactory::create(kind, ProverConfig::default())
            .unwrap_or_else(|e| panic!("{kind:?} cannot be created: {e}"));
    }
    let elapsed = start.elapsed();
    assert!(
        elapsed < Duration::from_secs(2),
        "creating every backend took {elapsed:?}"
    );
}

#[tokio::test]
async fn test_parse_performance_subset() {
    let tests = [
        (ProverKind::Lean, "theorem trivial : True := trivial\n"),
        (ProverKind::Coq, "Definition id (x : nat) := x.\n"),
        (ProverKind::Z3, "(assert true)\n(check-sat)\n"),
        (ProverKind::CVC5, "(assert true)\n(check-sat)\n"),
    ];

    for (kind, input) in tests {
        let backend = ProverFactory::create(kind, ProverConfig::default()).unwrap();
        let large = input.repeat(2_000);
        let start = Instant::now();
        backend
            .parse_string(&large)
            .await
            .unwrap_or_else(|e| panic!("{kind:?} parse error: {e}"));
        let elapsed = start.elapsed();
        assert!(
            elapsed < Duration::from_secs(20),
            "{kind:?} took {elapsed:?} for {} bytes",
            large.len()
        );
    }
}

/// What the taxonomy asks of a server: it starts within 2 s, answers within
/// 500 ms at p99, and stays below 128 MB. Tried with the load of 16 clients at
/// once and a prover that answers at once and is not confined, so that the time is
/// echidna's own: what the sandbox costs depends on the kernel.
#[cfg(target_os = "linux")]
mod server_limits {
    use crate::server::{Place, Server};
    use serde_json::json;
    use std::time::{Duration, Instant};

    const CLIENTS: usize = 16;

    /// The times of `rounds` requests from each client.
    async fn load(server: &Server, rounds: usize) -> Vec<Duration> {
        let query = json!({
            "prover": "Z3",
            "content": "(declare-const p Bool)\n(assert (and p (not p)))\n(check-sat)\n",
        });
        let clients = (0..CLIENTS).map(|_| async {
            let mut times = Vec::new();
            for _ in 0..rounds {
                let start = Instant::now();
                let (status, answer) = server.ask("POST", "/api/verify", Some(&query)).await;
                times.push(start.elapsed());
                assert_eq!((status, &answer["valid"]), (200, &json!(true)), "{answer}");
            }
            times
        });
        let mut times = futures::future::join_all(clients).await.concat();
        times.sort();
        times
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn the_server_keeps_its_limits_under_load() {
        let place = Place::new();
        let server = Server::start(&place, &[("ECHIDNA_SANDBOX", "none")]).await;
        assert!(
            server.startup < Duration::from_secs(2),
            "{:?}",
            server.startup
        );

        load(&server, 10).await;
        let before = server.memory("VmRSS");
        let times = load(&server, 50).await;
        let after = server.memory("VmRSS");
        let p99 = times[times.len() * 99 / 100];
        assert!(p99 < Duration::from_millis(500), "p99 is {p99:?}");
        assert!(server.memory("VmHWM") < 128 * 1024, "{after} kB");
        // 800 requests more leave nothing behind that adds up.
        assert!(after < before + 16 * 1024, "{before} kB, then {after} kB");
    }
}
