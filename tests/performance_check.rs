// SPDX-License-Identifier: MPL-2.0
//! Coarse time limits for prover backends. The limits are far above the
//! normal cost, so that only a real regression crosses them (a backend that
//! starts a process when it is created, a parser that goes quadratic); the
//! measured figures come from `cargo bench`.

use echidna::provers::{ProverConfig, ProverFactory, ProverKind};
use std::time::{Duration, Instant};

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
