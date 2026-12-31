// SPDX-License-Identifier: MPL-2.0
//! The benchmark rows of the testing taxonomy, measured on the release build: the
//! server and the command line from outside, with a prover that answers at once,
//! and the C interface from inside. `scripts/ci/run-benchmarks.sh` adds the time of a
//! build and compares the figures with the last ones.
//!
//! Run with `cargo bench --bench limits`. Every line on the standard output is
//! `name <TAB> value <TAB> lower|higher <TAB> limit`, the form that the estate's
//! `sixsigma.sh` classifies: which way is better, and the limit that a value may
//! not pass whatever the last ones were.
//!
//! Times depend on the machine. They are given for one machine, by the time that
//! this one takes for a fixed piece of work, so that runners can be compared.

#[cfg(target_os = "linux")]
#[path = "../tests/common/server.rs"]
mod server;

#[cfg(target_os = "linux")]
#[tokio::main]
async fn main() {
    // `cargo test --all-targets` starts benchmarks as well, but without `--bench`.
    if !std::env::args().any(|arg| arg == "--bench") {
        return;
    }
    limits::measure().await;
}

#[cfg(not(target_os = "linux"))]
fn main() {}

#[cfg(target_os = "linux")]
mod limits {
    use crate::server::{Place, Server};
    use echidna::core::ProofState;
    use echidna::ffi::{kind_to_u8, rust_parse_string, FfiStringSlice};
    use echidna::provers::{ProverConfig, ProverFactory, ProverKind};
    use serde_json::json;
    use std::hint::black_box;
    use std::time::{Duration, Instant};

    /// The fixed piece of work takes this long on the machine that times are given for.
    const REFERENCE: Duration = Duration::from_millis(10);

    /// The slowest of the best quarter. What else a shared machine does comes in bursts
    /// and spoils some of the values.
    fn quarter<T: Ord + Copy>(mut values: Vec<T>) -> T {
        values.sort();
        values[values.len() / 4]
    }

    fn time(work: impl FnOnce()) -> Duration {
        let start = Instant::now();
        work();
        start.elapsed()
    }

    /// How much slower than the reference this machine is: plain sums, one after the
    /// other, so that no vector unit counts. The best of many, as anything else that
    /// runs can only slow it down.
    fn slowness() -> f64 {
        let work = || {
            let sum = (0..10_000_000u64).fold(7u64, |sum, i| {
                black_box(sum.wrapping_mul(0x100_0000_01b3) ^ i)
            });
            black_box(sum);
        };
        let best = (0..50).map(|_| time(work)).min().unwrap();
        best.as_secs_f64() / REFERENCE.as_secs_f64()
    }

    fn row(name: &str, value: f64, better: &str, limit: f64) {
        println!("{name}\t{value:.4}\t{better}\t{limit}");
    }

    pub async fn measure() {
        let slowness = slowness();
        let ms = |time: Duration| time.as_secs_f64() * 1e3 / slowness;
        eprintln!("this machine takes {slowness:.2} times as long as the reference");
        let place = Place::new();

        let version = || {
            assert!(place.run(&["--version"]).status.success());
        };
        let start = quarter((0..50).map(|_| time(version)).collect());
        row("startup-command-ms", ms(start), "lower", 2_000.0);
        let mut starts = Vec::new();
        for _ in 0..15 {
            starts.push(Server::start(&place, &[]).await.startup);
        }
        row("startup-server-ms", ms(quarter(starts)), "lower", 2_000.0);

        let server = Server::start(&place, &[]).await;
        let query = json!({
            "prover": "Z3",
            "content": "(declare-const p Bool)\n(assert (and p (not p)))\n(check-sat)\n",
        });
        let ask = || async {
            let start = Instant::now();
            let (status, answer) = server.ask("POST", "/api/verify", Some(&query)).await;
            assert_eq!((status, &answer["valid"]), (200, &json!(true)), "{answer}");
            start.elapsed()
        };
        // Forty short rounds, so that a burst of other work spoils only some. What slows
        // down echidna itself, if only one request in forty, is in nearly every round.
        let (clients, each) = (16, 25);
        let ranks = [("p50", 125), ("p95", 237), ("p99", 247)];
        let text = "(assert (= (+ x 1) (* 2 y)))\n".repeat(2_000);
        let z3 = ProverFactory::create(ProverKind::Z3, ProverConfig::default()).unwrap();
        let (mut alone, mut together) = ([const { Vec::new() }; 3], Vec::new());
        let mut parsed = Vec::new();
        for _ in 0..40 {
            let mut times = Vec::new();
            for _ in 0..250 {
                times.push(ask().await);
            }
            times.sort();
            for (rounds, (_, rank)) in alone.iter_mut().zip(ranks) {
                rounds.push(times[rank]);
            }
            let start = Instant::now();
            futures::future::join_all((0..clients).map(|_| async {
                for _ in 0..each {
                    ask().await;
                }
            }))
            .await;
            together.push(start.elapsed());
            for _ in 0..3 {
                let start = Instant::now();
                black_box(z3.parse_string(black_box(&text)).await.unwrap());
                parsed.push(start.elapsed());
            }
        }
        for (rounds, (name, _)) in alone.into_iter().zip(ranks) {
            row(
                &format!("latency-verify-{name}-ms"),
                ms(quarter(rounds)),
                "lower",
                500.0,
            );
        }
        let rate = f64::from(clients * each) / (ms(quarter(together)) / 1e3);
        row("throughput-verify-per-s", rate, "higher", 20.0);

        let limit = 128.0 * 1024.0;
        row(
            "memory-server-kb",
            server.memory("VmRSS") as f64,
            "lower",
            limit,
        );
        row(
            "memory-server-peak-kb",
            server.memory("VmHWM") as f64,
            "lower",
            limit,
        );

        let rate = text.len() as f64 / 1e6 / (ms(quarter(parsed)) / 1e3);
        row("throughput-parse-mb-per-s", rate, "higher", 0.1);

        // The script that runs this in CI has timed a build from a clean checkout.
        if let Ok(seconds) = std::env::var("ECHIDNA_BUILD_SECONDS") {
            let build = Duration::from_secs(seconds.parse().unwrap());
            row("build-release-s", ms(build) / 1e3, "lower", 1_800.0);
        }

        // The C interface starts a runtime of its own, so not inside this one.
        let call = std::thread::spawn(|| quarter((0..2_000).map(|_| time(parse_from_c)).collect()));
        row(
            "ffi-parse-us",
            ms(call.join().unwrap()) * 1e3,
            "lower",
            1_000.0,
        );
    }

    /// Reads a short script through the C interface, as the Zig library does.
    fn parse_from_c() {
        let mut state = std::ptr::null_mut();
        let text = FfiStringSlice::from_string_slice("(assert true)");
        // SAFETY: the text is a literal, and `state` can be written.
        let status = unsafe { rust_parse_string(kind_to_u8(ProverKind::Z3), text, &mut state) };
        assert_eq!(status, 0);
        // SAFETY: the call succeeded, so `state` is a boxed `ProofState` that is ours.
        drop(unsafe { Box::from_raw(state.cast::<ProofState>()) });
    }
}
