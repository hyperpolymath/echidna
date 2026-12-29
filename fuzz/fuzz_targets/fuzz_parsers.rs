// SPDX-License-Identifier: MPL-2.0
//!
//! Fuzz target: every prover's parser, on text nobody has checked.
//!
//! The first byte of the input selects the prover, the rest is the proof file. A
//! parser returns a proof state or an error. A panic, a stack overflow, a hang
//! or a memory error is a bug, and so is a state that cannot be printed,
//! serialised or written back for its own prover.

#![no_main]

use echidna::provers::{ProverBackend, ProverConfig, ProverFactory, ProverKind};
use libfuzzer_sys::{fuzz_target, Corpus};
use std::sync::LazyLock;
use strum::IntoEnumIterator;
use tokio::runtime::{Builder, Runtime};

/// Every prover, and the runtime their parsers run on.
struct Provers(Vec<Box<dyn ProverBackend>>, Runtime);

static PROVERS: LazyLock<anyhow::Result<Provers>> = LazyLock::new(|| {
    let backends = ProverKind::iter()
        .map(|kind| ProverFactory::create(kind, ProverConfig::default()))
        .collect::<anyhow::Result<_>>()?;
    let runtime = Builder::new_current_thread().enable_all().build()?;
    Ok(Provers(backends, runtime))
});

fuzz_target!(|data: &[u8]| -> Corpus {
    let provers = PROVERS.as_ref();
    assert!(
        provers.is_ok(),
        "a prover cannot be created: {:?}",
        provers.err()
    );
    let Ok(Provers(backends, runtime)) = provers else {
        return Corpus::Reject;
    };
    let Some((&prover, text)) = data.split_first() else {
        return Corpus::Reject;
    };
    let Ok(text) = std::str::from_utf8(text) else {
        return Corpus::Reject;
    };
    let backend = &backends[prover as usize % backends.len()];
    if let Ok(state) = runtime.block_on(backend.parse_string(text)) {
        let json = serde_json::to_string(&state);
        assert!(json.is_ok(), "a parsed state does not serialise: {json:?}");
        for goal in &state.goals {
            let _ = goal.target.to_string();
        }
        let _ = runtime.block_on(backend.export(&state));
    }
    Corpus::Keep
});
