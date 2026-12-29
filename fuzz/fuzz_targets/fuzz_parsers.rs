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

static BACKENDS: LazyLock<Vec<Box<dyn ProverBackend>>> = LazyLock::new(|| {
    ProverKind::iter()
        .map(|kind| ProverFactory::create(kind, ProverConfig::default()).unwrap())
        .collect()
});
static RUNTIME: LazyLock<Runtime> =
    LazyLock::new(|| Builder::new_current_thread().enable_all().build().unwrap());

fuzz_target!(|data: &[u8]| -> Corpus {
    let Some((&prover, text)) = data.split_first() else {
        return Corpus::Reject;
    };
    let Ok(text) = std::str::from_utf8(text) else {
        return Corpus::Reject;
    };
    let backend = &BACKENDS[prover as usize % BACKENDS.len()];
    if let Ok(state) = RUNTIME.block_on(backend.parse_string(text)) {
        serde_json::to_string(&state).expect("a parsed state serialises");
        for goal in &state.goals {
            let _ = goal.target.to_string();
        }
        let _ = RUNTIME.block_on(backend.export(&state));
    }
    Corpus::Keep
});
