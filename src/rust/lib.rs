// SPDX-FileCopyrightText: 2025 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! ECHIDNA: Extensible Cognitive Hybrid Intelligence for Deductive Neural Assistance
//!
//! A neurosymbolic theorem proving platform supporting 12 theorem provers
//! with aspect tagging, OpenCyc integration, and neural premise selection.

pub mod agent;
pub mod anomaly_detection;
pub mod aspect;
pub mod clock; // The one place for UTC now and RFC 3339 strings (time crate)
pub mod coprocessor; // Computation backends behind the Coprocessor trait (16 kinds; FlintMath needs --features flint)
pub mod coprocessor_contract; // `echidna coprocessor`: the echidna.coprocessor.result/1 producer
pub mod corpus; // Project-corpus indexer (named decls + dependency DAG; first adapter: Agda)
                // `core` and `types` live in the `echidna-core` crate so vcl-ut and other
                // proof-exchange clients can consume the canonical Term / Goal / ProofState /
                // Tactic / TypeInfo types without depending on the full echidna binary.
                // Re-exported as modules so existing `crate::core::*` and `crate::types::*`
                // paths throughout this crate keep resolving unchanged.
pub use echidna_core::{core, types};
pub mod diagnostics; // Health monitoring and diagnostics
pub mod disciplines; // Canonical TypeDiscipline taxonomy (katagoria transition)
pub mod dispatch;
pub mod exchange;
pub mod fault_tolerance; // Circuit breakers, retries, bulkheads
pub mod ffi;
pub mod gnn; // Graph Neural Network integration for proof search guidance
pub mod groove; // Gossamer Groove discovery endpoint (port 9000)
pub mod http; // Web clients; what goes to this machine bypasses the proxy
pub mod ids; // The single ID-minting module: UUIDv7 record ids, UUIDv8 content ids
pub mod integrity;
pub mod ipc; // L1: Cap'n Proto IPC transport (UDS primary, TCP fallback)
pub mod learning; // Continuous self-learning loop (MCTS + self-play + curriculum + daemon)
pub mod lexicon; // Lexicon candidate mining across corpora (echidna lexicon scan)
pub mod llm; // Frontier LLM advisor (via BoJ Server)
pub mod nesting; // The one limit on how deeply parsed text may nest
pub mod neural;
pub mod parsers;
#[cfg(feature = "verisim")]
pub mod proof_encoding; // CBOR encoding + proof identity hashing
pub mod proof_search; // Chapel parallel proof search (optional feature)
pub mod prove_contract; // `echidna prove --output json`: the echidna.prove.result/1 producer
pub mod provers;
pub mod session; // A proof a server works on step by step; only its prover can call it proved
pub mod suggest; // Mechanical tactic-variant finder (echidna suggest verb)
pub mod vcl_ut;
pub mod verification;
#[cfg(feature = "verisim")]
pub mod verisim_bridge; // VeriSimDB 8-modality octad integration // VCL-UT: 10-level type-safe cross-prover query language

pub use agent::{AgentConfig, AgentCore};
pub use core::{ProofState, Tactic, TacticResult, Term};
pub use disciplines::{DisciplineFamily, TypeDiscipline};
pub use gnn::{GnnClient, GnnGuidedSearch, ProofGraph, ProofGraphBuilder};
pub use llm::{LlmAdvisor, LlmConfig};
pub use provers::{ProverBackend, ProverConfig, ProverKind};

#[cfg(test)]
mod tests {
    #[test]
    fn it_works() {
        assert_eq!(2 + 2, 4);
    }
}
