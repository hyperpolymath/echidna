// SPDX-License-Identifier: MPL-2.0

//! Solver execution and sandboxing module
//!
//! No prover backend uses this module yet, so provers run without isolation;
//! `ProverFactory::create` refuses a configuration that asks for it.
//!
//! Runs solver binaries in sandboxed environments using Podman (preferred)
//! or bubblewrap (fallback) to prevent untrusted solver code from accessing
//! the host system.

pub mod bounded;
pub mod sandbox;

pub use bounded::{bounded_command_output, BoundedOutput, MAX_PROVER_OUTPUT_BYTES};
pub use sandbox::{SandboxConfig, SandboxKind, SandboxedExecutor};
