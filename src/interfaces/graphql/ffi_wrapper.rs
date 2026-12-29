// SPDX-License-Identifier: MPL-2.0
// GraphQL FFI Wrapper - Connects GraphQL interface to ECHIDNA Rust core via Zig FFI

use crate::resolvers::ProverKindExt;
use anyhow::{anyhow, Result};
use std::ffi::{CStr, CString};
use std::os::raw::{c_char, c_int};

// Re-export FFI types from core. Some of these are not used internally by the
// GraphQL crate yet but form part of the public surface that downstream
// consumers (and forthcoming session-state handlers) will need.
#[allow(unused_imports)]
pub use echidna::ffi::{FfiOwnedString, FfiProverConfig, FfiStatus, FfiStringSlice};

// External Zig FFI functions (from libechidna_ffi.so). Not every entry point
// is invoked from this crate yet — the bindings are declared eagerly so the
// surface is complete the first time a resolver needs it.
#[allow(dead_code)]
extern "C" {
    pub fn echidna_init() -> c_int;
    pub fn echidna_deinit();
    pub fn echidna_create_prover(kind: u8) -> c_int;
    pub fn echidna_destroy_prover(handle: c_int);
    pub fn echidna_parse_string(handle: c_int, content: *const u8, len: usize) -> c_int;
    pub fn echidna_verify_proof(handle: c_int) -> c_int;
    pub fn echidna_apply_tactic(handle: c_int, tactic: *const u8, len: usize) -> c_int;
    pub fn echidna_suggest_tactics(
        handle: c_int,
        limit: c_int,
        out: *mut u8,
        out_len: *mut usize,
    ) -> c_int;
    pub fn echidna_export_proof(handle: c_int, out: *mut u8, out_len: *mut usize) -> c_int;
    pub fn echidna_last_error() -> *const u8;
    pub fn echidna_version() -> *const u8;
}

/// Initialize the FFI layer
pub fn init_ffi() -> Result<()> {
    unsafe {
        let rc = echidna_init();
        if rc != 0 {
            let err_ptr = echidna_last_error();
            let err_msg = if err_ptr.is_null() {
                "Unknown FFI initialization error".to_string()
            } else {
                CStr::from_ptr(err_ptr as *const c_char)
                    .to_string_lossy()
                    .into_owned()
            };
            return Err(anyhow!("FFI initialization failed: {}", err_msg));
        }
    }
    Ok(())
}

/// Get FFI version
pub fn get_version() -> Result<String> {
    unsafe {
        let ptr = echidna_version();
        if ptr.is_null() {
            return Err(anyhow!("FFI version pointer is null"));
        }
        let version = CStr::from_ptr(ptr as *const c_char)
            .to_string_lossy()
            .into_owned();
        Ok(version)
    }
}

/// Get last FFI error
pub fn get_last_error() -> Result<String> {
    unsafe {
        let ptr = echidna_last_error();
        if ptr.is_null() {
            return Err(anyhow!("No error message available"));
        }
        let error = CStr::from_ptr(ptr as *const c_char)
            .to_string_lossy()
            .into_owned();
        Ok(error)
    }
}

/// Create a prover instance via FFI
pub fn create_prover(prover_kind: u8) -> Result<i32> {
    unsafe {
        let handle = echidna_create_prover(prover_kind);
        if handle < 0 {
            let error = get_last_error()?;
            return Err(anyhow!("Failed to create prover: {}", error));
        }
        Ok(handle)
    }
}

/// Destroy a prover instance
#[allow(dead_code)]
pub fn destroy_prover(handle: i32) -> Result<()> {
    unsafe {
        echidna_destroy_prover(handle);
    }
    Ok(())
}

/// Parse proof content via FFI
pub fn parse_string(handle: i32, content: &str) -> Result<()> {
    unsafe {
        let c_content = CString::new(content)?;
        let rc = echidna_parse_string(handle, c_content.as_ptr() as *const u8, content.len());
        if rc != 0 {
            let error = get_last_error()?;
            return Err(anyhow!("Parse failed: {}", error));
        }
    }
    Ok(())
}

/// Verify proof via FFI
pub fn verify_proof(handle: i32) -> Result<bool> {
    unsafe {
        let rc = echidna_verify_proof(handle);
        Ok(rc == 1)
    }
}

/// Apply tactic via FFI
pub fn apply_tactic(handle: i32, tactic: &str) -> Result<bool> {
    unsafe {
        let c_tactic = CString::new(tactic)?;
        let rc = echidna_apply_tactic(handle, c_tactic.as_ptr() as *const u8, tactic.len());
        Ok(rc == 0)
    }
}

/// Suggest tactics via FFI
pub fn suggest_tactics(handle: i32, limit: usize) -> Result<Vec<String>> {
    unsafe {
        let mut buffer = vec![0u8; 4096];
        let mut buffer_len = buffer.len();

        let rc = echidna_suggest_tactics(
            handle,
            limit as c_int,
            buffer.as_mut_ptr(),
            &mut buffer_len as *mut usize,
        );

        if rc != 0 {
            let error = get_last_error()?;
            return Err(anyhow!("Suggest tactics failed: {}", error));
        }

        if buffer_len == 0 {
            return Ok(vec![]);
        }

        buffer.truncate(buffer_len);
        let result = String::from_utf8(buffer)?;

        // Parse JSON array of tactics
        let tactics: Vec<String> = serde_json::from_str(&result)?;
        Ok(tactics)
    }
}

/// Export proof via FFI
pub fn export_proof(handle: i32) -> Result<String> {
    unsafe {
        let mut buffer = vec![0u8; 8192];
        let mut buffer_len = buffer.len();

        let rc = echidna_export_proof(handle, buffer.as_mut_ptr(), &mut buffer_len as *mut usize);

        if rc != 0 {
            let error = get_last_error()?;
            return Err(anyhow!("Export failed: {}", error));
        }

        if buffer_len == 0 {
            return Ok(String::new());
        }

        buffer.truncate(buffer_len);
        let result = String::from_utf8(buffer)?;
        Ok(result)
    }
}

/// Convert GraphQL ProverKind to FFI ordinal
pub fn prover_kind_to_ffi(kind: &crate::schema::ProverKind) -> u8 {
    echidna::ffi::kind_to_u8(kind.to_core())
}

/// Convert FFI ordinal to GraphQL ProverKind
#[allow(dead_code)]
pub fn ffi_to_prover_kind(ordinal: u8) -> Option<crate::schema::ProverKind> {
    echidna::ffi::kind_from_u8(ordinal).map(crate::schema::ProverKind::from_core)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::schema::ProverKind;

    /// A GraphQL client that names a prover gets that prover. The number sent
    /// over the FFI used to come from a table of its own, one off from the
    /// core's from 30 on: `CaDiCaL` ran Kissat, `Kissat` ran MiniSat.
    #[test]
    fn every_prover_reaches_its_own_backend() {
        for code in 0..=u8::MAX {
            let Some(core) = echidna::ffi::kind_from_u8(code) else {
                assert!(ffi_to_prover_kind(code).is_none(), "{code}");
                continue;
            };
            let named = ProverKind::from_core(core);
            assert_eq!(format!("{named:?}"), format!("{core:?}"));
            assert_eq!(named.to_core(), core);
            assert_eq!(
                echidna::ffi::kind_from_u8(prover_kind_to_ffi(&named)),
                Some(core),
                "{named:?} is sent as {}",
                prover_kind_to_ffi(&named)
            );
            assert_eq!(ffi_to_prover_kind(code), Some(named), "{code}");
        }
    }
}
