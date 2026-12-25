// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>

//! GPUVerify — CUDA/OpenCL kernel verification backend.
//!
//! GPUVerify translates GPU kernels (CUDA `.cu` or OpenCL `.cl`) into
//! Boogie/BPL intermediate form and then invokes Z3 or CVC4 as the
//! backend SMT solver. It checks for:
//!   - Data races between concurrent GPU threads
//!   - Barrier divergence (non-uniform control flow at barriers)
//!   - Loop invariant violations (via `__invariant` / `__barrier_invariant`)
//!   - Pre/post-condition failures (via `__requires` / `__ensures`)
//!
//! Corpus source: GPUVerify's `testsuite/` directory and any CUDA/OpenCL
//! benchmark suites (Rodinia, PolyBench-GPU).
//!
//! Relationship to Boogie backend: GPUVerify uses Boogie internally, but
//! its input surface is GPU source, not `.bpl` files. This backend sits
//! one level above Boogie in the front-end stack.

#![allow(dead_code)]

use anyhow::{anyhow, Context as AnyhowContext, Result};
use async_trait::async_trait;
use std::path::{Path, PathBuf};
use std::process::Stdio;
use tokio::process::Command;

use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Context as ProofContext, Goal, ProofState, Tactic, TacticResult, Term};

/// Backend wrapping the `gpuverify` command-line tool.
///
/// GPUVerify accepts a single `.cu` (CUDA) or `.cl` (OpenCL) source file
/// and reports whether every `__global__` / `__kernel` function is race-free
/// and barrier-divergence-free within the given thread/block geometry.
pub struct GpuVerifyBackend {
    /// Backend configuration (executable path, timeout, extra flags).
    config: ProverConfig,
}

impl GpuVerifyBackend {
    /// Create a new GPUVerify backend with the given configuration.
    pub fn new(config: ProverConfig) -> Self {
        GpuVerifyBackend { config }
    }

    /// Return the path to the `gpuverify` executable.
    fn binary(&self) -> PathBuf {
        if self.config.executable.as_os_str().is_empty() {
            PathBuf::from("gpuverify")
        } else {
            self.config.executable.clone()
        }
    }

    /// Detect the GPU source dialect from file content.
    ///
    /// Returns `"cuda"` if any `__global__` annotation is found, `"opencl"`
    /// if any `__kernel` annotation is found, or `"unknown"` otherwise.
    fn detect_dialect(content: &str) -> &'static str {
        if content.contains("__global__") {
            "cuda"
        } else if content.contains("__kernel") {
            "opencl"
        } else {
            "unknown"
        }
    }

    /// Extract kernel function names from GPU source.
    ///
    /// Matches `__global__ void <name>` (CUDA) and
    /// `__kernel void <name>` (OpenCL) declarations. Returns the list of
    /// names found, which become individual goals in the proof state.
    fn extract_kernel_names(content: &str) -> Vec<String> {
        let mut names = Vec::new();
        // CUDA kernel pattern: __global__ void <identifier>(
        for line in content.lines() {
            let trimmed = line.trim();
            // CUDA: __global__ void kernelName(
            if trimmed.contains("__global__") && trimmed.contains("void") {
                if let Some(name) = Self::extract_function_name_after_void(trimmed, "__global__") {
                    names.push(name);
                }
            }
            // OpenCL: __kernel void kernelName(
            if trimmed.contains("__kernel") && trimmed.contains("void") {
                if let Some(name) = Self::extract_function_name_after_void(trimmed, "__kernel") {
                    names.push(name);
                }
            }
        }
        names
    }

    /// Extract the function name that follows `qualifier void <name>(`.
    ///
    /// Finds the qualifier keyword in the line, then scans for `void`,
    /// then reads the identifier that precedes the opening parenthesis.
    fn extract_function_name_after_void(line: &str, qualifier: &str) -> Option<String> {
        // Find qualifier, then find "void" after it
        let after_qual = line.find(qualifier).map(|pos| &line[pos..])?;
        let after_void = after_qual.find("void").map(|pos| &after_qual[pos + 4..])?;
        // Skip whitespace, read identifier characters up to '('
        let trimmed = after_void.trim_start();
        let end = trimmed.find(|c: char| !c.is_alphanumeric() && c != '_')?;
        let name = &trimmed[..end];
        if name.is_empty() {
            None
        } else {
            Some(name.to_string())
        }
    }

    /// Whether GPUVerify said it verified the kernels.
    ///
    /// In verify mode GPUVerify prints `Verified: <files>` (GPUVerify.py).
    /// Its bug-finding mode prints `No defects were found while analysing`,
    /// which it says itself is not a proof. No verdict line is not a proof.
    fn parse_output(&self, stdout: &str, stderr: &str) -> bool {
        let combined = format!("{}\n{}", stdout, stderr);
        let refuted = combined.lines().any(|l| l.contains("error:"));
        !refuted
            && combined
                .lines()
                .map(str::trim)
                .any(|l| l.starts_with("Verified: ") || l == "GPUVerify found no errors")
    }

    /// Run GPUVerify on a kernel file and read the verdict.
    async fn run_kernel(&self, kernel: &Path) -> Result<bool> {
        let mut cmd = Command::new(self.binary());
        cmd.arg(kernel).args(&self.config.args);
        let out = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout + 10),
            cmd.kill_on_drop(true).output(),
        )
        .await
        .map_err(|_| anyhow!("GPUVerify timed out after {} s", self.config.timeout))?
        .context("GPUVerify: binary not runnable")?;
        let proved = self.parse_output(
            &String::from_utf8_lossy(&out.stdout),
            &String::from_utf8_lossy(&out.stderr),
        );
        if proved {
            verdict::require_success("GPUVerify", &out)?;
        }
        Ok(proved)
    }
}

#[async_trait]
impl ProverBackend for GpuVerifyBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::GPUVerify
    }

    async fn version(&self) -> Result<String> {
        // Version discovery is a short availability probe, not a proof run.
        let limit = std::time::Duration::from_secs(self.config.timeout.min(10));
        let mut command = Command::new(self.binary());
        command
            .arg("--version")
            .stdin(Stdio::null())
            .kill_on_drop(true);
        let output = tokio::time::timeout(limit, command.output())
            .await
            .with_context(|| format!("GPUVerify: --version timed out after {}s", limit.as_secs()))?
            .context("GPUVerify: failed to execute --version")?;
        if !output.status.success() {
            return Err(anyhow!(
                "GPUVerify: --version exited with {}",
                output.status
            ));
        }
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let version = format!("{}\n{}", stdout, stderr).trim().to_string();
        if version.is_empty() {
            return Err(anyhow!("GPUVerify: --version returned empty output"));
        }
        Ok(version)
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .with_context(|| format!("GPUVerify: reading {}", path.display()))?;
        let mut state = self.parse_string(&content).await?;
        // Store the original file path for verify_proof to use directly.
        state.metadata.insert(
            "source_path".to_string(),
            serde_json::Value::String(path.to_string_lossy().into_owned()),
        );
        Ok(state)
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        // Each kernel becomes a separate goal named after the function.
        let kernel_names = Self::extract_kernel_names(content);
        let goals: Vec<Goal> = if kernel_names.is_empty() {
            // Fallback: treat the entire file as one goal.
            vec![Goal {
                id: "gpuverify-file".to_string(),
                target: Term::Const(content.to_string()),
                hypotheses: vec![],
            }]
        } else {
            kernel_names
                .iter()
                .map(|name| Goal {
                    id: format!("kernel_{}", name),
                    target: Term::Const(format!("race_free({})", name)),
                    hypotheses: vec![],
                })
                .collect()
        };

        let dialect = Self::detect_dialect(content);
        let mut state = ProofState {
            goals,
            context: ProofContext::default(),
            proof_script: vec![],
            metadata: Default::default(),
        };
        // Store source and dialect for verify_proof / export.
        state.metadata.insert(
            "gpuverify_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        state.metadata.insert(
            "gpuverify_dialect".to_string(),
            serde_json::Value::String(dialect.to_string()),
        );
        Ok(state)
    }

    async fn apply_tactic(&self, state: &ProofState, tactic: &Tactic) -> Result<TacticResult> {
        // GPUVerify is an automated verifier; tactics encode annotation hints.
        let mut new_state = state.clone();
        new_state.proof_script.push(tactic.clone());
        Ok(TacticResult::Success(new_state))
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // If we have the original file path, use it directly.
        if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
            return self.run_kernel(Path::new(path)).await;
        }
        let source = verdict::required_source("GPUVerify", state, "gpuverify_source")?;

        // Determine extension from dialect; default to .cu (CUDA).
        let dialect = state
            .metadata
            .get("gpuverify_dialect")
            .and_then(|v| v.as_str())
            .unwrap_or("cuda");
        let ext = if dialect == "opencl" { "cl" } else { "cu" };

        // Otherwise write source to a temporary file.
        let tmp_dir = tempfile::Builder::new()
            .prefix("echidna-gpuverify-")
            .tempdir()
            .context("GPUVerify: tempdir")?;
        let input_path = tmp_dir.path().join(format!("kernel.{}", ext));
        tokio::fs::write(&input_path, source.as_bytes())
            .await
            .context("GPUVerify: writing temp source")?;
        self.run_kernel(&input_path).await
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        // Export the original GPU source as-is.
        Ok(state
            .metadata
            .get("gpuverify_source")
            .and_then(|v| v.as_str())
            .map(ToOwned::to_owned)
            .unwrap_or_default())
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // GPUVerify uses annotation-style specification: __requires, __ensures,
        // __invariant, __barrier_invariant, and assert for inline checks.
        let tactics = vec![
            Tactic::Custom {
                prover: "gpuverify".to_string(),
                command: "__requires".to_string(),
                args: vec!["true".to_string()],
            },
            Tactic::Custom {
                prover: "gpuverify".to_string(),
                command: "__ensures".to_string(),
                args: vec!["true".to_string()],
            },
            Tactic::Custom {
                prover: "gpuverify".to_string(),
                command: "__invariant".to_string(),
                args: vec!["true".to_string()],
            },
            Tactic::Custom {
                prover: "gpuverify".to_string(),
                command: "__barrier_invariant".to_string(),
                args: vec!["true".to_string()],
            },
            Tactic::Custom {
                prover: "gpuverify".to_string(),
                command: "assert".to_string(),
                args: vec!["true".to_string()],
            },
        ];
        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "gpuverify", tactics, limit)
                .await,
        )
    }

    async fn search_theorems(&self, pattern: &str) -> Result<Vec<String>> {
        // GPUVerify has no theorem library; search the context axioms for
        // __global__ / __kernel names that match the pattern.
        let pat_lower = pattern.to_lowercase();
        // Return plausible annotation primitives if the pattern matches.
        let candidates = vec![
            "__requires".to_string(),
            "__ensures".to_string(),
            "__invariant".to_string(),
            "__barrier_invariant".to_string(),
        ];
        Ok(candidates
            .into_iter()
            .filter(|c| c.to_lowercase().contains(&pat_lower))
            .collect())
    }

    fn config(&self) -> &ProverConfig {
        &self.config
    }

    fn set_config(&mut self, config: ProverConfig) {
        self.config = config;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn version_rejects_a_missing_executable() {
        let directory = tempfile::tempdir().unwrap();
        let backend = GpuVerifyBackend::new(ProverConfig {
            executable: directory.path().join("missing-prover"),
            timeout: 5,
            ..ProverConfig::default()
        });
        let error = backend.version().await.unwrap_err();
        assert!(error.to_string().contains("failed to execute --version"));
    }

    #[cfg(unix)]
    fn version_fixture(script: &str, timeout: u64) -> (tempfile::TempDir, GpuVerifyBackend) {
        let directory = tempfile::tempdir().unwrap();
        let executable = directory.path().join("version-probe");
        crate::provers::test_fixture::write_executable(
            &executable,
            &format!(
                "#!/bin/sh\n[ \"$#\" -eq 1 ] && [ \"$1\" = '--version' ] || exit 64\n{script}\n"
            ),
        );
        let backend = GpuVerifyBackend::new(ProverConfig {
            executable,
            timeout,
            ..ProverConfig::default()
        });
        (directory, backend)
    }

    #[cfg(unix)]
    #[tokio::test]
    async fn version_accepts_successful_stdout_or_stderr() {
        for script in [
            "printf 'fixture version 1.2\\n'",
            "printf 'fixture version 1.2\\n' >&2",
        ] {
            let (_directory, backend) = version_fixture(script, 5);
            assert_eq!(backend.version().await.unwrap(), "fixture version 1.2");
        }
    }

    #[cfg(unix)]
    #[tokio::test]
    async fn version_rejects_failed_or_empty_output() {
        for (script, expected) in [
            ("printf 'fixture version 1.2\\n'; exit 7", "exited with"),
            ("exit 0", "empty output"),
            ("printf ' \\n\\t'; printf '\\n ' >&2", "empty output"),
        ] {
            let (_directory, backend) = version_fixture(script, 5);
            let error = backend.version().await.unwrap_err();
            assert!(error.to_string().contains(expected), "{error:#}");
        }
    }

    #[cfg(unix)]
    #[tokio::test]
    async fn version_rejects_a_non_executable_file() {
        use std::os::unix::fs::PermissionsExt;

        let (_directory, backend) = version_fixture("printf 'fixture version 1.2\\n'", 5);
        std::fs::set_permissions(backend.binary(), std::fs::Permissions::from_mode(0o600)).unwrap();
        let error = backend.version().await.unwrap_err();
        assert!(error.to_string().contains("failed to execute --version"));
    }

    #[cfg(unix)]
    fn fixture_process_running(pid: &str) -> std::io::Result<bool> {
        let output = std::process::Command::new("/bin/ps")
            .args(["-o", "stat=", "-p", pid])
            .stdin(Stdio::null())
            .output()?;
        fixture_process_state(output.status.code(), &output.stdout, &output.stderr)
    }

    #[cfg(unix)]
    fn fixture_process_state(
        exit_code: Option<i32>,
        stdout: &[u8],
        stderr: &[u8],
    ) -> std::io::Result<bool> {
        let invalid = || {
            std::io::Error::other(format!(
                "cannot inspect fixture process: ps exit={exit_code:?}, stdout={stdout:?}, stderr={stderr:?}"
            ))
        };
        if !stderr.is_empty() {
            return Err(invalid());
        }
        if exit_code == Some(1) && stdout.iter().all(u8::is_ascii_whitespace) {
            return Ok(false);
        }
        if exit_code != Some(0) {
            return Err(invalid());
        }
        let text = std::str::from_utf8(stdout).map_err(|_| invalid())?;
        let mut fields = text.split_whitespace();
        let state = fields.next().ok_or_else(invalid)?;
        if fields.next().is_some()
            || !state.as_bytes()[1..]
                .iter()
                .all(|flag| matches!(flag, b'<' | b'N' | b'L' | b's' | b'l' | b'+'))
        {
            return Err(invalid());
        }
        match state.as_bytes()[0] {
            b'Z' | b'X' => Ok(false),
            b'R' | b'S' | b'D' | b'T' | b't' | b'I' | b'W' => Ok(true),
            _ => Err(invalid()),
        }
    }

    #[cfg(unix)]
    #[test]
    fn fixture_process_state_distinguishes_termination_from_inspection_errors() {
        for state in ["R\n", "S+\n", "D\n", "T\n", "t\n", "I\n", "W\n"] {
            assert!(fixture_process_state(Some(0), state.as_bytes(), b"").unwrap());
        }
        for state in ["Z\n", "Zs\n", "X\n"] {
            assert!(!fixture_process_state(Some(0), state.as_bytes(), b"").unwrap());
        }
        assert!(!fixture_process_state(Some(1), b"", b"").unwrap());
        for (exit_code, stdout, stderr) in [
            (Some(0), b"".as_slice(), b"".as_slice()),
            (Some(0), b"S\nZ\n".as_slice(), b"".as_slice()),
            (Some(0), b"Zgarbage\n".as_slice(), b"".as_slice()),
            (Some(0), b"?\n".as_slice(), b"".as_slice()),
            (Some(0), b"\xff".as_slice(), b"".as_slice()),
            (Some(1), b"".as_slice(), b"fatal library error".as_slice()),
            (Some(1), b"Z\n".as_slice(), b"".as_slice()),
            (Some(2), b"Z\n".as_slice(), b"".as_slice()),
            (None, b"Z\n".as_slice(), b"".as_slice()),
        ] {
            assert!(fixture_process_state(exit_code, stdout, stderr).is_err());
        }
    }

    #[cfg(unix)]
    #[tokio::test]
    async fn version_times_out_and_terminates_the_process() {
        use std::time::Duration;

        let (_directory, backend) =
            version_fixture("printf '%s' \"$$\" > \"$0.pid\"\nexec /bin/sleep 30", 1);
        // Bound the regression itself if the implementation loses its deadline.
        let result = tokio::time::timeout(Duration::from_secs(3), backend.version()).await;
        let pid_path = backend.binary().with_extension("pid");
        let pid = std::fs::read_to_string(pid_path)
            .unwrap()
            .parse::<u32>()
            .unwrap()
            .to_string();
        // A killed but unreaped child is terminated. Tokio owns reaping;
        // PID existence (kill -0) must not impose a second cleanup deadline.
        let mut state = fixture_process_running(&pid);
        for _ in 0..50 {
            if !matches!(&state, Ok(true)) {
                break;
            }
            tokio::time::sleep(Duration::from_millis(20)).await;
            state = fixture_process_running(&pid);
        }
        // Attempt cleanup before either a liveness or inspection assertion.
        // Do not reap a child owned by Tokio.
        let cleanup = if matches!(&state, Ok(false)) {
            None
        } else {
            Some(
                std::process::Command::new("/bin/kill")
                    .args(["-9", pid.as_str()])
                    .status(),
            )
        };
        let still_running = state.unwrap_or_else(|error| {
            panic!("inspect the fixture process: {error}; cleanup attempt: {cleanup:?}")
        });
        assert!(
            !still_running,
            "the timed-out version process survived; cleanup attempt: {cleanup:?}"
        );
        let error = result
            .expect("version must enforce its own deadline")
            .unwrap_err();
        assert!(error.to_string().contains("--version timed out"));
    }

    #[test]
    fn kind_is_gpuverify() {
        let backend = GpuVerifyBackend::new(ProverConfig::default());
        assert_eq!(backend.kind(), ProverKind::GPUVerify);
    }

    #[test]
    fn detect_dialect_cuda() {
        let src = "__global__ void myKernel(float* d) {}";
        assert_eq!(GpuVerifyBackend::detect_dialect(src), "cuda");
    }

    #[test]
    fn detect_dialect_opencl() {
        let src = "__kernel void myKernel(__global float* d) {}";
        assert_eq!(GpuVerifyBackend::detect_dialect(src), "opencl");
    }

    #[test]
    fn detect_dialect_unknown() {
        let src = "int main() { return 0; }";
        assert_eq!(GpuVerifyBackend::detect_dialect(src), "unknown");
    }

    #[test]
    fn extract_kernel_names_cuda() {
        let src = r#"
__global__ void addKernel(float* a, float* b, float* c) {
    int idx = threadIdx.x;
    c[idx] = a[idx] + b[idx];
}
__global__ void scaleKernel(float* a, float scale) {
    a[threadIdx.x] *= scale;
}
"#;
        let names = GpuVerifyBackend::extract_kernel_names(src);
        assert_eq!(names, vec!["addKernel", "scaleKernel"]);
    }

    #[test]
    fn extract_kernel_names_opencl() {
        let src = r#"
__kernel void vectorAdd(__global float* a, __global float* b, __global float* c) {
    int gid = get_global_id(0);
    c[gid] = a[gid] + b[gid];
}
"#;
        let names = GpuVerifyBackend::extract_kernel_names(src);
        assert_eq!(names, vec!["vectorAdd"]);
    }

    #[test]
    fn extract_kernel_names_empty() {
        let src = "int x = 42;";
        let names = GpuVerifyBackend::extract_kernel_names(src);
        assert!(names.is_empty());
    }

    #[tokio::test]
    async fn parse_string_cuda_creates_goals() {
        let backend = GpuVerifyBackend::new(ProverConfig::default());
        let src = r#"
__global__ void addKernel(float* a, float* b, float* c) {
    int idx = threadIdx.x;
    c[idx] = a[idx] + b[idx];
}
"#;
        let state = backend.parse_string(src).await.unwrap();
        assert_eq!(state.goals.len(), 1);
        assert_eq!(state.goals[0].id, "kernel_addKernel");
        assert!(state.metadata.contains_key("gpuverify_source"));
        assert_eq!(
            state.metadata["gpuverify_dialect"].as_str().unwrap(),
            "cuda"
        );
    }

    #[tokio::test]
    async fn parse_string_no_kernels_fallback() {
        let backend = GpuVerifyBackend::new(ProverConfig::default());
        let src = "int x = 42;";
        let state = backend.parse_string(src).await.unwrap();
        assert_eq!(state.goals.len(), 1);
        assert_eq!(state.goals[0].id, "gpuverify-file");
    }

    #[tokio::test]
    async fn suggest_tactics_returns_five() {
        let backend = GpuVerifyBackend::new(ProverConfig::default());
        let state = ProofState::default();
        let tactics = backend.suggest_tactics(&state, 5).await.unwrap();
        assert_eq!(tactics.len(), 5);
    }

    #[tokio::test]
    async fn search_theorems_filters_by_pattern() {
        let backend = GpuVerifyBackend::new(ProverConfig::default());
        let results = backend.search_theorems("invariant").await.unwrap();
        assert!(results.iter().any(|s| s.contains("invariant")));
        // "requires" and "ensures" should not match "invariant"
        assert!(!results.iter().any(|s| s == "__requires"));
    }

    #[test]
    fn parse_output_success_no_errors() {
        let backend = GpuVerifyBackend::new(ProverConfig::default());
        assert!(backend.parse_output("GPUVerify found no errors\n", ""));
    }

    #[test]
    fn parse_output_failure_race() {
        let backend = GpuVerifyBackend::new(ProverConfig::default());
        assert!(!backend.parse_output("race condition detected in kernel\n", ""));
    }

    #[test]
    fn parse_output_failure_barrier() {
        let backend = GpuVerifyBackend::new(ProverConfig::default());
        assert!(!backend.parse_output("barrier divergence at line 42\n", ""));
    }

    /// Lines from GPUVerify's own source (GPUVerify.py); not run against the
    /// real prover.
    #[test]
    fn verdict_no_message_is_not_a_proof() {
        let backend = GpuVerifyBackend::new(ProverConfig::default());
        assert!(backend.parse_output(
            "Verified: kernel.cl\n- no data races within work groups\n- no barrier divergence\n- no assertion failures\n(but absolutely no warranty provided)\n",
            ""
        ));
        for refuted in [
            "",
            "No defects were found while analysing: kernel.cl\nNotes:\n- Re-run in verification mode to try to prove absence of defects.\n",
            "GPUVerify kernel analyser finished with 0 verified, 10 errors\n",
            "kernel could not be verified\n",
        ] {
            assert!(!backend.parse_output(refuted, ""), "{refuted}");
        }
    }

    #[tokio::test]
    async fn verdict_an_empty_state_is_refused() {
        let backend = GpuVerifyBackend::new(ProverConfig::default());
        let error = backend
            .verify_proof(&ProofState::default())
            .await
            .unwrap_err();
        assert!(error.to_string().contains("no source"), "{error}");
    }
}
