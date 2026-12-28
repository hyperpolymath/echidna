// SPDX-FileCopyrightText: 2025 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
// SPDX-License-Identifier: MPL-2.0

//! Verification routes: `/api/verify`, `/api/verify_parallel`, `/api/verify_raw` and the SMT passthrough helpers.

use super::{AppError, AppState};
use anyhow::Result;
use axum::extract::State;
use axum::Json;
use echidna::dispatch::IntegrityCheck;
use echidna::provers::smt_verdict::{script_verdict, ScriptVerdict};
use echidna::ProverKind;
use serde::{Deserialize, Serialize};
use tracing::{info, instrument};

/// Verify proof endpoint. Runs the dispatcher's trust pipeline (integrity
/// gate, axiom tracking, trust level), so `valid` is the dispatcher's
/// verdict (owner ruling 2026-12-07). Raw SMT-LIB queries for Z3/CVC5 go to
/// the gated raw route instead.
pub(super) async fn verify_handler(
    State(app_state): State<AppState>,
    Json(req): Json<VerifyRequest>,
) -> Result<Json<VerifyResponse>, AppError> {
    info!("Verify request for prover: {:?}", req.prover);

    // SMT query mode: when users send raw SMT-LIB with (check-sat) to Z3/CVC5,
    // run passthrough evaluation instead of proof-obligation negation semantics.
    if should_passthrough_smt_eval(&req) {
        let Json(raw) = verify_raw_handler(State(app_state), Json(req.clone())).await?;
        let smt_status = extract_smt_status(&raw.stdout);

        // A completed SMT query is not necessarily a discharged obligation.
        // Only unsat closes a query interpreted as the negated obligation.
        let verified =
            raw.valid && script_verdict(&req.content, &raw.stdout) == ScriptVerdict::Discharged;
        let goals_remaining = if verified { 0 } else { 1 };
        let outcome_str = if verified {
            "PROVED"
        } else if raw.timed_out {
            "TIMEOUT"
        } else {
            "NO_PROOF_FOUND"
        };
        return Ok(Json(VerifyResponse {
            valid: verified,
            outcome: outcome_str.to_string(),
            goals_remaining,
            tactics_used: 0,
            mode: Some("smt-query".to_string()),
            smt_status,
            trust_level: None,
        }));
    }

    // Parse errors come back as INVALID_INPUT in `outcome`. The dispatcher's
    // message is not forwarded: it may carry internal paths or prover output.
    let result = app_state
        .dispatcher
        .verify_proof(req.prover, &req.content)
        .await
        .map_err(|e| AppError::VerificationError(e.to_string()))?;

    Ok(Json(VerifyResponse {
        valid: result.verified,
        outcome: result.outcome.status_str().to_string(),
        goals_remaining: result.goals_remaining,
        tactics_used: 0,
        mode: None,
        smt_status: None,
        trust_level: Some(result.trust_level as u8),
    }))
}

/// `/api/verify_parallel` — L2 Chapel parallel dispatch.
///
/// Fans out to multiple prover backends simultaneously (when the `chapel`
/// Cargo feature is compiled in and the Chapel runtime is available).
/// Returns the first successful result through the standard trust pipeline.
/// Falls back to sequential `select_prover` heuristic when Chapel is
/// unavailable. Callers that want a specific prover should use `/api/verify`.
pub(super) async fn verify_parallel_handler(
    State(app_state): State<AppState>,
    Json(req): Json<serde_json::Value>,
) -> Result<Json<serde_json::Value>, AppError> {
    let content = req
        .get("content")
        .and_then(|v| v.as_str())
        .ok_or_else(|| AppError::BadRequest("Missing 'content' field".to_string()))?;

    info!("verify_parallel request ({} bytes)", content.len());

    let result = app_state
        .dispatcher
        .verify_proof_parallel(content)
        .await
        .map_err(|e| AppError::VerificationError(e.to_string()))?;

    Ok(Json(serde_json::json!({
        "valid": result.verified,
        "outcome": result.outcome.status_str(),
        "provers_used": result.provers_used,
        "trust_level": result.trust_level as u8,
        "proof_time_ms": result.proof_time_ms,
        "goals_remaining": result.goals_remaining,
        "cross_checked": result.cross_checked,
        "message": result.message,
    })))
}

/// `/api/verify_raw` — writes the original `content` to a temp file with
/// the right extension for the prover, then invokes the backend binary
/// directly. Bypasses `parse_string`/`export` round-trip entirely — the
/// content you send is the content the prover sees.
///
/// This is the real fix for the parse+export round-trip bug: no
/// information is lost between the wire and the prover binary.
/// The solver gets the dispatcher's time limit, then it and the processes it
/// started are killed.
/// Currently supports: z3, cvc5, coq, lean, agda, idris2, vampire,
/// eprover. Other provers fall through to the legacy verify_handler path.
#[instrument(skip(app_state, req))]
pub(super) async fn verify_raw_handler(
    State(app_state): State<AppState>,
    Json(req): Json<VerifyRequest>,
) -> Result<Json<VerifyRawResponse>, AppError> {
    use tokio::process::Command;

    info!("Verify_raw request for prover: {:?}", req.prover);

    if req.content.trim().is_empty() {
        return Ok(Json(VerifyRawResponse::no_answer(
            "empty content".to_string(),
        )));
    }

    type Interpret = fn(i32, &str, &str) -> (bool, String);
    let (ext, args, interpret): (&str, Vec<String>, Interpret) = match req.prover {
        echidna::provers::ProverKind::Z3 => {
            ("smt2", vec!["-smt2".to_string()], |rc, stdout, _stderr| {
                let produced = stdout.contains("sat")
                    || stdout.contains("unsat")
                    || stdout.contains("unknown");
                (rc == 0 && produced, format!("exit={} smt-output", rc))
            })
        },
        echidna::provers::ProverKind::CVC5 => ("smt2", vec![], |rc, stdout, _stderr| {
            let produced =
                stdout.contains("sat") || stdout.contains("unsat") || stdout.contains("unknown");
            (rc == 0 && produced, format!("exit={} smt-output", rc))
        }),
        echidna::provers::ProverKind::Coq => {
            ("v", vec!["-q".to_string()], |rc, _stdout, _stderr| {
                (rc == 0, format!("exit={}", rc))
            })
        },
        echidna::provers::ProverKind::Lean => ("lean", vec![], |rc, _stdout, _stderr| {
            (rc == 0, format!("exit={}", rc))
        }),
        echidna::provers::ProverKind::Agda => ("agda", vec![], |rc, _stdout, _stderr| {
            (rc == 0, format!("exit={}", rc))
        }),
        echidna::provers::ProverKind::Idris2 => (
            "idr",
            vec!["--check".to_string()],
            |rc, _stdout, _stderr| (rc == 0, format!("exit={}", rc)),
        ),
        echidna::provers::ProverKind::Vampire => (
            "p",
            vec!["--mode".to_string(), "casc".to_string()],
            |rc, stdout, _stderr| {
                let theorem = stdout.contains("SZS status Theorem")
                    || stdout.contains("SZS status Unsatisfiable");
                (rc == 0 || theorem, "szs-status".to_string())
            },
        ),
        echidna::provers::ProverKind::EProver => (
            "p",
            vec!["--auto-schedule".to_string()],
            |rc, stdout, _stderr| {
                let theorem = stdout.contains("SZS status Theorem")
                    || stdout.contains("SZS status Unsatisfiable")
                    || stdout.contains("SZS status ContradictoryAxioms");
                (rc == 0 && theorem, "szs-status".to_string())
            },
        ),
        _ => {
            return Ok(Json(VerifyRawResponse::no_answer(format!(
                "verify_raw not yet implemented for {:?} — use /api/verify",
                req.prover
            ))));
        },
    };

    // The raw route keeps its input unchanged but runs only a verified
    // binary: the path the integrity checker hashed (owner ruling
    // 2026-12-07). The arms above match each prover's default executable.
    // An in-process backend has no binary to run raw, so only a verified
    // external binary passes here.
    let IntegrityCheck::Binary(program) = app_state.dispatcher.check_integrity(req.prover).await
    else {
        return Ok(Json(VerifyRawResponse::no_answer(format!(
            "solver integrity check failed for {:?}: no pinned, verified binary",
            req.prover
        ))));
    };

    // Write content to a temp file with the right extension.
    // The directory is this request's own: the file name is fixed, so a
    // shared one would hand one client's proof to another client's solver.
    let tmp = match tempfile::Builder::new()
        .prefix("echidna_verify_raw_")
        .tempdir()
    {
        Ok(dir) => dir,
        Err(e) => {
            return Ok(Json(VerifyRawResponse::no_answer(format!(
                "tmpdir create failed: {}",
                e
            ))));
        },
    };
    let tmpdir = tmp.path();
    let filename = format!("Input.{}", ext);
    let path = tmpdir.join(&filename);
    if let Err(e) = tokio::fs::write(&path, req.content.as_bytes()).await {
        return Ok(Json(VerifyRawResponse::no_answer(format!(
            "write failed: {}",
            e
        ))));
    }

    // Run the prover. cd to tmpdir for provers that care about module
    // name = filename (agda, coq, idris2, lean).
    let mut cmd = Command::new(&program);
    cmd.current_dir(tmpdir);
    for arg in &args {
        cmd.arg(arg);
    }
    cmd.arg(&filename);

    let limit = app_state.dispatcher.time_limit();
    let output_result = run_limited(&mut cmd, limit).await;
    // Best-effort cleanup; ignore errors.
    drop(tmp);

    match output_result {
        Ok(None) => Ok(Json(VerifyRawResponse {
            timed_out: true,
            ..VerifyRawResponse::no_answer(format!(
                "stopped at the time limit of {} s",
                limit.as_secs()
            ))
        })),
        Ok(Some(output)) => {
            let exit_code = output.status.code().unwrap_or(-1);
            let stdout = String::from_utf8_lossy(&output.stdout).to_string();
            let stderr = String::from_utf8_lossy(&output.stderr).to_string();
            let (valid, message) = interpret(exit_code, &stdout, &stderr);
            Ok(Json(VerifyRawResponse {
                valid,
                exit_code,
                stdout: stdout.chars().take(1024).collect(),
                stderr: stderr.chars().take(1024).collect(),
                message,
                timed_out: false,
            }))
        },
        Err(e) => Ok(Json(VerifyRawResponse::no_answer(format!(
            "spawn failed: {} ({})",
            e,
            program.display()
        )))),
    }
}

/// Run `cmd` for at most `limit`. `None` means it was stopped at the limit.
///
/// The solver leads a process group of its own, and the whole group is killed
/// at the limit or when this future is dropped (the client went away), so
/// helpers it started do not outlive it. A process that moves itself to
/// another group or session is not reached.
async fn run_limited(
    cmd: &mut tokio::process::Command,
    limit: std::time::Duration,
) -> std::io::Result<Option<std::process::Output>> {
    cmd.stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .kill_on_drop(true);
    #[cfg(unix)]
    cmd.process_group(0);
    let child = cmd.spawn()?;
    #[cfg(unix)]
    let pid = child.id();
    let run = child.wait_with_output();
    tokio::pin!(run);
    // Declared after `run`, so dropped before it: the group is signalled while
    // its leader is unreaped or a helper still holds a pipe, so the id is still
    // this group's.
    #[cfg(unix)]
    let mut group = KillGroup(pid);
    match tokio::time::timeout(limit, &mut run).await {
        Ok(output) => {
            #[cfg(unix)]
            group.disarm();
            output.map(Some)
        },
        Err(_) => Ok(None),
    }
}

/// Kills the process group led by this process id when dropped.
#[cfg(unix)]
struct KillGroup(Option<u32>);

#[cfg(unix)]
impl KillGroup {
    fn disarm(&mut self) {
        self.0 = None;
    }
}

#[cfg(unix)]
impl Drop for KillGroup {
    fn drop(&mut self) {
        use nix::{sys::signal, unistd::Pid};
        if let Some(pid) = self.0.and_then(|p| i32::try_from(p).ok()) {
            // It fails only when the whole group has already gone.
            let _ = signal::killpg(Pid::from_raw(pid), signal::Signal::SIGKILL);
        }
    }
}

fn should_passthrough_smt_eval(req: &VerifyRequest) -> bool {
    matches!(req.prover, ProverKind::Z3 | ProverKind::CVC5)
        && req.content.to_ascii_lowercase().contains("(check-sat")
}

fn extract_smt_status(text: &str) -> Option<String> {
    // Result tokens are case-sensitive, standalone SMT-LIB responses.
    // A satisfiable or unknown query prevents an aggregate proof claim.
    let statuses: Vec<_> = text
        .lines()
        .map(str::trim)
        .filter(|line| matches!(*line, "sat" | "unsat" | "unknown"))
        .collect();
    ["sat", "unknown", "unsat"]
        .into_iter()
        .find(|status| statuses.contains(status))
        .map(str::to_owned)
}

// ========== Request/Response Types ==========

#[derive(Clone, Deserialize)]
pub(super) struct VerifyRequest {
    prover: ProverKind,
    content: String,
}

#[derive(Serialize)]
pub(super) struct VerifyResponse {
    /// The verdict: the dispatcher verified the proof, so the prover proved
    /// it and the trust level meets the configured minimum. A `PROVED`
    /// outcome with `valid: false` means the trust level fell short, for
    /// example because the solver binary failed the integrity gate.
    valid: bool,
    /// Typed outcome from the primary prover — one of PROVED, NO_PROOF_FOUND,
    /// INVALID_INPUT, UNSUPPORTED_FEATURE, TIMEOUT, INCONSISTENT_PREMISES,
    /// PROVER_ERROR, SYSTEM_ERROR.
    outcome: String,
    goals_remaining: usize,
    /// Always 0: the dispatch pipeline does not report tactic counts.
    tactics_used: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    mode: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    smt_status: Option<String>,
    /// The dispatcher's trust level (1-5); absent in SMT query mode.
    #[serde(skip_serializing_if = "Option::is_none")]
    trust_level: Option<u8>,
}

/// Raw-content verification response. Skips `parse_string`/`export` round
/// trip and invokes the prover binary directly on the supplied content.
#[derive(Serialize)]
pub(super) struct VerifyRawResponse {
    valid: bool,
    exit_code: i32,
    stdout: String,
    stderr: String,
    message: String,
    /// The solver was stopped at the time limit. For `/api/verify`; the raw
    /// route says so in `message`.
    #[serde(skip)]
    timed_out: bool,
}

impl VerifyRawResponse {
    /// The solver gave no answer: it was not run, or was stopped.
    fn no_answer(message: String) -> Self {
        Self {
            valid: false,
            exit_code: -1,
            stdout: String::new(),
            stderr: String::new(),
            message,
            timed_out: false,
        }
    }
}

#[cfg(test)]
#[cfg(target_os = "linux")]
mod raw_time_limit_tests {
    use super::*;
    use crate::server::state_for_tests;
    use std::path::Path;
    use std::time::{Duration, Instant};

    const LIMIT_SECS: u64 = 1;

    /// Server state whose pinned `z3` is the shell script `body`.
    fn state(dir: &Path, body: &str) -> AppState {
        let z3 = dir.join("z3");
        let source = dir.join("z3.source");
        std::fs::write(&source, format!("#!/bin/sh\n{body}")).unwrap();
        // Copied by a child process: this one never holds the script open for
        // writing, so a solver another test starts cannot make it "busy".
        let copy = std::process::Command::new("/bin/sh")
            .args(["-c", "cp \"$1\" \"$2\" && chmod 755 \"$2\"", "sh"])
            .args([&source, &z3])
            .status()
            .unwrap();
        assert!(copy.success());
        state_for_tests(&z3, LIMIT_SECS)
    }

    fn request() -> VerifyRequest {
        VerifyRequest {
            prover: ProverKind::Z3,
            content: "(declare-const p Bool)\n(assert (and p (not p)))\n(check-sat)\n".into(),
        }
    }

    /// A solver that never answers and has started a helper that never ends.
    /// Both write their process ids to `pids`.
    fn hanging(dir: &Path) -> String {
        format!(
            "sleep 30 &\necho \"$$ $!\" > '{0}/pids.new'\nmv '{0}/pids.new' '{0}/pids'\nwait\n",
            dir.display()
        )
    }

    /// Running, and not merely waiting to be reaped.
    fn alive(pid: &str) -> bool {
        std::fs::read_to_string(format!("/proc/{pid}/stat"))
            .ok()
            .and_then(|s| s.rsplit(')').next()?.trim().chars().next())
            .is_some_and(|state| state != 'Z')
    }

    async fn assert_all_stopped(dir: &Path) {
        let pids = std::fs::read_to_string(dir.join("pids")).unwrap();
        let pids: Vec<&str> = pids.split_whitespace().collect();
        assert_eq!(pids.len(), 2, "{pids:?}");
        for _ in 0..100 {
            if !pids.iter().any(|p| alive(p)) {
                return;
            }
            tokio::time::sleep(Duration::from_millis(20)).await;
        }
        let left: Vec<_> = pids.iter().map(|p| (p, alive(p))).collect();
        panic!("solver processes still running (solver, helper): {left:?}");
    }

    #[tokio::test]
    async fn a_hanging_solver_is_stopped_with_its_children() {
        let dir = tempfile::tempdir().unwrap();
        let app = state(dir.path(), &hanging(dir.path()));
        let start = Instant::now();
        let Ok(Json(r)) = verify_raw_handler(State(app), Json(request())).await else {
            panic!("the raw route must answer, not fail");
        };
        assert!(start.elapsed() < Duration::from_secs(LIMIT_SECS + 5));
        assert!(!r.valid);
        assert_eq!(r.exit_code, -1);
        assert!(r.message.contains("time limit"), "{}", r.message);
        assert_all_stopped(dir.path()).await;
    }

    #[tokio::test]
    async fn a_dropped_request_stops_the_solver_and_its_children() {
        let dir = tempfile::tempdir().unwrap();
        let app = state(dir.path(), &hanging(dir.path()));
        let run = tokio::spawn(verify_raw_handler(State(app), Json(request())));
        for _ in 0..200 {
            if dir.path().join("pids").exists() {
                break;
            }
            tokio::time::sleep(Duration::from_millis(2)).await;
        }
        run.abort();
        let _ = run.await;
        assert_all_stopped(dir.path()).await;
    }

    #[tokio::test]
    async fn verify_reports_the_time_limit_as_a_timeout() {
        let dir = tempfile::tempdir().unwrap();
        let app = state(dir.path(), &hanging(dir.path()));
        let Ok(Json(r)) = verify_handler(State(app), Json(request())).await else {
            panic!("the route must answer, not fail");
        };
        assert!(!r.valid);
        assert_eq!(r.outcome, "TIMEOUT");
    }

    #[tokio::test]
    async fn an_answer_in_time_is_unchanged() {
        let dir = tempfile::tempdir().unwrap();
        let app = state(dir.path(), "echo unsat\necho note >&2\n");
        let Ok(Json(r)) = verify_raw_handler(State(app), Json(request())).await else {
            panic!("the raw route must answer, not fail");
        };
        assert_eq!(
            serde_json::to_value(&r).unwrap(),
            serde_json::json!({
                "valid": true, "exit_code": 0, "stdout": "unsat\n", "stderr": "note\n",
                "message": "exit=0 smt-output",
            })
        );
    }
}
