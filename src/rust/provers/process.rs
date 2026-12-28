// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! Running an external prover with a time limit.
//!
//! A prover may hang: on a hard goal, on a malformed file, or because it waits
//! for input. Every run therefore has a deadline, and the process is killed
//! when the run is abandoned, whether by the deadline or because the caller
//! was cancelled. Only the direct child is killed: a wrapper script that does
//! not `exec` its prover can leave it running.

use super::ProverConfig;
use anyhow::{anyhow, Context, Result};
use std::io::{Error, ErrorKind};
use std::path::Path;
use std::process::{Output, Stdio};
use std::time::Duration;
use tokio::io::AsyncWriteExt;
use tokio::process::Command;

/// The deadline for asking a prover its version, however long proofs may take.
pub(crate) fn version_limit(timeout_secs: u64) -> u64 {
    timeout_secs.clamp(1, 30)
}

/// `Command::output` with a deadline.
pub(crate) trait OutputWithin {
    /// Run to completion with nothing on standard input, or kill the process
    /// after `limit_secs` and fail with [`ErrorKind::TimedOut`].
    async fn output_within(&mut self, limit_secs: u64) -> std::io::Result<Output>;
}

impl OutputWithin for Command {
    async fn output_within(&mut self, limit_secs: u64) -> std::io::Result<Output> {
        self.stdin(Stdio::null()).kill_on_drop(true);
        tokio::time::timeout(Duration::from_secs(limit_secs), self.output())
            .await
            .unwrap_or_else(|_| {
                Err(Error::new(
                    ErrorKind::TimedOut,
                    format!("timed out after {limit_secs} seconds"),
                ))
            })
    }
}

/// Run a prover to completion with `input` on its standard input, or kill it
/// after `limit_secs`. The deadline covers writing the input: a prover that
/// never reads would otherwise block a large write for ever.
pub(crate) async fn run(
    prover: &str,
    command: &mut Command,
    input: &str,
    limit_secs: u64,
) -> Result<Output> {
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .kill_on_drop(true)
        .spawn()
        .with_context(|| format!("Failed to spawn {prover}"))?;
    let stdin = child.stdin.take();
    let feed = async {
        if let Some(mut stdin) = stdin {
            // A prover may answer without reading its whole input; its output
            // then decides, not the broken pipe.
            let _ = stdin.write_all(input.as_bytes()).await;
        }
    };
    let (_, output) = tokio::time::timeout(Duration::from_secs(limit_secs), async {
        tokio::join!(feed, child.wait_with_output())
    })
    .await
    .with_context(|| format!("{prover} timed out after {limit_secs} seconds"))?;
    output.with_context(|| format!("Failed to wait for {prover}"))
}

/// The version a prover prints: the first line of standard output, or of
/// standard error when it prints nothing there.
pub(crate) async fn version_line(config: &ProverConfig, flag: &str) -> Result<String> {
    let output = version_output(config, &[flag]).await?;
    Ok(first_line(&output.stdout, &output.stderr))
}

/// The first line a prover prints for `args` that has `name` or "version" in it,
/// in any letter case. For a prover that shows its version only in a banner or
/// its help text.
pub(crate) async fn version_matching(
    config: &ProverConfig,
    args: &[&str],
    name: &str,
) -> Result<String> {
    let output = version_output(config, args).await?;
    Ok(super::verdict::combined(&output)
        .lines()
        .find(|line| {
            let line = line.to_lowercase();
            line.contains(name) || line.contains("version")
        })
        .unwrap_or("unknown")
        .trim()
        .to_string())
}

async fn version_output(config: &ProverConfig, args: &[&str]) -> Result<Output> {
    let program = &config.executable;
    Command::new(program)
        .args(args)
        .output_within(version_limit(config.timeout))
        .await
        .with_context(|| format!("Failed to run {} {}", program.display(), args.join(" ")))
}

fn first_line(preferred: &[u8], other: &[u8]) -> String {
    let text = String::from_utf8_lossy(if preferred.is_empty() {
        other
    } else {
        preferred
    });
    text.lines().next().unwrap_or("unknown").trim().to_string()
}

/// The version `program` prints, or `name@unavailable` when it fails and
/// `name@not-installed` when it cannot be run.
pub(crate) async fn version_or_note(program: &Path, name: &str, timeout_secs: u64) -> String {
    match Command::new(program)
        .arg("--version")
        .output_within(version_limit(timeout_secs))
        .await
    {
        Ok(out) if out.status.success() => String::from_utf8_lossy(&out.stdout).trim().to_string(),
        Ok(out) => format!("{name}@unavailable ({})", out.status),
        Err(_) => format!("{name}@not-installed"),
    }
}

/// Run `command` on `source`, written to `file_name` in a fresh directory, with
/// the configured extra arguments after the path.
pub(crate) async fn check_text(
    prover: &str,
    command: &mut Command,
    file_name: &str,
    source: &str,
    config: &ProverConfig,
) -> Result<Output> {
    let dir = tempfile::Builder::new()
        .prefix("echidna-")
        .tempdir()
        .with_context(|| format!("{prover}: creating the input directory"))?;
    let input = dir.path().join(file_name);
    tokio::fs::write(&input, source)
        .await
        .with_context(|| format!("{prover}: writing the input"))?;
    command
        .arg(&input)
        .args(&config.args)
        .output_within(config.timeout)
        .await
        .map_err(|e| anyhow!("{prover}: binary not runnable: {e}"))
}

#[cfg(test)]
#[cfg(unix)]
mod tests {
    use super::*;
    use crate::core::{Goal, ProofState, Term};
    use crate::provers::{ProverFactory, ProverKind};
    use std::time::Instant;

    /// A stand-in that never answers and never reads its input.
    fn hanging(dir: &std::path::Path) -> std::path::PathBuf {
        let executable = dir.join("prover");
        crate::provers::test_fixture::write_executable(
            &executable,
            "#!/bin/sh\n[ \"$1\" = --echidna-fixture-ready ] && exit 0\n\
             echo $$ >> \"$0.pids\"\nexec sleep 60\n",
        );
        executable
    }

    /// Whether any process the stand-in started is still running. A killed
    /// child stays a zombie until the runtime reaps it.
    fn survivors(executable: &std::path::Path) -> Vec<String> {
        let pids = std::fs::read_to_string(executable.with_extension("pids")).unwrap_or_default();
        let running = |pid: &&str| {
            std::process::Command::new("ps")
                .args(["-o", "stat=", "-p", *pid])
                .output()
                .is_ok_and(|out| {
                    let state = String::from_utf8_lossy(&out.stdout).trim().to_string();
                    !state.is_empty() && !state.starts_with('Z')
                })
        };
        pids.lines().filter(running).map(String::from).collect()
    }

    #[tokio::test]
    async fn a_run_ends_at_its_limit_and_kills_the_process() {
        let dir = tempfile::tempdir().unwrap();
        let executable = hanging(dir.path());
        let started = Instant::now();
        // More than a pipe holds, so that the write blocks too.
        let input = "x".repeat(1 << 20);
        let error = run("P", &mut Command::new(&executable), &input, 1)
            .await
            .unwrap_err();
        assert!(error.to_string().contains("timed out"), "{error}");
        let error = Command::new(&executable)
            .output_within(1)
            .await
            .unwrap_err();
        assert_eq!(error.kind(), ErrorKind::TimedOut);
        assert!(started.elapsed() < Duration::from_secs(10));
        tokio::time::sleep(Duration::from_millis(200)).await;
        assert_eq!(survivors(&executable), Vec::<String>::new());
    }

    /// Every backend, given a prover that hangs: no version check and no
    /// verification may outlive its limit or report a proof.
    #[tokio::test(flavor = "multi_thread")]
    async fn no_backend_waits_for_ever() {
        // These two allow 30 s on top of the limit, for the tools' own start.
        let slow = [ProverKind::LiquidHaskell, ProverKind::Stainless];
        let mut checks = tokio::task::JoinSet::new();
        for kind in ProverKind::all() {
            if slow.contains(&kind) || !ProverFactory::runs_external_binary(kind) {
                continue;
            }
            checks.spawn(async move {
                let dir = tempfile::tempdir().unwrap();
                let executable = hanging(dir.path());
                let backend = ProverFactory::create(
                    kind,
                    ProverConfig {
                        executable: executable.clone(),
                        timeout: 1,
                        ..ProverConfig::default()
                    },
                )
                .unwrap();
                let limit = Duration::from_secs(15);
                let version = tokio::time::timeout(limit, backend.version()).await;
                assert!(version.is_ok(), "{kind:?}: version() waits for ever");

                let built = ProofState {
                    goals: vec![Goal {
                        id: "g".to_string(),
                        target: Term::Const("p".to_string()),
                        hypotheses: vec![],
                    }],
                    ..ProofState::default()
                };
                let parsed = backend.parse_string(sample(kind)).await.ok();
                for state in [Some(built), parsed].into_iter().flatten() {
                    let answer = tokio::time::timeout(limit, backend.verify_proof(&state)).await;
                    let answer = answer
                        .unwrap_or_else(|_| panic!("{kind:?}: verify_proof() waits for ever"));
                    assert!(!matches!(answer, Ok(true)), "{kind:?}: proved by silence");
                }
                tokio::time::sleep(Duration::from_millis(200)).await;
                assert_eq!(survivors(&executable), Vec::<String>::new(), "{kind:?}");
                // Whether the stand-in was reached at all.
                (kind, executable.with_extension("pids").exists())
            });
        }
        let mut unreached = Vec::new();
        while let Some(done) = checks.join_next().await {
            let (kind, reached) = done.unwrap();
            if !reached {
                unreached.push(kind);
            }
        }
        println!("never started a process: {unreached:?}");
    }

    /// A source the backend for `kind` will hand to its prover.
    fn sample(kind: ProverKind) -> &'static str {
        match kind {
            ProverKind::Z3
            | ProverKind::CVC5
            | ProverKind::DReal
            | ProverKind::OpenSmt
            | ProverKind::SmtRat => "(assert false)\n(check-sat)\n",
            ProverKind::MiniSat | ProverKind::Kissat | ProverKind::CaDiCaL => "p cnf 1 1\n1 0\n",
            ProverKind::Prover9 => "formulas(goals).\nq.\nend_of_list.\n",
            ProverKind::Dafny => "lemma L() ensures true {}\n",
            ProverKind::Coq | ProverKind::Rocq => "Theorem t : True.\nProof. exact I. Qed.\n",
            ProverKind::Agda | ProverKind::CubicalAgda => "module M where\n",
            ProverKind::Idris2 => "module Main\n\nx : Nat\nx = 1\n",
            ProverKind::ACL2 | ProverKind::ACL2s => "(defthm a (equal x x))\n",
            _ => "fof(c, conjecture, p).\n",
        }
    }

    /// Guards the rule for code to come: outside this module and the version
    /// probe, no backend runs a process without a limit or leaves it alive.
    #[test]
    fn every_backend_uses_a_limited_run() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/rust/provers");
        let mut faults = Vec::new();
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            // CVC5 keeps one blocking session and kills it when dropped.
            if [
                "process.rs",
                "version_probe.rs",
                "test_fixture.rs",
                "cvc5.rs",
            ]
            .contains(&&*name)
            {
                continue;
            }
            let text = std::fs::read_to_string(&path).unwrap();
            let code = text.split("\n#[cfg(test)]").next().unwrap();
            let code = code.split("\n#[cfg(all(test").next().unwrap();
            let squeezed: String = code.split_whitespace().collect();
            // A process may only be started where it dies with its caller, and
            // only waited for as an argument of `timeout`.
            let count = |call: &str| squeezed.matches(call).count();
            let started = count(".output()") + count(".spawn()");
            if count(".kill_on_drop(true)") < started {
                faults.push(format!("{name}: a process without kill_on_drop"));
            }
            for unlimited in [".output().await", ".status().await", ".wait_with_output()"] {
                if count(unlimited) > 0 {
                    faults.push(format!("{name}: {unlimited}"));
                }
            }
        }
        assert_eq!(faults, Vec::<String>::new());
    }
}
