// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! Running an external prover with a time limit and an output limit.
//!
//! A prover may hang: on a hard goal, on a malformed file, or because it waits
//! for input. Every run therefore has a deadline, and it is killed when it is
//! abandoned, whether by the deadline or because the caller was cancelled.
//!
//! On Unix a prover leads a process group of its own and the whole group is
//! killed, so the prover behind a wrapper script that does not `exec` it goes
//! too. Not reached, unless the prover runs in a [`sandbox`](super::sandbox): a
//! process that moves itself to another group or session, and a helper that
//! closed its output and outlives a prover that ended by itself. Elsewhere only
//! the direct child is killed.
//!
//! A terminal's Ctrl-C reaches only the foreground group, which a prover is
//! not in. A program that runs provers should therefore start
//! [`stop_provers_on_signal`].

use super::sandbox::Command;
use super::{ProverConfig, SandboxMode};
use anyhow::{anyhow, Context, Result};
use std::io::{Error, ErrorKind};
use std::path::Path;
use std::process::{Output, Stdio};
use std::time::Duration;
use tokio::io::{AsyncBufReadExt, AsyncRead, AsyncReadExt, AsyncWriteExt, BufReader};
use tokio::process::{Child, ChildStdin, ChildStdout};

/// The most a prover may write to each of its output streams. A run that
/// writes more is killed and fails: a verdict read from part of an answer
/// could miss the line that refutes it.
pub const MAX_OUTPUT_BYTES: u64 = 64 << 20;

/// The deadline for asking a prover its version, however long proofs may take.
pub(crate) fn version_limit(timeout_secs: u64) -> u64 {
    timeout_secs.clamp(1, 30)
}

/// Kills the process group led by a child when dropped.
///
/// Only a leader that has not been reaped may be guarded: its process id then
/// still names its group and nothing else.
#[derive(Debug)]
pub(crate) struct KillGroup {
    #[cfg(unix)]
    leader: Option<nix::unistd::Pid>,
    /// Dropped after the group has been killed.
    _copies: Vec<super::sandbox::Scratch>,
}

/// The leaders of the groups that are guarded now.
#[cfg(unix)]
static LIVE: std::sync::Mutex<Vec<nix::unistd::Pid>> = std::sync::Mutex::new(Vec::new());

#[cfg(unix)]
fn live() -> std::sync::MutexGuard<'static, Vec<nix::unistd::Pid>> {
    LIVE.lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

#[cfg(unix)]
fn kill_group(leader: nix::unistd::Pid) {
    use nix::sys::signal::{killpg, Signal};
    // It fails only when the whole group has already gone.
    let _ = killpg(leader, Signal::SIGKILL);
}

/// Wait for a signal that ends this program (interrupt, terminate, hang-up),
/// then kill the running provers and exit as the signal would have. A signal
/// that was ignored when the program started, as under `nohup`, stays ignored.
#[cfg(unix)]
pub async fn stop_provers_on_signal() -> std::io::Result<()> {
    use tokio::signal::unix::SignalKind;
    let number = tokio::select! {
        number = received(SignalKind::interrupt()) => number?,
        number = received(SignalKind::terminate()) => number?,
        number = received(SignalKind::hangup()) => number?,
    };
    live().iter().copied().for_each(kill_group);
    super::sandbox::remove_scratch();
    std::process::exit(128 + number)
}

#[cfg(unix)]
async fn received(kind: tokio::signal::unix::SignalKind) -> std::io::Result<i32> {
    let number = kind.as_raw_value();
    if is_ignored(number) {
        std::future::pending::<()>().await;
    }
    tokio::signal::unix::signal(kind)?.recv().await;
    Ok(number)
}

/// Whether this process ignores a signal. Known only where there is a `/proc`
/// like Linux's; elsewhere the answer is no.
#[cfg(unix)]
fn is_ignored(signal: i32) -> bool {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|status| {
            let mask = status.lines().find_map(|l| l.strip_prefix("SigIgn:"))?;
            u64::from_str_radix(mask.trim(), 16).ok()
        })
        .is_some_and(|mask| mask >> (signal - 1) & 1 == 1)
}

impl KillGroup {
    /// Start `command`, with standard input, output and error as given, as the
    /// leader of its own group. Drop the guard before the child: dropping the
    /// child may reap it.
    pub(crate) fn spawn(
        command: &Command,
        [stdin, stdout, stderr]: [Stdio; 3],
    ) -> std::io::Result<(Child, Self)> {
        let (mut command, copies) = command.build()?;
        command.stdin(stdin).stdout(stdout).stderr(stderr);
        command.kill_on_drop(true);
        #[cfg(unix)]
        command.process_group(0);
        let child = command.spawn()?;
        #[cfg(unix)]
        let leader = child
            .id()
            .and_then(|id| i32::try_from(id).ok())
            // hypatia: allow code_safety/from_raw -- wraps a process id, not a pointer
            .map(nix::unistd::Pid::from_raw);
        #[cfg(unix)]
        live().extend(leader);
        let guard = Self {
            #[cfg(unix)]
            leader,
            _copies: copies,
        };
        Ok((child, guard))
    }

    /// The leader has been reaped, so its id may come to name another process.
    #[cfg(unix)]
    fn disarm(mut self) {
        if let Some(leader) = self.leader.take() {
            live().retain(|l| *l != leader);
        }
    }

    #[cfg(not(unix))]
    fn disarm(self) {}
}

#[cfg(unix)]
impl Drop for KillGroup {
    fn drop(&mut self) {
        if let Some(leader) = self.leader {
            kill_group(leader);
            live().retain(|l| *l != leader);
        }
    }
}

tokio::task_local! {
    /// How the programs were confined that this task has started, see [`watched`].
    static CONFINED: std::cell::Cell<Option<SandboxMode>>;
}

/// The result of `run`, and how the programs that it started were confined: the
/// weakest mode, or nothing if it started none.
pub(crate) async fn watched<F: std::future::Future>(run: F) -> (F::Output, Option<SandboxMode>) {
    let watch = async {
        let result = run.await;
        (result, CONFINED.with(std::cell::Cell::get))
    };
    CONFINED.scope(std::cell::Cell::new(None), watch).await
}

/// Run to completion with `input`, or nothing, on standard input. Killed, with
/// its group, after `limit` ([`ErrorKind::TimedOut`]), after `most` bytes on
/// one output stream, and when this future is dropped.
async fn run_group(
    command: &Command,
    input: Option<&str>,
    limit: Duration,
    most: u64,
) -> std::io::Result<Output> {
    let stdin = if input.is_some() {
        Stdio::piped()
    } else {
        Stdio::null()
    };
    let start = std::time::Instant::now();
    let (mut child, group) = KillGroup::spawn(command, [stdin, Stdio::piped(), Stdio::piped()])?;
    // Nobody may be watching.
    let _ =
        CONFINED.try_with(|seen| seen.set(SandboxMode::weakest(seen.get(), Some(command.mode()))));
    // Copying files for it was part of the run.
    let left = limit.saturating_sub(start.elapsed());
    let (stdin, stdout, stderr) = (child.stdin.take(), child.stdout.take(), child.stderr.take());
    let feed = async {
        if let (Some(mut stdin), Some(input)) = (stdin, input) {
            // A prover may answer without reading its whole input; its output
            // then decides, not the broken pipe.
            let _ = stdin.write_all(input.as_bytes()).await;
        }
        Ok(())
    };
    let run = async {
        let ((), stdout, stderr) =
            tokio::try_join!(feed, read_at_most(stdout, most), read_at_most(stderr, most))?;
        // Only now: until here the leader is unreaped, so its id is its group's.
        let status = child.wait().await?;
        Ok(Output {
            status,
            stdout,
            stderr,
        })
    };
    let mut output = tokio::time::timeout(left, run).await.unwrap_or_else(|_| {
        Err(Error::new(
            ErrorKind::TimedOut,
            format!("timed out after {}s", limit.as_secs()),
        ))
    })?;
    group.disarm();
    output.status = command.status(output.status);
    match command.sandbox_failure(&output) {
        Some(error) => Err(error),
        None => Ok(output),
    }
}

async fn read_at_most(
    stream: Option<impl AsyncRead + Unpin>,
    most: u64,
) -> std::io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    if let Some(stream) = stream {
        stream.take(most + 1).read_to_end(&mut bytes).await?;
    }
    if bytes.len() as u64 > most {
        return Err(Error::other(format!("wrote more than {most} bytes")));
    }
    Ok(bytes)
}

/// `Command::output` with nothing on standard input, killed with the group it
/// leads after `limit` ([`ErrorKind::TimedOut`]), when it writes more than
/// [`MAX_OUTPUT_BYTES`], or when this future is dropped.
pub async fn output_within(command: &mut Command, limit: Duration) -> std::io::Result<Output> {
    run_group(command, None, limit, MAX_OUTPUT_BYTES).await
}

/// [`output_within`] as a method, in whole seconds.
pub(crate) trait OutputWithin {
    async fn output_within(&mut self, limit_secs: u64) -> std::io::Result<Output>;
}

impl OutputWithin for Command {
    async fn output_within(&mut self, limit_secs: u64) -> std::io::Result<Output> {
        output_within(self, Duration::from_secs(limit_secs)).await
    }
}

/// Run a prover to completion with `input` on its standard input, under the
/// same limits. The deadline covers writing the input: a prover that never
/// reads would otherwise block a large write for ever.
pub(crate) async fn run(
    prover: &str,
    command: &mut Command,
    input: &str,
    limit_secs: u64,
) -> Result<Output> {
    let limit = Duration::from_secs(limit_secs);
    run_group(command, Some(input), limit, MAX_OUTPUT_BYTES)
        .await
        .map_err(|e| failure(prover, e))
}

/// [`run`] for a prover that takes nothing on standard input.
pub(crate) async fn run_without_input(
    prover: &str,
    command: &mut Command,
    limit_secs: u64,
) -> Result<Output> {
    command
        .output_within(limit_secs)
        .await
        .map_err(|e| failure(prover, e))
}

/// Says "timed out", "wrote more than" or "Failed to execute" in the outermost
/// message, which is the one `outcome::classify_anyhow_error` reads.
fn failure(prover: &str, error: Error) -> anyhow::Error {
    match error.kind() {
        ErrorKind::TimedOut | ErrorKind::Other => anyhow!("{prover} {error}"),
        _ => anyhow::Error::new(error).context(format!("Failed to execute {prover}")),
    }
}

/// A prover that stays alive and answers one command after another.
#[derive(Debug)]
pub(crate) struct Session {
    // Dropped before the child it guards.
    _group: KillGroup,
    _child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Session {
    pub(crate) fn start(command: &mut Command) -> std::io::Result<Self> {
        // Nobody reads standard error: a pipe would fill up and block.
        let streams = [Stdio::piped(), Stdio::piped(), Stdio::null()];
        let (mut child, group) = KillGroup::spawn(command, streams)?;
        let missing = || Error::other("has no standard streams");
        Ok(Self {
            stdin: child.stdin.take().ok_or_else(missing)?,
            stdout: BufReader::new(child.stdout.take().ok_or_else(missing)?),
            _group: group,
            _child: child,
        })
    }

    /// The line a server prints when it is ready.
    pub(crate) async fn first_line(&mut self, prover: &str, limit_secs: u64) -> Result<String> {
        let mut line = String::new();
        let mut stdout = (&mut self.stdout).take(MAX_OUTPUT_BYTES);
        tokio::time::timeout(Duration::from_secs(limit_secs), stdout.read_line(&mut line))
            .await
            .map_err(|_| anyhow!("{prover} timed out after {limit_secs}s"))?
            .map_err(|e| failure(prover, e))?;
        Ok(line)
    }

    async fn exchange(
        &mut self,
        command: &str,
        mut complete: impl FnMut(&str) -> bool,
    ) -> std::io::Result<String> {
        self.stdin.write_all(command.as_bytes()).await?;
        self.stdin.write_all(b"\n").await?;
        self.stdin.flush().await?;
        let mut answer = String::new();
        let mut stdout = (&mut self.stdout).take(MAX_OUTPUT_BYTES);
        loop {
            let start = answer.len();
            if stdout.read_line(&mut answer).await? == 0 {
                return Err(Error::other(if stdout.limit() == 0 {
                    format!("wrote more than {MAX_OUTPUT_BYTES} bytes")
                } else {
                    "ended without answering".to_string()
                }));
            }
            if complete(&answer[start..]) {
                return Ok(answer);
            }
        }
    }
}

/// Send `command` to the session in `slot`, started with `start` when there is
/// none, and read lines until `complete` holds; it is given each new line.
///
/// A session that misses the deadline, fails, or whose caller goes away is
/// killed, not kept: its answer could still arrive and be read as the answer
/// to the next command.
pub(crate) async fn ask(
    prover: &str,
    slot: &tokio::sync::Mutex<Option<Session>>,
    start: impl FnOnce() -> std::io::Result<Session>,
    command: &str,
    limit_secs: u64,
    complete: impl FnMut(&str) -> bool,
) -> Result<String> {
    let mut slot = slot.lock().await;
    let mut session = match slot.take() {
        Some(session) => session,
        None => start().map_err(|e| failure(prover, e))?,
    };
    let limit = Duration::from_secs(limit_secs);
    let answer = tokio::time::timeout(limit, session.exchange(command, complete))
        .await
        .map_err(|_| anyhow!("{prover} timed out after {limit_secs}s"))?
        .map_err(|e| failure(prover, e))?;
    *slot = Some(session);
    Ok(answer)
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
    config
        .command(program)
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
pub(crate) async fn version_or_note(program: &Path, name: &str, config: &ProverConfig) -> String {
    match config
        .command(program)
        .arg("--version")
        .output_within(version_limit(config.timeout))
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
    let dir = super::sandbox::Scratch::new()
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
    use crate::provers::outcome::ProverOutcome;
    use crate::provers::{ProverFactory, ProverKind};
    use std::time::Instant;

    fn plain(program: impl AsRef<std::ffi::OsStr>) -> Command {
        ProverConfig::default().command(program)
    }

    /// A script whose `body` runs with the paths of its own files in `$0`.
    fn script(dir: &std::path::Path, body: &str) -> std::path::PathBuf {
        let executable = dir.join("prover");
        crate::provers::test_fixture::write_executable(
            &executable,
            &format!("#!/bin/sh\n[ \"$1\" = --echidna-fixture-ready ] && exit 0\n{body}\n"),
        );
        executable
    }

    /// A stand-in that never answers and never reads its input: a wrapper that
    /// waits for its prover instead of becoming it with `exec`.
    fn hanging(dir: &std::path::Path) -> std::path::PathBuf {
        script(
            dir,
            "echo $$ >> \"$0.pids\"\nsleep 60 &\necho $! >> \"$0.pids\"\nwait",
        )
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
        let error = run("P", &mut plain(&executable), &input, 1)
            .await
            .unwrap_err();
        assert!(error.to_string().contains("timed out"), "{error}");
        let error = plain(&executable).output_within(1).await.unwrap_err();
        assert_eq!(error.kind(), ErrorKind::TimedOut);
        assert!(started.elapsed() < Duration::from_secs(10));
        tokio::time::sleep(Duration::from_millis(200)).await;
        assert_eq!(survivors(&executable), Vec::<String>::new());
    }

    #[tokio::test]
    async fn a_dropped_run_kills_the_whole_group() {
        let dir = tempfile::tempdir().unwrap();
        let executable = hanging(dir.path());
        let program = executable.clone();
        let started = tokio::spawn(async move { plain(program).output_within(60).await });
        for _ in 0..500 {
            if survivors(&executable).len() == 2 {
                break;
            }
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
        assert_eq!(survivors(&executable).len(), 2, "wrapper and prover run");
        started.abort();
        let _ = started.await;
        tokio::time::sleep(Duration::from_millis(200)).await;
        assert_eq!(survivors(&executable), Vec::<String>::new());
    }

    /// Output up to the limit is kept whole; one byte more fails the run, on
    /// either stream, and does not wait for the prover to end.
    #[tokio::test]
    async fn a_run_fails_when_it_writes_too_much() {
        let dir = tempfile::tempdir().unwrap();
        let executable = script(
            dir.path(),
            "head -c $1 /dev/zero >&$2\n[ $1 -le 5000 ] || sleep 60",
        );
        let limit = Duration::from_secs(20);
        for stream in ["1", "2"] {
            let mut command = plain(&executable);
            let output = run_group(command.args(["5000", stream]), None, limit, 5000)
                .await
                .unwrap();
            assert_eq!(output.stdout.len() + output.stderr.len(), 5000);
            let mut command = plain(&executable);
            let error = run_group(command.args(["5001", stream]), None, limit, 5000)
                .await
                .unwrap_err();
            assert_eq!(error.to_string(), "wrote more than 5000 bytes");
        }
    }

    /// An answer that comes after the deadline must not be read as the answer to
    /// the next command.
    #[tokio::test]
    async fn a_late_session_answer_is_never_read() {
        let dir = tempfile::tempdir().unwrap();
        let executable = script(
            dir.path(),
            "while read -r line; do [ \"$line\" = slow ] && sleep 2; echo \"to $line\"; done",
        );
        let slot = tokio::sync::Mutex::new(None);
        let say = |command: &'static str, limit| {
            let start = || Session::start(&mut plain(&executable));
            ask("P", &slot, start, command, limit, |_| true)
        };
        assert_eq!(say("a", 10).await.unwrap(), "to a\n");
        let error = say("slow", 1).await.unwrap_err();
        assert_eq!(error.to_string(), "P timed out after 1s");
        tokio::time::sleep(Duration::from_millis(1500)).await;
        assert_eq!(say("b", 10).await.unwrap(), "to b\n");
        // Also when the caller goes away instead of waiting.
        let abandoned = tokio::time::timeout(Duration::from_millis(100), say("slow", 60)).await;
        assert!(abandoned.is_err());
        assert_eq!(say("c", 10).await.unwrap(), "to c\n");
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

    /// A prover that cannot be started has said nothing about the proof. Every
    /// backend has to report that as an error: "not proved" would be a verdict.
    #[tokio::test(flavor = "multi_thread")]
    async fn a_prover_that_cannot_start_gives_no_verdict() {
        let mut wrong = Vec::new();
        for kind in ProverKind::all() {
            if !ProverFactory::runs_external_binary(kind) {
                continue;
            }
            let config = ProverConfig {
                executable: "/nonexistent/prover".into(),
                timeout: 5,
                ..ProverConfig::default()
            };
            let backend = ProverFactory::create(kind, config).unwrap();
            let built = ProofState {
                goals: vec![Goal {
                    id: "g".to_string(),
                    target: Term::Const("p".to_string()),
                    hypotheses: vec![],
                }],
                ..ProofState::default()
            };
            let parsed = backend.parse_string(sample(kind)).await.ok();
            for (how, state) in [("built", Some(built)), ("parsed", parsed)] {
                let Some(state) = state else { continue };
                // Without a source these two look only for open goals.
                if how == "built" && matches!(kind, ProverKind::Coq | ProverKind::Lean) {
                    continue;
                }
                match backend.check(&state).await.unwrap() {
                    ProverOutcome::Proved { .. } | ProverOutcome::NoProofFound { .. } => {
                        wrong.push(format!("{kind:?} ({how}): a verdict"));
                    },
                    ProverOutcome::ProverError { detail, .. }
                        if detail.to_lowercase().contains("failed to run")
                            && !detail.contains("No such file") =>
                    {
                        wrong.push(format!("{kind:?} ({how}): no reason in `{detail}`"));
                    },
                    _ => {},
                }
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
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

    /// Guards the rule for code to come: only this module starts a process, so
    /// every run has its limits and its group is killed, and only
    /// `ProverConfig::command` makes one, so none leaves the sandbox out. The
    /// sandbox itself starts one process: the question whether it works.
    #[test]
    fn every_backend_uses_a_limited_run() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/rust/provers");
        let mut faults = Vec::new();
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            if ["process.rs", "sandbox.rs", "test_fixture.rs"].contains(&&*name) {
                continue;
            }
            let text = std::fs::read_to_string(&path).unwrap();
            let code = text.split("\n#[cfg(test)]").next().unwrap();
            let code = code.split("\n#[cfg(all(test").next().unwrap();
            let squeezed: String = code.split_whitespace().collect();
            for start in [".output()", ".spawn()", ".status()", "process::Command"] {
                if squeezed.contains(start) {
                    faults.push(format!("{name}: {start}"));
                }
            }
            // The sandbox would not know it for echidna's own, so what a prover
            // writes there would be lost.
            for made in ["tempdir()", "tempdir_in("] {
                if squeezed.contains(made) {
                    faults.push(format!("{name}: {made} instead of sandbox::Scratch"));
                }
            }
        }
        assert_eq!(faults, Vec::<String>::new());
    }
}
