// SPDX-License-Identifier: MPL-2.0

//! Running a prover where it can do no harm.
//!
//! A prover reads files that anyone may have written, and many of them can
//! run programs. [`Command`] is the only command that `process` starts. Unless its
//! configuration says otherwise it runs under bubblewrap, in namespaces of its
//! own, where a prover
//!
//! * reaches no network and sees no process outside;
//! * finds no file but the system's programs and libraries, the directory where
//!   this prover is installed for one user, and what its command names: the proof
//!   file with its directory, the library paths, the project root. All of these
//!   are read-only, except a [`Scratch`], where echidna puts what it makes for a
//!   run;
//! * can write beside the proof and in the project all the same, as Agda, PVS
//!   and Lake do: it sees a copy of those directories in their place, which goes
//!   when the run ends. A directory of more than `MOST_FILES` entries or
//!   `MOST_BYTES` is not copied, but shown read-only;
//! * has a home directory and a `/tmp` that are empty otherwise and vanish with
//!   it;
//! * is given the environment variables that provers use and no others, so
//!   that no token or password reaches it;
//! * is killed with everything it started when the run is abandoned.
//!
//! Memory and processor time are not limited.
//!
//! There is no podman mode: a container goes on when the client that started
//! it is killed.

use super::{ProverConfig, SandboxMode};
use std::collections::BTreeMap;
use std::ffi::{OsStr, OsString};
use std::io::{Error, ErrorKind, Read, Result, Write};
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::ExitStatus;
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

/// Set to `none` or `off`, provers of this process are not confined unless their
/// configuration asks for it. Set to `bwrap` or anything else, all are, whatever
/// their configuration says.
pub const SANDBOX_VARIABLE: &str = "ECHIDNA_SANDBOX";

/// How the error begins when a prover is not started for want of a sandbox.
pub(crate) const NO_SANDBOX: &str = "no sandbox can be made here";

/// `1` where only programs with a profile may make user namespaces, as on Ubuntu
/// since 24.04.
const APPARMOR_RULE: &str = "/proc/sys/kernel/apparmor_restrict_unprivileged_userns";

/// What every prover may read: programs, libraries and their data.
const SYSTEM: [&str; 9] = [
    "/usr", "/bin", "/sbin", "/lib", "/lib32", "/lib64", "/opt", "/nix", "/gnu",
];

/// The directories of `/etc` that hold settings of programs, by how their names
/// begin. Of the files there a prover sees those that every user may read.
const SETTINGS: [&str; 9] = [
    "alternatives",
    "ld.so.conf.d",
    "java",
    "fonts",
    "ocamlfind",
    "opam",
    "mono",
    "ghc",
    "why3",
];

/// Where provers installed for one user keep their programs and libraries, in the
/// home directory, and how the names of the programs begin that need them. Nobody
/// else is shown them: they may hold a user's own work. Other installations are
/// found by the program's path.
const INSTALLED: [(&str, &[&str]); 10] = [
    (".idris2", &["idris2"]),
    (".agda", &["agda"]),
    (".config/agda", &["agda"]),
    (".local/share/agda", &["agda"]),
    (".cabal/store", &["agda"]),
    (".cabal/share", &["agda"]),
    (".elan", &["lean", "lake"]),
    (".isabelle", &["isabelle"]),
    (".dotnet", &["dafny", "boogie", "dotnet"]),
    (".nix-profile", &[""]),
];

/// The environment variables a prover is given, with those of the locale (`LC_…`).
/// Whole names: `LANGCHAIN_API_KEY` begins with `LANG`.
const VARIABLES: [&str; 60] = [
    "PATH",
    "LANG",
    "LANGUAGE",
    "TZ",
    "USER",
    "LOGNAME",
    "TERM",
    "LD_LIBRARY_PATH",
    "OPAMROOT",
    "OPAMSWITCH",
    "OPAM_SWITCH_PREFIX",
    "OCAMLPATH",
    "OCAMLLIB",
    "OCAMLRUNPARAM",
    "OCAMLFIND_CONF",
    "CAML_LD_LIBRARY_PATH",
    "COQBIN",
    "COQLIB",
    "COQCORELIB",
    "COQPATH",
    "ROCQBIN",
    "ROCQLIB",
    "ROCQPATH",
    "LEAN_PATH",
    "LEAN_SRC_PATH",
    "LEAN_SYSROOT",
    "LAKE_HOME",
    "ELAN_HOME",
    "ELAN_TOOLCHAIN",
    "AGDA_DIR",
    "Agda_datadir",
    "IDRIS2_PREFIX",
    "IDRIS2_PATH",
    "IDRIS2_PACKAGE_PATH",
    "IDRIS2_DATA",
    "IDRIS2_LIBS",
    "IDRIS2_CG",
    "ISABELLE_HOME",
    "ISABELLE_HOME_USER",
    "ISABELLE_TOOL",
    "ISABELLE_JDK_HOME",
    "HOLDIR",
    "HOLLIGHT_DIR",
    "MIZFILES",
    "ACL2",
    "ACL2_SYSTEM_BOOKS",
    "ACL2_PROJECTS",
    "PVSPATH",
    "PVS_LIBRARY_PATH",
    "FSTAR_HOME",
    "DOTNET_ROOT",
    "JAVA_HOME",
    "GHC_PACKAGE_PATH",
    "WHY3CONFIG",
    "WHY3LIB",
    "WHY3DATA",
    "CRYPTOVERIF_LIB",
    "MAUDE_LIB",
    "TWELFDIR",
    "HOL_LIGHT_DIR",
];

/// The largest directory that is copied for a prover.
const MOST_FILES: u64 = 5_000;
const MOST_BYTES: u64 = 64 << 20;

/// A prover's command line, with how it is to be confined.
#[derive(Debug)]
pub struct Command {
    command: std::process::Command,
    mode: SandboxMode,
    /// Paths to show because the configuration has them, or because the
    /// prover's input names them.
    configured: Vec<PathBuf>,
    project: Option<PathBuf>,
    /// For making the copies it works on.
    limit: Duration,
    in_input: Vec<PathBuf>,
}

impl Command {
    /// The command `program`, confined as `config` says.
    ///
    /// Its locale is always the same. Tamarin stops at the first `∀` that it
    /// writes in the locale of a container or a server, and in a user's language
    /// a prover may word its verdict in a way that no backend reads.
    pub fn new(program: impl AsRef<OsStr>, config: &ProverConfig) -> Self {
        let configured = config.library_paths.iter().chain(&config.project_root);
        let mut command = std::process::Command::new(program);
        command.env("LC_ALL", "C.UTF-8").env_remove("LANGUAGE");
        Self {
            command,
            mode: config.sandbox.in_effect(),
            configured: configured.cloned().collect(),
            project: config
                .project_root
                .as_ref()
                .and_then(|root| std::path::absolute(root).ok()),
            limit: Duration::from_secs(config.timeout),
            in_input: Vec::new(),
        }
    }

    pub fn arg(&mut self, arg: impl AsRef<OsStr>) -> &mut Self {
        self.command.arg(arg);
        self
    }

    pub fn args(&mut self, args: impl IntoIterator<Item = impl AsRef<OsStr>>) -> &mut Self {
        self.command.args(args);
        self
    }

    pub fn env(&mut self, name: impl AsRef<OsStr>, value: impl AsRef<OsStr>) -> &mut Self {
        self.command.env(name, value);
        self
    }

    /// Say that the prover's input names `path`, which no argument does. In a
    /// sandbox it would not find it otherwise.
    pub fn input_names(&mut self, path: impl Into<PathBuf>) -> &mut Self {
        self.in_input.push(path.into());
        self
    }

    pub fn current_dir(&mut self, dir: impl AsRef<Path>) -> &mut Self {
        self.command.current_dir(dir);
        self
    }

    /// The command to start, with the copies it works on. Drop these when it has
    /// ended.
    pub(crate) fn build(&self) -> Result<(tokio::process::Command, Vec<Scratch>)> {
        let (command, copies) = match self.mode {
            SandboxMode::None => (copy(&self.command), Vec::new()),
            SandboxMode::Bwrap => aside(|| confine(self, bwrap()?))?,
        };
        Ok((command.into(), copies))
    }

    pub(crate) fn mode(&self) -> SandboxMode {
        self.mode
    }

    /// The status a prover ended with. Bubblewrap reports one that crashed as
    /// 128 and the signal; without it the status has the signal itself.
    pub(crate) fn status(&self, reported: ExitStatus) -> ExitStatus {
        use nix::sys::signal::Signal::{SIGABRT, SIGBUS, SIGFPE, SIGILL, SIGSEGV};
        let crashes = [SIGILL, SIGABRT, SIGBUS, SIGFPE, SIGSEGV].map(|signal| signal as i32);
        let crash = reported.code().and_then(|code| code.checked_sub(128));
        match crash.filter(|signal| crashes.contains(signal)) {
            // hypatia: allow code_safety/from_raw -- wraps a wait status, not a pointer
            Some(signal) if self.mode == SandboxMode::Bwrap => ExitStatus::from_raw(signal),
            _ => reported,
        }
    }

    /// Whether a run that ended like this was never the prover's: its sandbox
    /// could not be made. That says nothing about the proof.
    pub(crate) fn sandbox_failure(&self, output: &std::process::Output) -> Option<Error> {
        let first = String::from_utf8_lossy(&output.stderr);
        let first = first.lines().next().unwrap_or_default();
        (self.mode == SandboxMode::Bwrap
            && !output.status.success()
            && first.starts_with("bwrap: "))
        .then(|| {
            Error::other(format!(
                "was not started, because its sandbox failed: {first}"
            ))
        })
    }
}

/// Do something that takes time, without keeping other tasks of the runtime
/// waiting where it has more than one thread.
fn aside<T>(work: impl FnOnce() -> T) -> T {
    use tokio::runtime::{Handle, RuntimeFlavor};
    match Handle::try_current().map(|runtime| runtime.runtime_flavor()) {
        Ok(RuntimeFlavor::MultiThread) => tokio::task::block_in_place(work),
        _ => work(),
    }
}

/// `std::process::Command` has no `clone`.
fn copy(command: &std::process::Command) -> std::process::Command {
    let mut copy = std::process::Command::new(command.get_program());
    copy.args(command.get_args());
    for (name, value) in command.get_envs() {
        match value {
            Some(value) => copy.env(name, value),
            None => copy.env_remove(name),
        };
    }
    if let Some(dir) = command.get_current_dir() {
        copy.current_dir(dir);
    }
    copy
}

/// Bubblewrap, if this machine lets it confine a program. Asked once.
fn bwrap() -> Result<&'static Path> {
    static FOUND: OnceLock<std::result::Result<PathBuf, String>> = OnceLock::new();
    FOUND
        .get_or_init(|| {
            let bwrap = find(OsStr::new("bwrap"), Path::new("/"))
                .map_err(|_| "install bubblewrap: there is no program `bwrap`".to_string())?;
            // The one program that is certain to be there is bubblewrap itself.
            let mut probe = Command::new(&bwrap, &ProverConfig::default());
            let probe = confine(probe.arg("--version"), &bwrap)
                .and_then(|(mut probe, _)| probe.output())
                .map_err(|e| e.to_string())?;
            if probe.status.success() {
                Ok(bwrap)
            } else {
                let needs_profile =
                    std::fs::read_to_string(APPARMOR_RULE).is_ok_and(|on| on.trim() == "1");
                let said = String::from_utf8_lossy(&probe.stderr);
                Err(refusal(said.trim(), needs_profile))
            }
        })
        .as_deref()
        .map_err(|why| Error::other(format!("{NO_SANDBOX}: {why}")))
}

/// Why bubblewrap could not make a sandbox, with what helps.
///
/// A container hides parts of `/proc`, and then the kernel allows no new one in
/// it. Going without is no way out: Lean finds its library with `/proc`, and
/// without it a right proof is reported as a wrong one.
fn refusal(said: &str, needs_profile: bool) -> String {
    if said.contains("mount proc") {
        format!("{said}. In a container, start it with `--security-opt 'unmask=/proc/*'`")
    } else if needs_profile {
        format!(
            "{said}. This system allows a sandbox only to programs with an AppArmor profile; \
             docs/wikis/Troubleshooting.md says how to give bubblewrap one"
        )
    } else {
        said.to_string()
    }
}

/// `program` as a path, found as the system would find it.
fn find(program: &OsStr, cwd: &Path) -> Result<PathBuf> {
    let missing = || {
        Error::new(
            ErrorKind::NotFound,
            format!("{}: No such file or directory", program.display()),
        )
    };
    let path = Path::new(program);
    if path.components().count() > 1 {
        let path = cwd.join(path);
        return path.exists().then_some(path).ok_or_else(missing);
    }
    std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
        .map(|dir| dir.join(path))
        .find(|path| {
            nix::unistd::access(path, nix::unistd::AccessFlags::X_OK).is_ok() && path.is_file()
        })
        .ok_or_else(missing)
}

/// How a file or directory is shown. The later ones allow more.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum View {
    ReadOnly,
    /// A directory the prover may write in, but it is a copy.
    Copy,
    Writable,
}

/// The files and directories a prover is shown. In order, a directory comes
/// before what is in it.
struct Shown {
    views: BTreeMap<PathBuf, View>,
    home: PathBuf,
    temp: PathBuf,
}

impl Shown {
    /// Too much to show because one file in it was named.
    fn is_broad(&self, dir: &Path) -> bool {
        self.home.starts_with(dir)
            || self.temp.starts_with(dir)
            || Path::new("/tmp").starts_with(dir)
    }

    fn add(&mut self, path: &Path, view: View) {
        if SYSTEM.iter().any(|dir| path.starts_with(dir)) {
            return;
        }
        let view = if is_scratch(path) {
            View::Writable
        } else {
            view
        };
        let shown = self.views.entry(path.to_path_buf()).or_insert(view);
        *shown = view.max(*shown);
    }

    /// Show what an argument names: a directory, or a file with the files
    /// beside it, which it may import.
    fn name(&mut self, path: &Path, view: View) {
        let Ok(real) = path.canonicalize() else {
            // A file that the prover is to write.
            if let Some(dir) = path
                .parent()
                .filter(|dir| dir.is_dir() && !self.is_broad(dir))
            {
                self.add(dir, view);
            }
            return;
        };
        for path in [path, &real] {
            if path.is_dir() {
                if !self.is_broad(path) {
                    self.add(path, view);
                }
            } else if let Some(dir) = path.parent() {
                self.add(if self.is_broad(dir) { path } else { dir }, view);
            }
        }
    }

    fn installed(&mut self, dir: &Path) {
        if let Ok(real) = dir.canonicalize() {
            self.add(dir, View::ReadOnly);
            self.add(&real, View::ReadOnly);
        }
    }

    /// Show a program with its installation: for `<prefix>/bin/prover`, all of
    /// `<prefix>`. Not for a hidden directory of the home directory: `~/.cargo`
    /// and `~/.cabal` also hold the passwords for their registries.
    fn program(&mut self, program: &Path) {
        let real = program.canonicalize().unwrap_or_else(|_| program.into());
        for path in [program, &real] {
            let Some(dir) = path.parent() else { continue };
            let prefix = dir.parent().filter(|prefix| {
                let hidden = prefix.strip_prefix(&self.home).is_ok_and(|below| {
                    below.components().count() == 1 && below.to_string_lossy().starts_with('.')
                });
                dir.ends_with("bin") && !self.is_broad(prefix) && !hidden
            });
            self.name(path, View::ReadOnly);
            if let Some(prefix) = prefix {
                self.add(prefix, View::ReadOnly);
            } else if dir.ends_with(".local/bin") {
                self.add(&dir.with_file_name("lib"), View::ReadOnly);
            }
        }
    }
}

/// The entries of [`INSTALLED`] that this program needs.
fn installations(program: &Path) -> impl Iterator<Item = &'static str> {
    let name = program.file_name().unwrap_or_default().to_string_lossy();
    let name = name.to_ascii_lowercase();
    INSTALLED
        .into_iter()
        .filter(move |(_, programs)| programs.iter().any(|start| name.starts_with(start)))
        .map(|(dir, _)| dir)
}

/// Whether an entry of `/etc` is shown.
fn is_setting(path: &Path) -> bool {
    use std::os::unix::fs::PermissionsExt;
    let Ok(entry) = path.metadata() else {
        return false;
    };
    let everyone = entry.permissions().mode() & 0o004 != 0;
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    everyone && (entry.is_file() || SETTINGS.iter().any(|known| name.starts_with(known)))
}

/// Show a copy of the settings in `etc`: the files themselves, and the directories by
/// mounting them there. A mount for each file, of which there may be a hundred, would
/// take longer than all the rest, and mounts of several sandboxes wait for each other.
fn settings(etc: &Path, confined: &mut std::process::Command) -> Result<Scratch> {
    let copy = Scratch::new()?;
    confined.arg("--bind").arg(copy.path()).arg(etc);
    let all = std::fs::read_dir(etc).into_iter().flatten().flatten();
    for entry in all.filter(|entry| is_setting(&entry.path())) {
        let (path, own) = (entry.path(), copy.path().join(entry.file_name()));
        if path.is_dir() {
            std::fs::create_dir(own)?;
            confined.arg("--ro-bind-try").arg(&path).arg(&path);
        } else if path
            .canonicalize()
            .is_ok_and(|real| real.starts_with("/proc"))
        {
            // `mtab` is about the process that reads it.
            std::os::unix::fs::symlink(std::fs::read_link(&path)?, own)?;
        } else {
            match std::fs::copy(&path, own) {
                // It was replaced just now.
                Err(e) if e.kind() == ErrorKind::NotFound => {},
                copied => _ = copied?,
            }
        }
    }
    Ok(copy)
}

/// Whether a prover is given this environment variable.
fn is_passed(name: &str) -> bool {
    VARIABLES.contains(&name) || name.starts_with("LC_")
}

/// The paths in an argument such as `file`, `-I/dir`, `--lib=dir` or `a:/b`.
fn paths_in(argument: &OsStr, cwd: &Path) -> Vec<PathBuf> {
    let text = argument.to_string_lossy();
    let after_equals = text.split_once('=').map(|(_, value)| value);
    let from_slash = text.find('/').map(|at| &text[at..]);
    [Some(&*text), after_equals, from_slash]
        .into_iter()
        .flatten()
        .flat_map(|part| part.split(':').chain([part]))
        .filter(|part| !part.is_empty())
        .map(|part| cwd.join(part))
        .collect()
}

/// Every [`Scratch`] there is now, without symbolic links.
static SCRATCH: Mutex<Vec<PathBuf>> = Mutex::new(Vec::new());

fn all_scratch() -> std::sync::MutexGuard<'static, Vec<PathBuf>> {
    SCRATCH
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// Whether `dir` is a [`Scratch`] or in one. A link in one that leads out is not:
/// an earlier run may have put it there.
fn is_scratch(dir: &Path) -> bool {
    dir.canonicalize()
        .is_ok_and(|dir| all_scratch().iter().any(|own| dir.starts_with(own)))
}

/// Remove every [`Scratch`]. For when this program ends and drops no value any
/// more.
pub(crate) fn remove_scratch() {
    for dir in all_scratch().iter() {
        let _ = std::fs::remove_dir_all(dir);
    }
}

/// A new directory of echidna's own for one run, removed with this value.
///
/// A confined prover may write in it, and echidna reads there what it wrote. In
/// any other directory, also a temporary one, a prover changes only a copy. So
/// a backend makes its working directory with this, never with `tempfile`.
#[derive(Debug)]
pub struct Scratch(tempfile::TempDir);

impl Scratch {
    pub fn new() -> Result<Self> {
        Self::below(&std::env::temp_dir())
    }

    fn below(temp: &Path) -> Result<Self> {
        let dir = tempfile::Builder::new()
            .prefix("echidna-")
            .tempdir_in(temp)?;
        all_scratch().push(dir.path().canonicalize()?);
        Ok(Self(dir))
    }

    pub fn path(&self) -> &Path {
        self.0.path()
    }

    /// A copy of `dir` for a backend that starts several programs, each of which needs
    /// what the last one wrote there: every command by itself gets a new copy. Nothing
    /// if `dir` is too large.
    pub(crate) fn copy_of(dir: &Path, limit: Duration) -> Result<Option<Self>> {
        aside(|| Self::of(dir, Instant::now() + limit))
    }

    /// A copy of `dir`, made before `deadline`, unless it is too large. It is
    /// whole: a prover that got a part of a proof might find nothing wrong.
    fn of(dir: &Path, deadline: Instant) -> Result<Option<Self>> {
        let copy = Self::new()?;
        let mut left = Left {
            files: MOST_FILES,
            bytes: MOST_BYTES,
            deadline,
        };
        Ok(left.copy_directory(dir, copy.path())?.then_some(copy))
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if let Ok(own) = self.path().canonicalize() {
            all_scratch().retain(|path| *path != own);
        }
    }
}

/// What a copy may still take.
struct Left {
    files: u64,
    bytes: u64,
    deadline: Instant,
}

impl Left {
    /// Copy the directory `from` into `to`, which exists. False if it is too
    /// large. What this process cannot read is left out: a prover that runs
    /// without the sandbox could not read it either. So is a [`Scratch`]: with the
    /// temporary directory in the project, `to` itself is below `from`.
    fn copy_directory(&mut self, from: &Path, to: &Path) -> Result<bool> {
        for entry in std::fs::read_dir(from)? {
            let entry = entry?;
            let (source, target) = (entry.path(), to.join(entry.file_name()));
            let about = match source.symlink_metadata() {
                // An editor may have removed it just now.
                Err(e) if e.kind() == ErrorKind::NotFound => continue,
                about => about?,
            };
            let Some(files) = self.files.checked_sub(1) else {
                return Ok(false);
            };
            self.files = files;
            let whole = if about.is_symlink() {
                std::os::unix::fs::symlink(std::fs::read_link(&source)?, &target)?;
                true
            } else if about.is_dir() && is_scratch(&source) {
                true
            } else if about.is_dir() {
                std::fs::create_dir(&target)?;
                refused(source.read_dir())?.is_none() || self.copy_directory(&source, &target)?
            } else if about.is_file() {
                match refused(std::fs::File::open(&source))? {
                    Some(source) => self.copy_file(source, &target)?,
                    None => true,
                }
            } else {
                // A pipe, a socket or a device.
                true
            };
            if !whole {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn copy_file(&mut self, mut source: std::fs::File, target: &Path) -> Result<bool> {
        let about = source.metadata()?;
        let mut copy = std::fs::File::create_new(target)?;
        if !self.copy_bytes(&mut source, &mut copy)? {
            return Ok(false);
        }
        copy.set_permissions(about.permissions())?;
        // Some provers compare the ages of a proof and what they made of it.
        copy.set_modified(about.modified()?)?;
        Ok(true)
    }

    fn copy_bytes(&mut self, source: &mut impl Read, copy: &mut impl Write) -> Result<bool> {
        let mut part = vec![0; 1 << 16];
        loop {
            if Instant::now() > self.deadline {
                return Err(Error::new(
                    ErrorKind::TimedOut,
                    "timed out while the files beside the proof were copied",
                ));
            }
            let read = source.read(&mut part)?;
            if read == 0 {
                return Ok(true);
            }
            let Some(bytes) = self.bytes.checked_sub(read as u64) else {
                return Ok(false);
            };
            self.bytes = bytes;
            copy.write_all(&part[..read])?;
        }
    }
}

/// Nothing, if this process may not read it. Any other failure stays one.
fn refused<T>(answer: Result<T>) -> Result<Option<T>> {
    match answer {
        Err(e) if e.kind() == ErrorKind::PermissionDenied => Ok(None),
        answer => answer.map(Some),
    }
}

/// The environment of a prover: what provers use, and what `command` sets.
fn environment(command: &std::process::Command) -> BTreeMap<OsString, OsString> {
    let mut variables: BTreeMap<OsString, OsString> = std::env::vars_os()
        .filter(|(name, _)| is_passed(&name.to_string_lossy()))
        .collect();
    for (name, value) in command.get_envs() {
        match value {
            Some(value) => variables.insert(name.into(), value.into()),
            None => variables.remove(name),
        };
    }
    variables
}

/// What a prover is shown: its installation, and what its environment, its
/// arguments, its input and its configuration name.
fn views(
    run: &Command,
    program: &Path,
    cwd: &Path,
    home: &Path,
    variables: &BTreeMap<OsString, OsString>,
) -> Result<BTreeMap<PathBuf, View>> {
    let mut shown = Shown {
        views: BTreeMap::new(),
        temp: std::env::temp_dir(),
        home: home.to_path_buf(),
    };
    // Not `PATH`: only the prover itself was asked for.
    for (_, value) in variables.iter().filter(|(name, _)| *name != "PATH") {
        std::env::split_paths(value)
            .filter(|path| path.is_absolute() && path.exists())
            .for_each(|path| shown.name(&path, View::ReadOnly));
    }
    shown.program(program);
    for dir in installations(program) {
        shown.installed(&home.join(dir));
    }
    if run.command.get_current_dir().is_some() {
        shown.name(cwd, View::Copy);
    }
    for path in run.command.get_args().flat_map(|arg| paths_in(arg, cwd)) {
        let to_be_written = || path.parent().is_some_and(is_scratch);
        if path.exists() || to_be_written() {
            shown.name(&path, View::Copy);
        }
    }
    for path in &run.in_input {
        shown.name(&cwd.join(path), View::Copy);
    }
    for path in &run.configured {
        let path = std::path::absolute(path)?;
        let view = if run.project.as_ref() == Some(&path) {
            View::Copy
        } else {
            View::ReadOnly
        };
        let real = path.canonicalize().unwrap_or_else(|_| path.clone());
        shown.add(&path, view);
        shown.add(&real, view);
    }
    Ok(shown.views)
}

fn confine(run: &Command, bwrap: &Path) -> Result<(std::process::Command, Vec<Scratch>)> {
    let deadline = Instant::now() + run.limit;
    let command = &run.command;
    let cwd = match command.get_current_dir() {
        Some(dir) => std::path::absolute(dir)?,
        None => std::env::current_dir()?,
    };
    let program = find(command.get_program(), &cwd)?;
    let home = std::env::var_os("HOME").map_or_else(|| "/nonexistent".into(), PathBuf::from);
    let mut variables = environment(command);
    let views = views(run, &program, &cwd, &home, &variables)?;
    variables.insert("HOME".into(), home.clone().into());
    variables.insert("TMPDIR".into(), "/tmp".into());

    let mut confined = std::process::Command::new(bwrap);
    confined.env_clear().envs(&variables);
    confined.args(["--unshare-all", "--die-with-parent", "--new-session"]);
    for dir in SYSTEM {
        confined.args(["--ro-bind-try", dir, dir]);
    }
    let settings = settings(Path::new("/etc"), &mut confined)?;
    confined.args(["--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp"]);
    confined.arg("--dir").arg(&home).arg("--dir").arg(&cwd);
    let mut copies = vec![settings];
    for (path, view) in &views {
        let copy = match view {
            View::Copy if path.is_dir() => Scratch::of(path, deadline)?,
            _ => None,
        };
        let (option, source) = match (&copy, view) {
            (Some(copy), _) => ("--bind", copy.path()),
            (None, View::Writable) => ("--bind-try", path.as_path()),
            (None, _) => ("--ro-bind-try", path.as_path()),
        };
        confined.arg(option).arg(source).arg(path);
        copies.extend(copy);
    }
    confined.arg("--chdir").arg(&cwd).arg("--").arg(&program);
    confined.args(command.get_args());
    Ok((confined, copies))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What is shown of a home directory with `program` in it.
    fn shown_for(program: &str) -> Vec<String> {
        let home = tempfile::tempdir().unwrap();
        // As if it were no directory for temporary files.
        let real = home.path().canonicalize().unwrap();
        let program = real.join(program);
        std::fs::create_dir_all(program.parent().unwrap()).unwrap();
        std::fs::write(&program, "").unwrap();
        let mut shown = Shown {
            views: BTreeMap::new(),
            home: real.clone(),
            temp: "/nonexistent".into(),
        };
        shown.program(&program);
        assert!(shown.views.values().all(|view| *view == View::ReadOnly));
        let below = |path: &PathBuf| path.strip_prefix(&real).unwrap().display().to_string();
        shown.views.keys().map(below).collect()
    }

    #[test]
    fn a_program_is_shown_with_its_installation_only() {
        assert_eq!(shown_for("z3-4.13/bin/z3"), ["z3-4.13", "z3-4.13/bin"]);
        assert_eq!(shown_for(".local/bin/z3"), [".local/bin", ".local/lib"]);
        // Its parent holds `credentials.toml`.
        assert_eq!(shown_for(".cargo/bin/splr"), [".cargo/bin"]);
        assert_eq!(shown_for(".cabal/bin/agda"), [".cabal/bin"]);
        assert_eq!(
            shown_for(".opam/4.14/bin/coqc"),
            [".opam/4.14", ".opam/4.14/bin"]
        );
        // Its parent is the home directory.
        assert_eq!(shown_for("bin/z3"), ["bin"]);
    }

    /// A prover gets the settings that every user may read, and none of the rest.
    #[test]
    fn settings_are_copied_without_what_is_private() {
        use std::os::unix::fs::{symlink, PermissionsExt};
        let dir = tempfile::tempdir().unwrap();
        let etc = dir.path().join("etc");
        for below in ["fonts", "ssh"] {
            std::fs::create_dir_all(etc.join(below)).unwrap();
            std::fs::write(etc.join(below).join("one"), "1").unwrap();
        }
        for (name, mode) in [("passwd", 0o644), ("shadow", 0o640)] {
            std::fs::write(etc.join(name), name).unwrap();
            let mode = std::fs::Permissions::from_mode(mode);
            std::fs::set_permissions(etc.join(name), mode).unwrap();
        }
        // Where a system keeps the files of `/etc` elsewhere, a link would lead nowhere.
        std::fs::write(dir.path().join("zone"), "UTC").unwrap();
        symlink("../zone", etc.join("localtime")).unwrap();
        symlink("/proc/self/mounts", etc.join("mtab")).unwrap();
        symlink("nowhere", etc.join("broken")).unwrap();

        let mut command = std::process::Command::new("bwrap");
        let copy = settings(&etc, &mut command).unwrap();
        let shown = |name: &str| copy.path().join(name);
        let mut names: Vec<_> = copy.path().read_dir().unwrap().flatten().collect();
        names.sort_by_key(std::fs::DirEntry::file_name);
        let names: Vec<_> = names.iter().map(std::fs::DirEntry::file_name).collect();
        assert_eq!(names, ["fonts", "localtime", "mtab", "passwd"]);
        assert_eq!(std::fs::read(shown("localtime")).unwrap(), b"UTC");
        assert!(!shown("localtime").is_symlink() && shown("mtab").is_symlink());
        let mounted: Vec<_> = command.get_args().skip(3).collect();
        let fonts = etc.join("fonts");
        assert_eq!(mounted, ["--ro-bind-try".as_ref(), &*fonts, &*fonts]);
    }

    #[test]
    fn every_prover_has_the_same_locale() {
        let command = Command::new("prover", &ProverConfig::default());
        let variables = environment(&command.command);
        assert_eq!(variables.get(OsStr::new("LC_ALL")).unwrap(), "C.UTF-8");
        assert!(!variables.contains_key(OsStr::new("LANGUAGE")));
    }

    #[test]
    fn only_a_scratch_directory_is_writable() {
        let scratch = Scratch::new().unwrap();
        let users = tempfile::tempdir().unwrap();
        let below = scratch.path().join("below");
        std::fs::create_dir(&below).unwrap();
        let out = scratch.path().join("out");
        std::os::unix::fs::symlink(users.path(), &out).unwrap();

        assert!(is_scratch(scratch.path()) && is_scratch(&below));
        assert!(!is_scratch(users.path()));
        assert!(!is_scratch(&out), "a link that leads out");

        let was = scratch.path().to_path_buf();
        drop(scratch);
        std::fs::create_dir(&was).unwrap();
        assert!(!is_scratch(&was), "it is echidna's no more");
        std::fs::remove_dir(&was).unwrap();
    }

    /// Regression: the copy held a copy of itself, and so on.
    #[test]
    fn a_copy_does_not_hold_itself() {
        let project = tempfile::tempdir().unwrap();
        std::fs::write(project.path().join("proof"), "p").unwrap();
        let temp = project.path().join("tmp");
        std::fs::create_dir(&temp).unwrap();
        let copy = Scratch::below(&temp).unwrap();
        let mut left = Left {
            files: 100,
            bytes: 100,
            deadline: Instant::now() + Duration::from_secs(60),
        };
        assert!(left.copy_directory(project.path(), copy.path()).unwrap());
        assert_eq!(std::fs::read(copy.path().join("proof")).unwrap(), b"p");
        assert_eq!(copy.path().join("tmp").read_dir().unwrap().count(), 0);
    }

    #[test]
    fn an_argument_may_hold_a_path() {
        let cwd = Path::new("/w");
        let has = |argument: &str, path: &str| {
            paths_in(OsStr::new(argument), cwd).contains(&PathBuf::from(path))
        };
        assert!(has("a.v", "/w/a.v"));
        assert!(has("-I/lib/x", "/lib/x"));
        assert!(has("--lib=dir", "/w/dir"));
        assert!(has("a:/b", "/w/a") && has("a:/b", "/b"));
    }

    #[test]
    fn a_refusal_says_what_helps() {
        let hidden = "bwrap: Can't mount proc on /proc: Operation not permitted";
        for needs_profile in [false, true] {
            assert!(refusal(hidden, needs_profile).contains("unmask=/proc/*"));
        }
        assert!(refusal("bwrap: other", true).contains("AppArmor profile"));
        assert_eq!(refusal("bwrap: other", false), "bwrap: other");
    }

    #[test]
    fn no_secret_passes_for_a_setting() {
        assert!(["PATH", "LANG", "LC_ALL", "COQPATH"]
            .into_iter()
            .all(is_passed));
        let secrets = [
            "LANGCHAIN_API_KEY",
            "LANGFUSE_SECRET_KEY",
            "USER_TOKEN",
            "ACL2_KEY",
        ];
        assert!(!secrets.into_iter().any(is_passed));
    }

    #[test]
    fn a_prover_is_shown_no_other_provers_directory() {
        let of = |program: &str| installations(Path::new(program)).collect::<Vec<_>>();
        assert_eq!(of("/usr/bin/z3"), [".nix-profile"]);
        assert_eq!(of("/opt/bin/idris2"), [".idris2", ".nix-profile"]);
        assert_eq!(of("/root/.elan/bin/lake"), [".elan", ".nix-profile"]);
        assert!(!of("coqc").contains(&".isabelle"));
    }

    #[test]
    fn a_copy_is_whole_or_an_error() {
        use std::os::unix::fs::PermissionsExt;
        let soon = Instant::now() + Duration::from_secs(60);
        let from = tempfile::tempdir().unwrap();
        let inner = from.path().join("lib");
        std::fs::create_dir(&inner).unwrap();
        let file = inner.join("a.agda");
        std::fs::write(&file, "a").unwrap();
        std::fs::set_permissions(&file, std::fs::Permissions::from_mode(0o640)).unwrap();
        std::os::unix::fs::symlink("lib/a.agda", from.path().join("link")).unwrap();
        let copy = Scratch::of(from.path(), soon).unwrap().unwrap();
        let place = copy.0.path().to_path_buf();
        let same = place.join("lib/a.agda");
        assert_eq!(std::fs::read(&same).unwrap(), b"a");
        let about = |path: &Path| {
            let about = path.metadata().unwrap();
            (about.modified().unwrap(), about.permissions())
        };
        assert_eq!(about(&same), about(&file));
        assert_eq!(std::fs::read(place.join("link")).unwrap(), b"a");
        assert!(all_scratch().contains(&place), "it is removed on Ctrl-C");
        drop(copy);
        assert!(!place.exists() && !all_scratch().contains(&place));

        let late = Scratch::of(from.path(), Instant::now() - Duration::from_secs(1));
        assert_eq!(late.unwrap_err().kind(), ErrorKind::TimedOut);
        // There is no room for the copy: nobody gets a part of the file.
        let mut full = std::fs::OpenOptions::new()
            .write(true)
            .open("/dev/full")
            .unwrap();
        let mut left = Left {
            files: 1,
            bytes: 9,
            deadline: soon,
        };
        let error = left.copy_bytes(&mut &b"proof"[..], &mut full).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::StorageFull);
        // Larger than allowed, without writing that much.
        let large = std::fs::File::create(from.path().join("large")).unwrap();
        large.set_len(MOST_BYTES).unwrap();
        assert!(Scratch::of(from.path(), soon).unwrap().is_none());
    }

    #[test]
    fn a_crash_is_told_from_an_exit() {
        let confined = ProverConfig {
            sandbox: SandboxMode::Bwrap,
            ..ProverConfig::default()
        };
        let confined = Command::new("true", &confined);
        // hypatia: allow code_safety/from_raw -- wraps a wait status, not a pointer
        let exit = |code: i32| ExitStatus::from_raw(code << 8);
        assert_eq!(confined.status(exit(139)).signal(), Some(11));
        // PVS ends with 142 of its own accord.
        for code in [0, 1, 20, 127, 128, 142] {
            assert_eq!(confined.status(exit(code)).code(), Some(code));
        }
    }
}
