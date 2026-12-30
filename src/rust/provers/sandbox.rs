// SPDX-License-Identifier: MPL-2.0

//! Running a prover where it can do no harm.
//!
//! A prover reads files that anyone may have written, and many of them can
//! run programs. [`Command`] is the only command that `process` starts. When
//! its configuration asks for it, it runs under bubblewrap, in namespaces of
//! its own, where a prover
//!
//! * reaches no network and sees no process outside;
//! * finds no file but the system's programs and libraries, the directory where
//!   this prover is installed for one user, and what its command names: the proof
//!   file with its directory, the library paths, the project root. All of these
//!   are read-only, except directories below the temporary directory. That is
//!   where echidna puts what it makes for a run, but a proof that a user keeps
//!   in one can be changed too;
//! * can write beside the proof and in the project all the same, as Agda, PVS
//!   and Lake do: it sees a copy of those directories in their place, which goes
//!   when the run ends. A directory of more than [`MOST_FILES`] entries or
//!   [`MOST_BYTES`] is not copied, but shown read-only;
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
use std::io::{Error, ErrorKind, Result};
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::ExitStatus;
use std::sync::OnceLock;
use tempfile::TempDir;

/// Set to `bwrap`, it confines every prover of this process, whatever its
/// configuration says. Any value but `none`, `off` and nothing counts.
pub const SANDBOX_VARIABLE: &str = "ECHIDNA_SANDBOX";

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
    in_input: Vec<PathBuf>,
}

impl Command {
    /// The command `program`, confined as `config` says.
    pub fn new(program: impl AsRef<OsStr>, config: &ProverConfig) -> Self {
        let configured = config.library_paths.iter().chain(&config.project_root);
        Self {
            command: std::process::Command::new(program),
            mode: config.sandbox.or_forced(),
            configured: configured.cloned().collect(),
            project: config
                .project_root
                .as_ref()
                .and_then(|root| std::path::absolute(root).ok()),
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
    pub(crate) fn build(&self) -> Result<(tokio::process::Command, Vec<TempDir>)> {
        let (command, copies) = match self.mode {
            SandboxMode::None => (copy(&self.command), Vec::new()),
            SandboxMode::Bwrap => confine(self, bwrap()?)?,
        };
        Ok((command.into(), copies))
    }

    /// The status a prover ended with. Bubblewrap reports one that crashed as
    /// 128 and the signal; without it the status has the signal itself.
    pub(crate) fn status(&self, reported: ExitStatus) -> ExitStatus {
        use nix::sys::signal::Signal::{SIGABRT, SIGBUS, SIGFPE, SIGILL, SIGSEGV};
        let crashes = [SIGILL, SIGABRT, SIGBUS, SIGFPE, SIGSEGV].map(|signal| signal as i32);
        let crash = reported.code().and_then(|code| code.checked_sub(128));
        match crash.filter(|signal| crashes.contains(signal)) {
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
                .map_err(|_| "bubblewrap (bwrap) is not installed".to_string())?;
            // The one program that is certain to be there is bubblewrap itself.
            let mut probe = Command::new(&bwrap, &ProverConfig::default());
            let probe = confine(probe.arg("--version"), &bwrap)
                .and_then(|(mut probe, _)| probe.output())
                .map_err(|e| e.to_string())?;
            if probe.status.success() {
                Ok(bwrap)
            } else {
                Err(refusal(String::from_utf8_lossy(&probe.stderr).trim()))
            }
        })
        .as_deref()
        .map_err(|why| Error::other(format!("no sandbox can be made here: {why}")))
}

/// Why bubblewrap could not make a sandbox, with what helps.
///
/// A container hides parts of `/proc`, and then the kernel allows no new one in
/// it. Going without is no way out: Lean finds its library with `/proc`, and
/// without it a right proof is reported as a wrong one.
fn refusal(said: &str) -> String {
    if said.contains("mount proc") {
        format!("{said}. In a container, start it with `--security-opt 'unmask=/proc/*'`")
    } else {
        said.to_string()
    }
}

/// Refuse a mode that this machine does not offer.
pub(crate) fn require(mode: SandboxMode) -> Result<()> {
    match mode.or_forced() {
        SandboxMode::None => Ok(()),
        SandboxMode::Bwrap => bwrap().map(drop),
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
        // Where echidna puts what it makes for a run.
        let scratch = path.starts_with(&self.temp) && path != self.temp;
        let view = if scratch { View::Writable } else { view };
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

/// Copy the directory `from` into `to`, which exists. False if it is too large.
/// What this process cannot read is left out: a prover could not read it either.
fn copy_into(from: &Path, to: &Path, files: &mut u64, bytes: &mut u64) -> Result<bool> {
    for entry in std::fs::read_dir(from)?.flatten() {
        let (source, target) = (entry.path(), to.join(entry.file_name()));
        let Ok(about) = source.symlink_metadata() else {
            continue;
        };
        *files += 1;
        if about.is_file() {
            *bytes += about.len();
        }
        if *files > MOST_FILES || *bytes > MOST_BYTES {
            return Ok(false);
        }
        if about.is_symlink() {
            std::os::unix::fs::symlink(std::fs::read_link(&source)?, &target)?;
        } else if about.is_dir() {
            std::fs::create_dir(&target)?;
            if source.read_dir().is_ok() && !copy_into(&source, &target, files, bytes)? {
                return Ok(false);
            }
        } else if about.is_file() && std::fs::copy(&source, &target).is_ok() {
            // Some provers compare the ages of a proof and what they made of it.
            if let (Ok(copy), Ok(time)) = (std::fs::File::open(&target), about.modified()) {
                let _ = copy.set_modified(time);
            }
        }
    }
    Ok(true)
}

/// A copy of `dir` for one run, unless it is too large.
fn copy_of(dir: &Path) -> Result<Option<TempDir>> {
    let copy = tempfile::Builder::new().prefix("echidna-copy-").tempdir()?;
    Ok(copy_into(dir, copy.path(), &mut 0, &mut 0)?.then_some(copy))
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
        let to_be_written = || path.parent().is_some_and(|d| d.starts_with(&shown.temp));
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

fn confine(run: &Command, bwrap: &Path) -> Result<(std::process::Command, Vec<TempDir>)> {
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
    let settings = std::fs::read_dir("/etc").into_iter().flatten().flatten();
    for path in settings.map(|entry| entry.path()).filter(|p| is_setting(p)) {
        confined.arg("--ro-bind-try").arg(&path).arg(&path);
    }
    confined.args(["--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp"]);
    confined.arg("--dir").arg(&home).arg("--dir").arg(&cwd);
    let mut copies = Vec::new();
    for (path, view) in &views {
        let copy = match view {
            View::Copy if path.is_dir() => copy_of(path)?,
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
    fn a_container_that_hides_proc_is_told_what_helps() {
        let said = "bwrap: Can't mount proc on /proc: Operation not permitted";
        assert!(refusal(said).contains("unmask=/proc/*"));
        assert_eq!(refusal("bwrap: other"), "bwrap: other");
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
    fn a_copy_has_the_files_and_their_ages_and_a_limit() {
        let from = tempfile::tempdir().unwrap();
        let inner = from.path().join("lib");
        std::fs::create_dir(&inner).unwrap();
        std::fs::write(inner.join("a.agda"), "a").unwrap();
        std::os::unix::fs::symlink("lib/a.agda", from.path().join("link")).unwrap();
        let copy = copy_of(from.path()).unwrap().unwrap();
        let same = copy.path().join("lib/a.agda");
        assert_eq!(std::fs::read(&same).unwrap(), b"a");
        let age = |path: &Path| path.metadata().unwrap().modified().unwrap();
        assert_eq!(age(&same), age(&inner.join("a.agda")));
        assert_eq!(std::fs::read(copy.path().join("link")).unwrap(), b"a");
        // As large as allowed, without writing that much.
        let large = std::fs::File::create(from.path().join("large")).unwrap();
        large.set_len(MOST_BYTES).unwrap();
        assert!(copy_of(from.path()).unwrap().is_none());
    }

    #[test]
    fn a_crash_is_told_from_an_exit() {
        let confined = ProverConfig {
            sandbox: SandboxMode::Bwrap,
            ..ProverConfig::default()
        };
        let confined = Command::new("true", &confined);
        let exit = |code: i32| ExitStatus::from_raw(code << 8);
        assert_eq!(confined.status(exit(139)).signal(), Some(11));
        // PVS ends with 142 of its own accord.
        for code in [0, 1, 20, 127, 128, 142] {
            assert_eq!(confined.status(exit(code)).code(), Some(code));
        }
    }
}
