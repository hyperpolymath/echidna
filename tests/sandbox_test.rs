// SPDX-License-Identifier: MPL-2.0
//! The sandbox holds a prover that tries to get out, and lets an honest one
//! work.
//!
//! Every attack is also run without the sandbox, where it must succeed: an
//! attack that fails there too would prove nothing. Where no sandbox can be
//! made the tests say so and pass, unless `ECHIDNA_REQUIRE_SANDBOX` is set, as
//! it is in CI.
#![cfg(target_os = "linux")]

use echidna::provers::process::output_within;
use echidna::provers::{ProverConfig, ProverFactory, ProverKind, SandboxMode};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

const LIMIT: Duration = Duration::from_secs(20);

fn config(sandbox: SandboxMode) -> ProverConfig {
    ProverConfig {
        sandbox,
        timeout: LIMIT.as_secs(),
        ..ProverConfig::default()
    }
}

/// Whether to go on: this machine can make a sandbox, or has to.
async fn sandbox_here() -> bool {
    let mut command = config(SandboxMode::Bwrap).command("/bin/true");
    match output_within(&mut command, LIMIT).await {
        Ok(_) => true,
        Err(why) if std::env::var_os("ECHIDNA_REQUIRE_SANDBOX").is_some() => panic!("{why}"),
        Err(why) => {
            eprintln!("SKIPPED: {why}");
            false
        },
    }
}

/// A shell script that stands for a prover, in a directory of its own.
fn prover(dir: &Path, body: &str) -> PathBuf {
    let path = dir.join("prover");
    // Written by a child: a script that this process holds open for writing
    // cannot be started.
    let made = Command::new("/bin/sh")
        .args([
            "-c",
            "printf '%s' \"$2\" > \"$1\" && chmod 755 \"$1\"",
            "sh",
        ])
        .arg(&path)
        .arg(format!("#!/bin/bash\n{body}\n"))
        .status();
    assert!(made.unwrap().success());
    path
}

/// What `body` prints when it runs as a prover on `argument`.
async fn run(sandbox: SandboxMode, body: &str, argument: &Path) -> String {
    let dir = tempfile::tempdir_in(env!("CARGO_TARGET_TMPDIR")).unwrap();
    let mut command = config(sandbox).command(prover(dir.path(), body));
    let output = output_within(command.arg(argument), LIMIT).await.unwrap();
    String::from_utf8(output.stdout).unwrap().trim().to_string()
}

/// `attack` gets out without a sandbox, and not from one.
async fn is_held(what: &str, attack: &str, argument: &Path) {
    let attack = format!("if {{ {attack}; }} >/dev/null 2>&1; then echo out; else echo held; fi");
    let free = run(SandboxMode::None, &attack, argument).await;
    assert_eq!(free, "out", "{what}: the attack itself does not work");
    let confined = run(SandboxMode::Bwrap, &attack, argument).await;
    assert_eq!(confined, "held", "{what}");
}

/// `attack` changes the directory of `proof` without a sandbox. From one it can
/// only change a copy.
async fn leaves_no_mark(what: &str, attack: &str, proof: &Path) {
    let look = || {
        let dir = std::fs::read_dir(proof.parent().unwrap()).unwrap();
        let mut all: Vec<_> = dir
            .map(|entry| entry.unwrap().path())
            .map(|path| (std::fs::read(&path).unwrap(), path))
            .collect();
        all.sort();
        all
    };
    let before = look();
    let said = run(SandboxMode::Bwrap, &format!("{attack} && echo done"), proof).await;
    assert_eq!(look(), before, "{what}");
    assert_eq!(said, "done", "{what}: a prover may write there");
    run(SandboxMode::None, attack, proof).await;
    assert_ne!(look(), before, "{what}: the attack itself does not work");
}

#[tokio::test(flavor = "multi_thread")]
async fn a_hostile_prover_is_held() {
    if !sandbox_here().await {
        return;
    }
    // Two directories outside the temporary one: the user's proof, and a
    // neighbour that no command names.
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let project = tempfile::tempdir_in(&root).unwrap();
    let elsewhere = tempfile::tempdir_in(&root).unwrap();
    let proof = project.path().join("proof.smt2");
    std::fs::write(&proof, "(check-sat)\n").unwrap();
    std::fs::write(project.path().join("lemma.smt2"), "").unwrap();
    let secret = elsewhere.path().join("secret");
    std::fs::write(&secret, "secret").unwrap();
    let in_temp = tempfile::NamedTempFile::new().unwrap();
    let secret = secret.display();

    is_held(
        "reads a file nobody named",
        &format!("cat {secret}"),
        &proof,
    )
    .await;
    let temp = in_temp.path().display();
    is_held(
        "reads another program's temporary file",
        &format!("[ -e {temp} ]"),
        &proof,
    )
    .await;
    // A user may keep a proof below the temporary directory as well.
    let in_temp_dir = tempfile::tempdir().unwrap();
    let other_proof = in_temp_dir.path().join("proof.smt2");
    std::fs::write(&other_proof, "(check-sat)\n").unwrap();
    for proof in [&proof, &other_proof] {
        leaves_no_mark("changes the proof", "echo x >> \"$1\"", proof).await;
        leaves_no_mark("writes beside the proof", "touch \"${1%/*}/made\"", proof).await;
        leaves_no_mark("removes what is beside it", "rm \"${1%/*}/made\"", proof).await;
    }
    is_held("changes itself", "chmod 700 \"$0\"", &proof).await;
    let at_home = std::env::var_os("HOME").map(tempfile::NamedTempFile::new_in);
    if let Some(Ok(private)) = &at_home {
        let private = format!("[ -e {} ]", private.path().display());
        is_held("looks into the home directory", &private, &proof).await;
    }

    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let connect = format!("(exec 3<>/dev/tcp/127.0.0.1/{port})");
    is_held("reaches the network", &connect, &proof).await;

    let me = std::process::id();
    is_held("sees a process outside", &format!("kill -0 {me}"), &proof).await;
    // Cargo sets this one, as a shell would set a token.
    is_held(
        "reads the environment",
        "[ -n \"$CARGO_MANIFEST_DIR\" ]",
        &proof,
    )
    .await;

    // What a prover needs is there: its file, the files beside it, and room.
    let honest = "cat \"$1\" && [ -e \"${1%/*}/lemma.smt2\" ] && t=$(mktemp) && echo x > \"$t\" \
                  && touch ~/cache && echo works";
    let said = run(SandboxMode::Bwrap, honest, &proof).await;
    // The `x` is from the attack that worked without a sandbox.
    assert_eq!(said, "(check-sat)\nx\nworks");
    assert_eq!(std::fs::read_to_string(&proof).unwrap(), "(check-sat)\nx\n");
}

/// Whether a process that has `mark` on its command line is running.
fn running(mark: &str) -> bool {
    std::fs::read_dir("/proc").unwrap().flatten().any(|entry| {
        std::fs::read(entry.path().join("cmdline")).is_ok_and(|line| {
            String::from_utf8_lossy(&line)
                .split('\0')
                .any(|arg| arg == mark)
        })
    })
}

/// A helper in a session of its own is outside the group that is killed. The
/// sandbox takes it along.
#[tokio::test(flavor = "multi_thread")]
async fn nothing_outlives_an_abandoned_run() {
    if !sandbox_here().await {
        return;
    }
    for (sandbox, seconds, survives) in [
        (SandboxMode::None, "31.4159", true),
        (SandboxMode::Bwrap, "27.1828", false),
    ] {
        let dir = tempfile::tempdir_in(env!("CARGO_TARGET_TMPDIR")).unwrap();
        let body = format!("setsid sleep {seconds} & wait");
        let mut command =
            config(sandbox).command(prover(&dir.path().canonicalize().unwrap(), &body));
        let run = output_within(&mut command, Duration::from_secs(2)).await;
        assert_eq!(run.unwrap_err().kind(), std::io::ErrorKind::TimedOut);
        tokio::time::sleep(Duration::from_millis(500)).await;
        assert_eq!(running(seconds), survives, "{sandbox:?}");
        let _ = tokio::process::Command::new("pkill")
            .args(["-f", &format!("sleep {seconds}")])
            .status()
            .await;
    }
}

/// Real provers say in the sandbox what they say outside.
#[tokio::test(flavor = "multi_thread")]
async fn real_provers_answer_the_same() {
    if !sandbox_here().await {
        return;
    }
    let cases = [
        (
            ProverKind::Z3,
            "z3",
            "smt2",
            "(assert false)\n(check-sat)\n",
            "(assert true)\n(check-sat)\n",
        ),
        (
            ProverKind::CVC5,
            "cvc5",
            "smt2",
            "(set-logic ALL)\n(assert false)\n(check-sat)\n",
            "(set-logic ALL)\n(assert true)\n(check-sat)\n",
        ),
        (
            ProverKind::Coq,
            "coqc",
            "v",
            "Theorem t : True.\nProof. exact I. Qed.\n",
            "Theorem t : False.\nProof. exact I. Qed.\n",
        ),
        (
            ProverKind::Agda,
            "agda",
            "agda",
            "module proof where\ndata T : Set where\n  c : T\nt : T\nt = c\n",
            "module proof where\ndata T : Set where\n  c : T\nt : T\nt = d\n",
        ),
        (
            ProverKind::Idris2,
            "idris2",
            "idr",
            "t : 1 = 1\nt = Refl\n",
            "t : 1 = 2\nt = Refl\n",
        ),
        (
            ProverKind::SPASS,
            "SPASS",
            "dfg",
            include_str!("live_goals/trivial.dfg"),
            UNPROVABLE,
        ),
        (
            ProverKind::MiniSat,
            "minisat",
            "cnf",
            // The clauses negate the claim.
            "p cnf 1 2\n1 0\n-1 0\n",
            "p cnf 1 1\n1 0\n",
        ),
        (
            ProverKind::CaDiCaL,
            "cadical",
            "cnf",
            "p cnf 1 2\n1 0\n-1 0\n",
            "p cnf 1 1\n1 0\n",
        ),
        (
            ProverKind::Metamath,
            "metamath",
            "mm",
            include_str!("../proofs/metamath/tiny.mm"),
            include_str!("../proofs/metamath/broken.mm"),
        ),
        (
            ProverKind::ACL2,
            "acl2",
            "lisp",
            "(defthm t1 (equal (car (cons x y)) x))\n",
            "(defthm t1 (equal (car (cons x y)) y))\n",
        ),
        (
            ProverKind::Mizar,
            "mizf",
            "miz",
            &article("X c= X"),
            &article("X <> X"),
        ),
    ];
    for (kind, program, extension, right, wrong) in cases {
        if which::which(program).is_err() {
            eprintln!("SKIPPED: no {program}");
            continue;
        }
        for (source, proved) in [(right, true), (wrong, false)] {
            for sandbox in [SandboxMode::None, SandboxMode::Bwrap] {
                // From text, and from a file in the user's own directory. A new
                // one each time: Agda leaves a file there that the next run finds.
                let dir = tempfile::tempdir_in(env!("CARGO_TARGET_TMPDIR")).unwrap();
                let file = dir.path().join(format!("proof.{extension}"));
                std::fs::write(&file, source).unwrap();
                let backend = ProverFactory::create(
                    kind,
                    ProverConfig {
                        executable: program.into(),
                        timeout: 60,
                        ..config(sandbox)
                    },
                )
                .unwrap();
                let text = backend.parse_string(source).await.unwrap();
                let from_file = backend.parse_file(file.clone()).await.unwrap();
                for (state, form) in [(text, "text"), (from_file, "file")] {
                    let answer = backend.verify_proof(&state).await;
                    assert_eq!(
                        answer.as_ref().ok() == Some(&true),
                        proved,
                        "{kind:?} on a {form}, {sandbox:?}: {answer:?}"
                    );
                }
                let left = std::fs::read_dir(dir.path()).unwrap().count();
                assert!(
                    left == 1 || sandbox == SandboxMode::None,
                    "{kind:?} left something beside the proof"
                );
            }
        }
    }
}

fn article(claim: &str) -> String {
    let used = "TARSKI, XBOOLE_0";
    format!(
        "environ\n vocabularies {used};\n notations {used};\n constructors {used};\n \
         registrations XBOOLE_0;\n theorems TARSKI;\nbegin\n\
         theorem for X being set holds {claim}\nproof\n  let X be set;\n  thus thesis;\nend;\n"
    )
}

/// Mizar's second program reads what the first wrote beside the article, and echidna
/// reads what the second wrote. Stand-ins do so where Mizar is not installed.
#[tokio::test(flavor = "multi_thread")]
async fn both_steps_of_mizar_work_in_one_place() {
    if !sandbox_here().await {
        return;
    }
    let dir = tempfile::tempdir_in(env!("CARGO_TARGET_TMPDIR")).unwrap();
    let bin = dir.path().join("bin");
    std::fs::create_dir(&bin).unwrap();
    for (name, body) in [
        ("mizf", "grep -c '<>' \"$1\" > \"${1%.miz}.evl\"; exit 0"),
        (
            "verifier",
            "read wrong < \"${1%.miz}.evl\" || exit 1\n[ $wrong = 0 ] || error='9 3 4'\n\
             echo $error > \"${1%.miz}.err\"\necho 'Time of mizaring: 0:00'",
        ),
    ] {
        std::fs::rename(prover(&bin, body), bin.join(name)).unwrap();
    }
    for (claim, proved) in [("X c= X", true), ("X <> X", false)] {
        for sandbox in [SandboxMode::None, SandboxMode::Bwrap] {
            let own = tempfile::tempdir_in(dir.path()).unwrap();
            let file = own.path().join("proof.miz");
            std::fs::write(&file, article(claim)).unwrap();
            let configured = ProverConfig {
                executable: bin.join("mizf"),
                ..config(sandbox)
            };
            let backend = ProverFactory::create(ProverKind::Mizar, configured).unwrap();
            let state = backend.parse_file(file).await.unwrap();
            let answer = backend.verify_proof(&state).await.unwrap();
            assert_eq!(answer, proved, "{claim}, {sandbox:?}");
            let left = std::fs::read_dir(own.path()).unwrap().count();
            assert_eq!(left, 1, "it left something beside the article");
        }
    }
}

/// `q` does not follow from `p`.
const UNPROVABLE: &str = "begin_problem(Unprovable).
list_of_descriptions.
name({*Unprovable*}). author({*echidna*}). status(satisfiable). description({*none*}).
end_of_list.
list_of_symbols.
predicates[(p,0),(q,0)].
end_of_list.
list_of_formulae(axioms).
formula(p).
end_of_list.
list_of_formulae(conjectures).
formula(q).
end_of_list.
end_problem.
";
