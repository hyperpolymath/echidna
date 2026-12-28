// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! A prover runs in a process group of its own, so a signal meant for the
//! command line does not reach it by itself. Ending `echidna` must still end
//! the prover, and the helpers the prover started.

#![cfg(target_os = "linux")]

use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// Running, and not merely waiting to be reaped.
fn alive(pid: &str) -> bool {
    std::fs::read_to_string(format!("/proc/{pid}/stat"))
        .ok()
        .and_then(|s| s.rsplit(')').next()?.trim().chars().next())
        .is_some_and(|state| state != 'Z')
}

fn wait_for(what: &str, done: impl Fn() -> bool) {
    let start = Instant::now();
    while !done() {
        assert!(start.elapsed() < Duration::from_secs(30), "{what}");
        std::thread::sleep(Duration::from_millis(20));
    }
}

fn end_with(ignored: Option<&str>, signal: &str, code: i32) {
    let dir = tempfile::tempdir().unwrap();
    let file = |name: &str| dir.path().join(name);
    let (z3, pids) = (file("z3"), file("pids"));
    let body = format!(
        "#!/bin/sh\ncase \"$*\" in *version*) echo 'Z3 version 4.8.12'; exit;; esac\n\
         sleep 60 &\necho \"$$ $!\" > '{0}.new'\nmv '{0}.new' '{0}'\nwait\n",
        pids.display()
    );
    std::fs::write(file("z3.source"), body).unwrap();
    // Copied by a child process, so that this one never holds the script open
    // for writing while another test starts a process ("Text file busy").
    let copy = Command::new("/bin/sh")
        .args(["-c", "cp \"$1\" \"$2\" && chmod 755 \"$2\"", "sh"])
        .args([&file("z3.source"), &z3])
        .status()
        .unwrap();
    assert!(copy.success());
    std::fs::write(file("p.smt2"), "(assert false)\n(check-sat)\n").unwrap();

    // `exec` keeps the process id, and a new program keeps what is ignored.
    let trap = ignored.map_or(String::new(), |signal| format!("trap '' {signal}; "));
    let mut echidna = Command::new("/bin/sh")
        .args(["-c", &format!("{trap}exec \"$0\" \"$@\"")])
        .arg(env!("CARGO_BIN_EXE_echidna"))
        .args(["prove", "--prover", "z3", "--timeout", "50", "--executable"])
        .args([z3.as_path(), Path::new("p.smt2")])
        .current_dir(dir.path())
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    wait_for("the prover starts", || {
        assert!(echidna_still_running(echidna.id()), "echidna ended early");
        pids.exists()
    });
    let started = std::fs::read_to_string(&pids).unwrap();
    let started: Vec<&str> = started.split_whitespace().collect();
    assert_eq!(started.len(), 2);
    let send = |signal: &str| {
        let sent = Command::new("kill")
            .args(["-s", signal, &echidna.id().to_string()])
            .status()
            .unwrap();
        assert!(sent.success());
    };
    if let Some(ignored) = ignored {
        send(ignored);
        std::thread::sleep(Duration::from_millis(500));
        assert!(echidna_still_running(echidna.id()), "{ignored} ended it");
    }
    send(signal);
    assert_eq!(echidna.wait().unwrap().code(), Some(code));
    wait_for("the prover and its helper end", || {
        !started.iter().any(|pid| alive(pid))
    });
}

fn echidna_still_running(id: u32) -> bool {
    alive(&id.to_string())
}

#[test]
fn ctrl_c_ends_the_prover() {
    end_with(None, "INT", 130);
}

#[test]
fn a_terminate_signal_ends_the_prover() {
    end_with(None, "TERM", 143);
}

#[test]
fn a_hang_up_ends_the_prover_unless_it_is_ignored() {
    end_with(None, "HUP", 129);
    // As `nohup` starts a program.
    end_with(Some("HUP"), "TERM", 143);
}
