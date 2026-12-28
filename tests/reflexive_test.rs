// SPDX-License-Identifier: MPL-2.0
//! echidna checks itself: `integrity check` is the command an operator runs
//! to learn whether the solvers this installation would run are the ones that
//! were pinned. It has to notice each way that can stop being true.

#![cfg(unix)]

use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::{Command, Output};

fn integrity(op: &[&str], manifest: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_echidna"))
        .arg("integrity")
        .args(op)
        .arg("--manifest")
        .arg(manifest)
        .env("NO_COLOR", "1")
        // Only the paths the manifest names may be found.
        .env("PATH", manifest.parent().unwrap().join("no-such-directory"))
        .output()
        .unwrap()
}

/// The exit code, the standard output and the standard error of a check.
fn check(manifest: &Path) -> (i32, String, String) {
    let out = integrity(&["check"], manifest);
    (
        out.status.code().unwrap(),
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

#[test]
fn the_self_check_notices_a_changed_solver() {
    let dir = tempfile::tempdir().unwrap();
    let file = |name: &str| dir.path().join(name);
    let write = |name: &str, text: &str| {
        std::fs::write(file(name), text).unwrap();
        std::fs::set_permissions(file(name), std::fs::Permissions::from_mode(0o755)).unwrap();
    };
    let manifest = file("solver-manifest.toml");
    let entry = |name: &str, components: &str| {
        format!(
            "[solvers.{name}]\nversion = \"test\"\nshake3_512 = \"PLACEHOLDER\"\n\
             path = \"{}\"\n{components}\n",
            file(name).display()
        )
    };
    let rule = format!("components = [\"{}\"]", file("rules").display());
    std::fs::write(&manifest, entry("z3", "") + &entry("cvc5", &rule)).unwrap();
    write("z3", "one");
    write("cvc5", "two");
    write("rules", "three");

    // Nothing is pinned yet, and the check does not call that verified.
    let (code, stdout, _) = check(&manifest);
    assert!(!stdout.contains("Verified"), "{stdout}");
    assert_eq!((code, stdout.matches("Uninitialized").count()), (0, 2));

    let pin = integrity(&["pin"], &manifest);
    assert!(pin.status.success(), "{pin:?}");
    let all_is_well = |when: &str| {
        let (code, stdout, stderr) = check(&manifest);
        assert_eq!(code, 0, "{when}: {stderr}");
        assert_eq!(stdout.matches(": Verified").count(), 2, "{when}: {stdout}");
    };
    all_is_well("pinned");

    // A changed binary, and a changed file that a binary loads: the check
    // fails, blames that solver and no other, and recovers with the file.
    for (changed, original, blamed) in [("z3", "one", "z3"), ("rules", "three", "cvc5")] {
        write(changed, "changed");
        let (code, stdout, stderr) = check(&manifest);
        assert_eq!(code, 1, "{changed}: {stdout}");
        assert!(stdout.contains(&format!("{blamed}: Tampered")), "{stdout}");
        assert_eq!(stdout.matches(": Verified").count(), 1, "{stdout}");
        assert!(
            stderr.contains(&format!("tampered solver binaries: {blamed}\n")),
            "{stderr}"
        );
        write(changed, original);
        all_is_well("put back");
    }

    // A solver that is gone is reported as that, not as verified.
    std::fs::remove_file(file("z3")).unwrap();
    let (_, stdout, _) = check(&manifest);
    assert!(stdout.contains("z3: Missing"), "{stdout}");
    assert_eq!(stdout.matches(": Verified").count(), 1, "{stdout}");
}

/// A manifest the check cannot read is a failure, not a clean bill of health.
#[test]
fn the_self_check_fails_without_a_readable_manifest() {
    let dir = tempfile::tempdir().unwrap();
    let manifest = dir.path().join("solver-manifest.toml");
    assert_eq!(check(&manifest).0, 1, "absent");
    std::fs::write(&manifest, "[solvers.z3\n").unwrap();
    assert_eq!(check(&manifest).0, 1, "malformed");
}
