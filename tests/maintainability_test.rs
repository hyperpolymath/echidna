// SPDX-License-Identifier: MPL-2.0
//! Somebody who has never seen echidna finds the way: every file says what it is
//! for, and the pages that describe the code and its settings describe what is there.

use regex::Regex;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

const SETTINGS: &str = "docs/ENV-VARS.adoc";
const MAP: &str = "docs/ARCHITECTURE.adoc";

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn read(path: impl AsRef<Path>) -> String {
    let path = root().join(path);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// The Rust files of the program, without tests and generated files.
fn sources() -> Vec<PathBuf> {
    let mut dirs = vec![root().join("src/rust"), root().join("crates")];
    let mut files = Vec::new();
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                if !["target", "tests"].iter().any(|name| path.ends_with(name)) {
                    dirs.push(path);
                }
            } else if path.extension().is_some_and(|kind| kind == "rs") {
                files.push(path);
            }
        }
    }
    assert!(files.len() > 200, "{}", files.len());
    files
}

#[test]
fn every_file_says_what_it_is_for() {
    let silent: Vec<_> = sources()
        .into_iter()
        .filter(|path| !read(path).lines().any(|line| line.starts_with("//! ")))
        .collect();
    assert!(silent.is_empty(), "no `//!` in {silent:#?}");
}

/// Every setting that the code reads is on the page of settings, and every one on
/// the page is read somewhere.
#[test]
fn every_setting_is_documented() {
    let reads = Regex::new(r#"env::var(?:_os)?\(\s*"([A-Z][A-Z0-9_]+)""#).unwrap();
    let mut code = BTreeSet::new();
    for path in sources() {
        let text = read(path);
        let program = text.split("#[cfg(test)]").next().unwrap();
        code.extend(reads.captures_iter(program).map(|c| c[1].to_string()));
    }
    assert!(code.len() > 10, "{code:?}");
    // The system's own, which everybody knows.
    let page = read(SETTINGS);
    let missing: Vec<_> = code
        .iter()
        .filter(|name| !["HOME", "PATH"].contains(&name.as_str()))
        .filter(|name| !page.contains(&format!("`+{name}+`")))
        .collect();
    assert!(missing.is_empty(), "not in {SETTINGS}: {missing:?}");

    let row = Regex::new(r"(?m)^\|`\+(ECHIDNA_\w+)\+`").unwrap();
    let elsewhere = |name: &str| {
        // Settings of the interface servers and of the training scripts.
        let mut dirs = vec![root().join("src"), root().join("container")];
        while let Some(dir) = dirs.pop() {
            for entry in std::fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    dirs.push(path);
                } else if std::fs::read_to_string(&path).is_ok_and(|text| text.contains(name)) {
                    return true;
                }
            }
        }
        false
    };
    let unread: Vec<_> = row
        .captures_iter(&page)
        .map(|c| c[1].to_string())
        .filter(|name| !code.contains(name) && !elsewhere(name))
        .collect();
    assert!(unread.is_empty(), "nothing reads {unread:?}");
}

/// The pages name files and directories that exist, and the map names every part.
#[test]
fn the_map_shows_what_is_there() {
    let path = Regex::new(
        r"`\+((?:src|crates|scripts|docs|config|container|ffi|tests)/[\w./-]*?)(?::\d+)?\+`",
    )
    .unwrap();
    for page in [SETTINGS, MAP] {
        let text = read(page);
        let named: BTreeSet<_> = path
            .captures_iter(&text)
            .map(|c| c[1].to_string())
            .collect();
        assert!(named.len() > 5, "{page}: {named:?}");
        let gone: Vec<_> = named
            .iter()
            .filter(|name| !root().join(name).exists())
            .collect();
        assert!(gone.is_empty(), "{page} names {gone:?}");
    }
    let map = read(MAP);
    for entry in std::fs::read_dir(root().join("crates")).unwrap() {
        let name = entry.unwrap().file_name().into_string().unwrap();
        let short = name.trim_start_matches("echidna");
        assert!(
            map.contains(&format!("`+{name}+`")) || map.contains(&format!("`+{short}+`")),
            "{MAP} does not name {name}"
        );
    }
}
