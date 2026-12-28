// SPDX-License-Identifier: MPL-2.0
//
//! Lists that are written down more than once must say the same thing.
//!
//! The codes of the FFI (which prover, which status, which term, which tactic)
//! are stated in Rust, Idris 2, Zig, C and Chapel. A copy that drifts makes a
//! caller run another prover than the one it named, and nothing fails: the
//! GraphQL server did that for some sixty provers. Where a copy could be
//! deleted it was; these are the copies that another language needs.

use echidna::ffi::{kind_from_u8, kind_to_u8};
use echidna::provers::ProverKind;
use regex::Regex;
use std::collections::BTreeMap;
use std::path::Path;
use strum::IntoEnumIterator;

/// Names against codes. The languages differ in their underscores, so those
/// are dropped. Case counts: Mizar and MizAR are two provers.
type Table = BTreeMap<String, i64>;

/// The first `rows` codes of `table`, with the names as C spells them.
fn in_c(table: &Table, rows: i64) -> Table {
    table
        .iter()
        .filter(|(_, code)| **code < rows)
        .map(|(name, code)| (name.to_uppercase(), *code))
        .collect()
}

fn read(path: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(path);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// The rows `row` (name, then code) matches in the part of `text` from `start`
/// to the next `end`. A name or a code that occurs twice is a fault.
fn table(text: &str, start: &str, end: &str, row: &str) -> Result<Table, String> {
    let from = text.find(start).ok_or(format!("no `{start}`"))? + start.len();
    let part = &text[from..];
    let part = &part[..part.find(end).ok_or(format!("no `{end}`"))?];
    let mut out = Table::new();
    for found in Regex::new(row).unwrap().captures_iter(part) {
        let (name, code) = (
            found["name"].replace('_', ""),
            found["code"].parse().unwrap(),
        );
        if out.values().any(|seen| *seen == code) {
            return Err(format!("{code} is used twice"));
        }
        if out.insert(name.clone(), code).is_some() {
            return Err(format!("{name} is listed twice"));
        }
    }
    if out.is_empty() {
        return Err(format!("no rows after `{start}`"));
    }
    Ok(out)
}

/// `copy` says of its `rows` names what `source` says of them.
fn agrees(copy: &Table, source: &Table, rows: usize) -> Result<(), String> {
    for (name, code) in copy {
        match source.get(name) {
            Some(expected) if expected == code => {},
            Some(expected) => return Err(format!("{name} is {code}, not {expected}")),
            None => return Err(format!("{name} is unknown")),
        }
    }
    if copy.len() != rows {
        return Err(format!("{} rows, not {rows}", copy.len()));
    }
    Ok(())
}

fn prover_codes() -> Table {
    ProverKind::iter()
        .map(|kind| (format!("{kind:?}"), i64::from(kind_to_u8(kind))))
        .collect()
}

const C_ROW: &str = r"(?m)^\s*ECHIDNA_[A-Z]+?_(?P<name>\w+)\s*=\s*(?P<code>-?\d+)";
const RUST_ROW: &str = r"(?m)^\s*(?P<name>\w+) = (?P<code>-?\d+),";
const FFI: &str = "src/rust/ffi/mod.rs";
const TYPES: &str = "src/abi/EchidnaABI/Types.idr";
const CODES: &str = "src/abi/EchidnaABI/ProverCode.idr";
const ZIG: &str = "src/zig/ffi/echidna_ffi.zig";
const HEADER: &str = "src/zig/ffi/echidna_ffi.h";
const ABI_HEADER: &str = "generated/abi/echidna_ffi.h";

/// The rows of an Idris 2 function from a name to its code.
fn idris(path: &str, function: &str) -> Result<Table, String> {
    let row = format!(r"(?m)^{function}\s+(?:Ffi|Term|Tactic)?(?P<name>\w+)\s*=\s*(?P<code>-?\d+)");
    table(&read(path), &format!("\n{function} : "), "\n|||", &row)
}

#[test]
fn every_prover_has_one_code_and_every_code_its_prover() {
    let codes: Vec<u8> = ProverKind::iter().map(kind_to_u8).collect();
    for kind in ProverKind::iter() {
        assert_eq!(kind_from_u8(kind_to_u8(kind)), Some(kind));
    }
    for code in 0..=u8::MAX {
        assert_eq!(
            kind_from_u8(code).is_some(),
            codes.contains(&code),
            "{code}"
        );
    }
}

/// The name of a prover, as every report prints it, selects that prover.
#[test]
fn the_name_of_a_prover_selects_it() {
    let wrong: Vec<String> = ProverKind::iter()
        .filter_map(|kind| {
            let name = format!("{kind:?}");
            let read = name.parse::<ProverKind>();
            (read.as_ref().ok() != Some(&kind)).then(|| format!("{name}: {read:?}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

#[test]
fn the_prover_codes_are_the_same_in_every_language() {
    let source = prover_codes();
    let all = source.len();
    let decoder = table(
        &read(CODES).replace("Just ", ""),
        "\nbackendFromU8 : ",
        "\n|||",
        r"(?m)^backendFromU8 (?P<code>\d+)\s*= (?P<name>\w+)",
    );
    let zig = table(&read(ZIG), "const ProverKind = enum(u8) {", "}", RUST_ROW);
    let c = |path| {
        table(
            &read(path),
            "ECHIDNA_ERROR_UNKNOWN",
            "EchidnaProverKind",
            C_ROW,
        )
    };
    // The hand-written header has its prover list before the status list.
    let header = table(&read(HEADER), "typedef enum {", "EchidnaProverKind", C_ROW);
    for (name, copy, rows) in [
        ("Idris 2 backendToU8", idris(CODES, "backendToU8"), all),
        ("Idris 2 backendFromU8", decoder, all),
        ("Idris 2 proverKindToU8", idris(TYPES, "proverKindToU8"), 30),
        ("Zig ProverKind", zig, 13),
        ("the C header", header, 13),
        ("the ABI's C header", c(ABI_HEADER), 30),
    ] {
        let copy = copy.unwrap_or_else(|e| panic!("{name}: {e}"));
        let source = if name.contains("C header") {
            in_c(&source, 30)
        } else {
            source.clone()
        };
        agrees(&copy, &source, rows).unwrap_or_else(|e| panic!("{name}: {e}"));
    }
}

/// Chapel numbers its thirty provers its own way, in four places.
#[test]
fn chapels_prover_ids_are_the_same_in_all_four_places() {
    let search = read("src/rust/proof_search.rs");
    let list = search.split("CHAPEL_PROVERS: [ProverKind; 30] = [").nth(1);
    let list = list.unwrap().split("];").next().unwrap();
    let source: Table = Regex::new(r"ProverKind::(\w+)")
        .unwrap()
        .captures_iter(list)
        .enumerate()
        .map(|(id, name)| (name[1].to_string(), id as i64))
        .collect();
    for name in source.keys() {
        assert!(prover_codes().contains_key(name), "{name} is unknown");
    }
    for (path, start, end, row) in [
        (
            "src/zig_ffi/chapel_ffi_exports.h",
            "Prover ID constants",
            "#define PROVER_COUNT",
            r"(?m)^#define PROVER_(?P<name>\w+)\s+(?P<code>\d+)",
        ),
        (
            "src/zig_ffi/chapel_bridge.zig",
            "const ProverKind = enum(c_int) {",
            "pub const count",
            RUST_ROW,
        ),
        (
            "src/chapel/chapel_ffi_exports.chpl",
            "Prover ID constants",
            "// Category constants",
            r"(?m)^const PROVER_(?P<name>\w+): c_int\s*= (?P<code>\d+);",
        ),
        (
            "src/chapel/parallel_proof_search.chpl",
            "provers[0]",
            "\n}",
            r#"new ProverInfo\((?P<code>\d+),\s*"(?P<name>\w+)""#,
        ),
    ] {
        let copy = table(&read(path), start, end, row).unwrap_or_else(|e| panic!("{path}: {e}"));
        let source = if path.ends_with("bridge.zig") || path.ends_with("search.chpl") {
            source.clone()
        } else {
            in_c(&source, 30)
        };
        agrees(&copy, &source, 30).unwrap_or_else(|e| panic!("{path}: {e}"));
    }
}

#[test]
fn the_status_term_and_tactic_codes_are_the_same_in_every_language() {
    let rust = |name: &str| table(&read(FFI), &format!("pub enum {name} {{"), "\n}", RUST_ROW);
    let c = |path: &str, start: &str, end: &str| {
        let row = C_ROW.replace("_[A-Z]+?_", "_(?:TERM_|TACTIC_)?");
        table(&read(path), start, end, &row)
    };
    let zig = table(&read(ZIG), "const Status = enum(i32) {", "}", RUST_ROW);
    let (status, term, tactic) = ("FfiStatus", "FfiTermKind", "FfiTacticKind");
    for (what, name, copy) in [
        ("Idris 2", status, idris(TYPES, "ffiStatusToI32")),
        ("Idris 2", term, idris(TYPES, "termKindToU8")),
        ("Idris 2", tactic, idris(TYPES, "tacticKindToU8")),
        ("Zig", status, zig),
        (
            "the C header",
            status,
            c(HEADER, "/** Status codes */", "}"),
        ),
        ("the C header", term, c(HEADER, "/** Term kind */", "}")),
        ("the C header", tactic, c(HEADER, "/** Tactic kind */", "}")),
        (
            "the ABI's C header",
            status,
            c(ABI_HEADER, "typedef enum {", "}"),
        ),
    ] {
        let mut source = rust(name).unwrap_or_else(|e| panic!("{name}: {e}"));
        let copy = copy.unwrap_or_else(|e| panic!("{what} {name}: {e}"));
        {
            if what.contains("C header") {
                source = in_c(&source, 100);
            }
            agrees(&copy, &source, source.len())
        }
        .unwrap_or_else(|e| panic!("{what} {name}: {e}"));
    }
}

/// The check itself: each way a copy can drift is refused, by name.
#[test]
fn a_drifted_copy_is_refused() {
    let source = Table::from([("A".into(), 0), ("B".into(), 1), ("C".into(), 2)]);
    let check = |text: &str| {
        table(&format!("{{\n{text}}}"), "{", "}", RUST_ROW).and_then(|t| agrees(&t, &source, 3))
    };
    assert_eq!(check("A = 0,\nB = 1,\nC = 2,\n"), Ok(()));
    for (text, complaint) in [
        ("A = 0,\nB = 2,\nC = 1,\n", "B is 2, not 1"),
        ("A = 0,\nB = 1,\n", "2 rows, not 3"),
        ("A = 0,\nB = 1,\nC = 2,\nD = 3,\n", "D is unknown"),
        ("A = 0,\nB = 1,\nC = 1,\n", "1 is used twice"),
        ("A = 0,\nB = 1,\nA = 2,\n", "A is listed twice"),
        ("", "no rows after `{`"),
    ] {
        assert_eq!(check(text), Err(complaint.to_string()), "{text}");
    }
}

/// VeriSimDB's names lead back to the prover they were written for, and its
/// catch-all name leads to none.
#[cfg(feature = "verisim")]
#[test]
fn a_verisimdb_name_leads_back_to_its_prover() {
    use echidna::{dispatch::prover_kind_from_str, verisim_bridge::prover_kind_to_str};
    for kind in ProverKind::iter() {
        let name = prover_kind_to_str(kind);
        let expected = (name != "other").then_some(kind);
        assert_eq!(prover_kind_from_str(name), expected, "{name}");
    }
}
