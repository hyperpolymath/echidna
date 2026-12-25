// SPDX-FileCopyrightText: 2025 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! Common test utilities for ECHIDNA test suite
#![allow(dead_code)]

use echidna::core::{Context, Goal, Hypothesis, ProofState, Term};
use echidna::provers::{ProverConfig, ProverKind};
use std::collections::HashMap;
use std::path::{Path, PathBuf};

pub mod assertions;
pub mod generators;
pub mod mock_prover;

/// Create a simple test proof state with one goal
pub fn simple_proof_state() -> ProofState {
    ProofState {
        goals: vec![Goal {
            id: "goal1".to_string(),
            hypotheses: vec![],
            target: Term::Const("true".to_string()),
        }],
        context: Context::default(),
        proof_script: vec![],
        metadata: HashMap::new(),
    }
}

/// Create a proof state with multiple goals
pub fn multi_goal_proof_state() -> ProofState {
    ProofState {
        goals: vec![
            Goal {
                id: "goal1".to_string(),
                hypotheses: vec![],
                target: Term::App {
                    func: Box::new(Term::Const("eq".to_string())),
                    args: vec![Term::Var("x".to_string()), Term::Var("x".to_string())],
                },
            },
            Goal {
                id: "goal2".to_string(),
                hypotheses: vec![Hypothesis {
                    name: "h".to_string(),
                    ty: Term::Const("P".to_string()),
                    body: None,
                    type_info: None,
                }],
                target: Term::Const("Q".to_string()),
            },
        ],
        context: Context::default(),
        proof_script: vec![],
        metadata: HashMap::new(),
    }
}

/// Create a test configuration for a prover
pub fn test_prover_config(kind: ProverKind) -> ProverConfig {
    let executable = match kind {
        ProverKind::Agda => "agda",
        ProverKind::Coq => "coqc",
        ProverKind::Lean => "lean",
        ProverKind::Isabelle => "isabelle",
        ProverKind::Z3 => "z3",
        ProverKind::CVC5 => "cvc5",
        ProverKind::Metamath => "metamath",
        ProverKind::HOLLight => "ocaml",
        ProverKind::Mizar => "mizf",
        ProverKind::PVS => "pvs",
        ProverKind::ACL2 => "acl2",
        ProverKind::HOL4 => "hol",
        ProverKind::Idris2 => "idris2",
        ProverKind::Vampire => "vampire",
        ProverKind::EProver => "eprover",
        ProverKind::SPASS => "SPASS",
        ProverKind::AltErgo => "alt-ergo",
        ProverKind::FStar => "fstar.exe",
        ProverKind::Dafny => "dafny",
        ProverKind::Why3 => "why3",
        ProverKind::TLAPS => "tlapm",
        ProverKind::Twelf => "twelf-server",
        ProverKind::Nuprl => "nuprl",
        ProverKind::Minlog => "minlog",
        ProverKind::Imandra => "imandra",
        ProverKind::GLPK => "glpsol",
        ProverKind::SCIP => "scip",
        ProverKind::MiniZinc => "minizinc",
        ProverKind::Chuffed => "fzn-chuffed",
        ProverKind::ORTools => "ortools_solve",
        ProverKind::TypedWasm => "typed-wasm",
        ProverKind::SPIN => "spin",
        ProverKind::CBMC => "cbmc",
        ProverKind::SeaHorn => "seahorn",
        ProverKind::CaDiCaL => "cadical",
        ProverKind::Kissat => "kissat",
        ProverKind::MiniSat => "minisat",
        ProverKind::NuSMV => "NuSMV",
        ProverKind::TLC => "tlc",
        ProverKind::Alloy => "alloy",
        ProverKind::Prism => "prism",
        ProverKind::UPPAAL => "uppaal",
        ProverKind::FramaC => "frama-c",
        ProverKind::Viper => "viper",
        ProverKind::Tamarin => "tamarin-prover",
        ProverKind::ProVerif => "proverif",
        ProverKind::KeY => "key",
        ProverKind::DReal => "dreal",
        ProverKind::ABC => "abc",
        // HP ecosystem: route through typell (or the two named exceptions).
        // Delegated to the lib-level default_executable so the test harness
        // stays in sync with provers/mod.rs automatically.
        k if k.is_hp_ecosystem() => k.default_executable(),
        _ => "unknown",
    };

    ProverConfig {
        executable: PathBuf::from(executable),
        library_paths: vec![],
        args: vec![],
        timeout: 10,           // 10 seconds for tests
        neural_enabled: false, // Disable neural for basic tests
        gnn_api_url: None,
        project_root: None,
        sandbox: echidna::provers::SandboxMode::None,
    }
}

/// Get path to proof examples for a prover
pub fn proof_examples_dir(kind: ProverKind) -> PathBuf {
    let subdir = match kind {
        ProverKind::Agda => "agda",
        ProverKind::Coq => "coq",
        ProverKind::Lean => "lean",
        ProverKind::Isabelle => "isabelle",
        ProverKind::Z3 => "z3",
        ProverKind::CVC5 => "cvc5",
        ProverKind::Metamath => "metamath",
        ProverKind::HOLLight => "hol_light",
        ProverKind::Mizar => "mizar",
        ProverKind::PVS => "pvs",
        ProverKind::ACL2 => "acl2",
        ProverKind::HOL4 => "hol4",
        ProverKind::Idris2 => "idris2",
        ProverKind::Vampire => "vampire",
        ProverKind::EProver => "eprover",
        ProverKind::SPASS => "spass",
        ProverKind::AltErgo => "alt_ergo",
        ProverKind::FStar => "fstar",
        ProverKind::Dafny => "dafny",
        ProverKind::Why3 => "why3",
        ProverKind::TLAPS => "tlaps",
        ProverKind::Twelf => "twelf",
        ProverKind::Nuprl => "nuprl",
        ProverKind::Minlog => "minlog",
        ProverKind::Imandra => "imandra",
        ProverKind::GLPK => "glpk",
        ProverKind::SCIP => "scip",
        ProverKind::MiniZinc => "minizinc",
        ProverKind::Chuffed => "chuffed",
        ProverKind::ORTools => "ortools",
        ProverKind::TypedWasm => "typed_wasm",
        ProverKind::SPIN => "spin",
        ProverKind::CBMC => "cbmc",
        ProverKind::SeaHorn => "seahorn",
        ProverKind::CaDiCaL => "cadical",
        ProverKind::Kissat => "kissat",
        ProverKind::MiniSat => "minisat",
        ProverKind::NuSMV => "nusmv",
        ProverKind::TLC => "tlc",
        ProverKind::Alloy => "alloy",
        ProverKind::Prism => "prism",
        ProverKind::UPPAAL => "uppaal",
        ProverKind::FramaC => "framac",
        ProverKind::Viper => "viper",
        ProverKind::Tamarin => "tamarin",
        ProverKind::ProVerif => "proverif",
        ProverKind::KeY => "key",
        ProverKind::DReal => "dreal",
        ProverKind::ABC => "abc",
        // HP ecosystem: route through typell (or the two named exceptions).
        // Delegated to the lib-level default_executable so the test harness
        // stays in sync with provers/mod.rs automatically.
        k if k.is_hp_ecosystem() => k.default_executable(),
        _ => "unknown",
    };

    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("proofs")
        .join(subdir)
}

/// Find all proof files for a prover
pub fn find_proof_files(kind: ProverKind) -> Vec<PathBuf> {
    let dir = proof_examples_dir(kind);
    if !dir.exists() {
        return vec![];
    }

    let extensions = match kind {
        ProverKind::Agda => vec!["agda"],
        ProverKind::Coq => vec!["v"],
        ProverKind::Lean => vec!["lean"],
        ProverKind::Isabelle => vec!["thy"],
        ProverKind::Z3 | ProverKind::CVC5 | ProverKind::AltErgo => vec!["smt2"],
        ProverKind::Metamath => vec!["mm"],
        ProverKind::HOLLight => vec!["ml"],
        ProverKind::Mizar => vec!["miz"],
        ProverKind::PVS => vec!["pvs"],
        ProverKind::ACL2 => vec!["lisp"],
        ProverKind::HOL4 => vec!["sml"],
        ProverKind::Idris2 => vec!["idr"],
        ProverKind::Vampire | ProverKind::EProver => vec!["p", "tptp"],
        ProverKind::SPASS => vec!["dfg"],
        ProverKind::FStar => vec!["fst", "fsti"],
        ProverKind::Dafny => vec!["dfy"],
        ProverKind::Why3 => vec!["why", "mlw"],
        ProverKind::TLAPS => vec!["tla"],
        ProverKind::Twelf => vec!["elf"],
        ProverKind::Nuprl => vec!["nuprl"],
        ProverKind::Minlog => vec!["minlog"],
        ProverKind::Imandra => vec!["iml"],
        ProverKind::GLPK => vec!["lp", "mps"],
        ProverKind::SCIP => vec!["pip", "zpl"],
        ProverKind::MiniZinc => vec!["mzn", "dzn"],
        ProverKind::Chuffed => vec!["fzn"],
        ProverKind::ORTools => vec!["or", "proto"],
        ProverKind::TypedWasm => vec!["wasm", "wat"],
        ProverKind::SPIN => vec!["pml", "promela"],
        ProverKind::CBMC => vec!["c", "i"],
        ProverKind::SeaHorn => vec!["c", "bc", "ll"],
        ProverKind::CaDiCaL | ProverKind::Kissat | ProverKind::MiniSat => vec!["cnf", "dimacs"],
        ProverKind::NuSMV => vec!["smv"],
        ProverKind::TLC => vec!["tla"],
        ProverKind::Alloy => vec!["als"],
        ProverKind::Prism => vec!["prism", "nm", "pm"],
        ProverKind::UPPAAL => vec!["xml", "xta"],
        ProverKind::FramaC => vec!["c", "i"],
        ProverKind::Viper => vec!["vpr", "sil"],
        ProverKind::Tamarin => vec!["spthy"],
        ProverKind::ProVerif => vec!["pv"],
        ProverKind::KeY => vec!["java", "key"],
        ProverKind::DReal => vec!["smt2", "dr"],
        ProverKind::ABC => vec!["blif", "aig"],
        // HP ecosystem: discipline-tagged source, no fixed extension.
        k if k.is_hp_ecosystem() => vec!["tll"],
        _ => vec![],
    };

    let mut files = vec![];
    if let Ok(entries) = std::fs::read_dir(&dir) {
        for entry in entries.flatten() {
            let path = entry.path();
            if let Some(ext) = path.extension() {
                if extensions.iter().any(|e| ext == *e) {
                    files.push(path);
                }
            }
        }
    }
    files
}

/// Create a simple term for testing
pub fn simple_term() -> Term {
    Term::App {
        func: Box::new(Term::Const("add".to_string())),
        args: vec![Term::Const("1".to_string()), Term::Const("2".to_string())],
    }
}

/// Create a lambda term for testing
pub fn lambda_term() -> Term {
    Term::Lambda {
        param: "x".to_string(),
        param_type: Some(Box::new(Term::Universe(0))),
        body: Box::new(Term::Var("x".to_string())),
    }
}

/// Create a pi type for testing
pub fn pi_term() -> Term {
    Term::Pi {
        param: "A".to_string(),
        param_type: Box::new(Term::Universe(0)),
        body: Box::new(Term::App {
            func: Box::new(Term::Const("List".to_string())),
            args: vec![Term::Var("A".to_string())],
        }),
    }
}

/// Create a complex nested term for testing
pub fn complex_term() -> Term {
    Term::App {
        func: Box::new(Term::Const("forall".to_string())),
        args: vec![Term::Lambda {
            param: "x".to_string(),
            param_type: Some(Box::new(Term::Universe(0))),
            body: Box::new(Term::App {
                func: Box::new(Term::Const("eq".to_string())),
                args: vec![Term::Var("x".to_string()), Term::Var("x".to_string())],
            }),
        }],
    }
}

/// Whether a prover's executable is on PATH. A test that finds it missing
/// skips itself, which looks like a pass, so a run that is meant to have a
/// prover names its executable in `ECHIDNA_REQUIRE_PROVERS` (comma-separated,
/// for example `z3,cvc5`): a named prover that is missing then fails.
pub fn is_prover_available(kind: ProverKind) -> bool {
    let executable = test_prover_config(kind).executable;
    let found = which::which(&executable).is_ok();
    let required = std::env::var("ECHIDNA_REQUIRE_PROVERS").unwrap_or_default();
    assert!(
        found
            || !required
                .split(',')
                .any(|p| executable == Path::new(p.trim())),
        "NOT RUN: {} is required by ECHIDNA_REQUIRE_PROVERS and is not on PATH",
        executable.display()
    );
    found
}

/// Skip test if prover is not available
#[macro_export]
macro_rules! require_prover {
    ($kind:expr) => {
        if !$crate::common::is_prover_available($kind) {
            eprintln!("Skipping test: {} not available", stringify!($kind));
            return;
        }
    };
}

/// Assert that two terms are structurally equal
pub fn assert_term_eq(left: &Term, right: &Term) {
    pretty_assertions::assert_eq!(left, right);
}

/// Assert that a proof state has no goals (is complete)
pub fn assert_proof_complete(state: &ProofState) {
    assert!(
        state.goals.is_empty(),
        "Expected proof to be complete, but {} goals remain",
        state.goals.len()
    );
}

/// Assert that a proof state has exactly n goals
pub fn assert_goal_count(state: &ProofState, expected: usize) {
    assert_eq!(
        state.goals.len(),
        expected,
        "Expected {} goals, but found {}",
        expected,
        state.goals.len()
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_simple_proof_state() {
        let state = simple_proof_state();
        assert_eq!(state.goals.len(), 1);
        assert_eq!(state.goals[0].id, "goal1");
    }

    #[test]
    fn test_multi_goal_proof_state() {
        let state = multi_goal_proof_state();
        assert_eq!(state.goals.len(), 2);
    }

    #[test]
    fn test_proof_examples_dir() {
        let dir = proof_examples_dir(ProverKind::Agda);
        assert!(dir.to_str().unwrap().contains("agda"));
    }

    #[test]
    fn test_simple_term() {
        let term = simple_term();
        assert!(matches!(term, Term::App { .. }));
    }

    #[test]
    fn test_lambda_term() {
        let term = lambda_term();
        assert!(matches!(term, Term::Lambda { .. }));
    }

    #[test]
    fn test_pi_term() {
        let term = pi_term();
        assert!(matches!(term, Term::Pi { .. }));
    }
}
