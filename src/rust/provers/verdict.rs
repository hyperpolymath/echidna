// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! Shared rules for turning a prover run into a verdict.
//!
//! A backend may say "proved" only when the prover said so, about the whole
//! obligation. Each helper here closes one way of getting that wrong:
//!
//! - [`has_line`] matches a whole output line, so `Invalid` is not `Valid` and
//!   a theorem *named* `proved` is not a verdict.
//! - [`require_success`] refuses the output of a run that failed.
//! - [`single_goal_states`] makes a backend that can state one goal per run
//!   prove every goal. Asserting the negation of each goal in one problem
//!   proves only that *one* of them holds.
//! - [`required_source`] refuses to run a prover on an empty file, which most
//!   provers accept.
//! - [`flatzinc_verdict`] and [`single_conjecture`] do the
//!   same for formats many backends share.
//!
//! When a verdict cannot be settled the answer is an error, never `true`.

use super::process::run_without_input;
use super::sandbox::Command;
use super::ProverKind;
use crate::core::ProofState;
use crate::verification::axiom_tracker::{AxiomTracker, DangerLevel};
use anyhow::{bail, Context, Result};
use std::io::Write;
use std::path::PathBuf;
use std::process::Output;

/// Whether some line of `output`, trimmed, is exactly `verdict`.
pub(crate) fn has_line(output: &str, verdict: &str) -> bool {
    output.lines().any(|line| line.trim() == verdict)
}

/// The first `n` lines of a prover's output, for an error message.
pub(crate) fn excerpt(output: &str) -> String {
    output
        .lines()
        .filter(|line| !line.trim().is_empty())
        .take(10)
        .collect::<Vec<_>>()
        .join("\n")
}

/// Standard output followed by standard error, as text.
pub(crate) fn combined(output: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

/// Refuse the output of a run that did not exit with status 0.
pub(crate) fn require_success(prover: &str, output: &Output) -> Result<()> {
    if output.status.success() {
        return Ok(());
    }
    bail!(
        "{prover} failed ({}): {}",
        output.status,
        excerpt(&combined(output))
    )
}

/// One state per goal, each with the shared context, for a backend that can
/// state a single goal per run. The obligation is proved only when every
/// returned state is. A state with no goals states no obligation: an error.
pub(crate) fn single_goal_states(prover: &str, state: &ProofState) -> Result<Vec<ProofState>> {
    if state.goals.is_empty() {
        bail!("{prover}: the proof state has no goal, so there is nothing to prove");
    }
    Ok(state
        .goals
        .iter()
        .map(|goal| ProofState {
            goals: vec![goal.clone()],
            ..state.clone()
        })
        .collect())
}

/// How comments look in the source stashed under `key`: line markers, and the
/// block delimiters. Listed for the provers whose verdict on a file is, or
/// partly is, that they accepted it.
fn comment_marks(
    key: &str,
) -> (
    &'static [&'static str],
    Option<(&'static str, &'static str)>,
) {
    match key {
        "lean_source" | "lean3_source" => (&["--"], Some(("/-", "-/"))),
        "agda_source" | "cubical_agda_source" | "arend_source" => (&["--"], Some(("{-", "-}"))),
        "idris2_source" => (&["--", "|||"], Some(("{-", "-}"))),
        "coq_source" | "rocq_source" | "matita_source" | "ec_source" | "cameleer_source"
        | "raw_thy_content" | "isabelle_zf_source" | "why3_source" | "hol4_source"
        | "hol_light_source" => (&[], Some(("(*", "*)"))),
        "fstar_source" => (&["//"], Some(("(*", "*)"))),
        "dedukti_source" => (&[], Some(("(;", ";)"))),
        "mercury_source" => (&["%"], Some(("/*", "*/"))),
        "naproche_source" => (&["%", "#"], None),
        "dafny_source" | "boogie_source" => (&["//"], Some(("/*", "*/"))),
        "acl2_source" | "acl2s_source" => (&[";"], Some(("#|", "|#"))),
        _ => (&[], None),
    }
}

/// Whether the source stashed under `key` holds anything but blanks and
/// comments. A prover accepts a file that does not, and proves nothing.
///
/// Blocks are taken to nest. Where a language ends them at the first closer,
/// that can only refuse a file, never pass one.
pub(crate) fn states_something(key: &str, source: &str) -> bool {
    let (line_marks, block) = comment_marks(key);
    let mut rest = source.trim_start_matches('\u{feff}').trim_start();
    while !rest.is_empty() {
        if let Some((open, close)) = block.filter(|(open, _)| rest.starts_with(open)) {
            let mut depth = 0usize;
            loop {
                if rest.starts_with(open) {
                    depth += 1;
                    rest = &rest[open.len()..];
                } else if rest.starts_with(close) {
                    depth -= 1;
                    rest = &rest[close.len()..];
                } else {
                    let mut chars = rest.chars();
                    chars.next();
                    rest = chars.as_str();
                }
                if depth == 0 || rest.is_empty() {
                    break;
                }
            }
        } else if line_marks.iter().any(|mark| rest.starts_with(mark)) {
            rest = rest.split_once('\n').map_or("", |(_, next)| next);
        } else {
            return true;
        }
        rest = rest.trim_start();
    }
    false
}

/// The original source stashed under `key`, or an error when it is missing or
/// states nothing (blank, or comments only).
pub(crate) fn required_source<'a>(
    prover: &str,
    state: &'a ProofState,
    key: &str,
) -> Result<&'a str> {
    match state.metadata.get(key).and_then(|v| v.as_str()) {
        Some(source) if states_something(key, source) => Ok(source),
        _ => bail!("{prover}: no source to check (`{key}` is missing or states nothing)"),
    }
}

/// Refuse a TPTP problem with more than one conjecture. Provers negate each
/// conjecture and look for a contradiction, which proves only that one of
/// them holds.
pub(crate) fn single_conjecture(prover: &str, problem: &str) -> Result<()> {
    let code: String = problem
        .lines()
        // A `%` inside a quoted atom is not a comment; keeping such a line
        // whole can only overcount, which refuses rather than accepts.
        .map(|line| match line.split_once('%') {
            Some((code, _)) if !line.contains(['\'', '"']) => code,
            _ => line,
        })
        .collect::<Vec<_>>()
        .join(" ");
    let conjectures = code
        .split(',')
        .filter(|field| field.trim() == "conjecture")
        .count();
    if conjectures > 1 {
        bail!(
            "{prover}: the problem has {conjectures} conjectures; a refutation would prove \
             only one of them, so state them as one conjunction"
        );
    }
    Ok(())
}

/// Whether `source` assumes a claim or switches a check off, by the axiom
/// tracker's rules for `kind` (`Warning` or worse). The verifier would report
/// success all the same, so the backend refuses such a source, as the Coq
/// backend refuses `Admitted`. A declared `axiom` is `Noted` and is not refused.
pub(crate) fn assumes_a_claim(kind: ProverKind, source: &str) -> bool {
    let found = AxiomTracker::new()
        .scan(kind, source)
        .into_iter()
        .find(|usage| usage.danger_level >= DangerLevel::Warning);
    if let Some(usage) = &found {
        tracing::warn!(
            prover = ?kind,
            construct = %usage.construct,
            line = usage.line,
            "the source assumes a claim or switches a check off; not a proof"
        );
    }
    found.is_some()
}

/// The file to run a prover on: the original file when the state came from
/// one, else the source stashed under `key` in a temporary file (kept alive
/// by the returned guard). A state with neither is an error: the solver input
/// formats that use this cannot state a goal rebuilt from the generic terms.
pub(crate) fn source_file(
    prover: &str,
    state: &ProofState,
    key: &str,
    suffix: &str,
) -> Result<(PathBuf, Option<tempfile::NamedTempFile>)> {
    if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
        return Ok((PathBuf::from(path), None));
    }
    let source = required_source(prover, state, key)?;
    let mut file = tempfile::Builder::new()
        .prefix("echidna-")
        .suffix(suffix)
        .tempfile()
        .with_context(|| format!("{prover}: creating the input file"))?;
    file.write_all(source.as_bytes())
        .with_context(|| format!("{prover}: writing the input file"))?;
    Ok((file.path().to_path_buf(), Some(file)))
}

/// Accept `answer` only if the run also exited with status 0. A refutation
/// stands whatever the status; a claimed proof from a failed run does not.
pub(crate) fn confirmed(prover: &str, output: &Output, answer: Result<bool>) -> Result<bool> {
    let proved = answer?;
    if proved {
        require_success(prover, output)?;
    }
    Ok(proved)
}

/// Verdict of a MiniZinc or FlatZinc solver: proved when it printed a
/// solution, that is the `----------` separator with no status line saying
/// otherwise. The markers are fixed by the FlatZinc specification. A model
/// can print a separator itself (`trace`), but a solver that finds nothing
/// always adds a status line, and that line decides.
pub(crate) fn flatzinc_verdict(solver: &str, output: &str) -> Result<bool> {
    const NO_SOLUTION: [&str; 5] = [
        "=====UNSATISFIABLE=====",
        "=====UNSATorUNBOUNDED=====",
        "=====UNBOUNDED=====",
        "=====UNKNOWN=====",
        "=====ERROR=====",
    ];
    if NO_SOLUTION.iter().any(|status| has_line(output, status)) {
        Ok(false)
    } else if has_line(output, "----------") {
        Ok(true)
    } else {
        bail!("{solver} inconclusive: {}", excerpt(output))
    }
}

/// Run a prover on one file and read its verdict from both output streams.
pub(crate) async fn check_file(
    prover: &str,
    command: &mut Command,
    timeout_secs: u64,
    parse: impl Fn(&str) -> Result<bool>,
) -> Result<bool> {
    let output = run_without_input(prover, command, timeout_secs).await?;
    confirmed(prover, &output, parse(&combined(&output)))
}

/// Answer of a tool that decides one property of its input: the first
/// non-blank output line, `YES` or `NO`, as the termination and confluence
/// competitions fix it. The proof text after it is free prose and may well
/// contain either word.
pub(crate) fn yes_no_verdict(prover: &str, output: &str) -> Result<bool> {
    match output.lines().map(str::trim).find(|l| !l.is_empty()) {
        Some("YES") => Ok(true),
        Some("NO") => Ok(false),
        _ => bail!("{prover} inconclusive or error: {}", excerpt(output)),
    }
}

/// Answer of an OWL reasoner to an entailment query. Only a whole
/// `Entailment: true` or `Entailment: false` line counts. An inconsistent
/// ontology entails everything, so it is an error, not a proof; a consistent
/// one says nothing about the goal.
pub(crate) fn entailment_verdict(prover: &str, output: &str) -> Result<bool> {
    let answer = |wanted: &str| {
        output
            .lines()
            .any(|line| line.trim().eq_ignore_ascii_case(wanted))
    };
    if answer("entailment: false") {
        Ok(false)
    } else if answer("entailment: true") {
        Ok(true)
    } else {
        bail!("{prover} output inconclusive: {}", excerpt(output))
    }
}

/// Check a `parse_result` against outputs and the verdicts they must give;
/// `None` means an error.
#[cfg(test)]
pub(crate) fn assert_verdicts(
    parse: impl Fn(&str) -> Result<bool>,
    cases: &[(&str, Option<bool>)],
) {
    for (output, want) in cases {
        assert_eq!(parse(output).ok(), *want, "{output}");
    }
}

/// A state with one goal per text and no source.
#[cfg(test)]
pub(crate) fn state_of(goals: &[&str]) -> ProofState {
    ProofState {
        goals: goals
            .iter()
            .map(|text| crate::core::Goal {
                id: text.to_string(),
                target: crate::core::Term::Const(text.to_string()),
                hypotheses: vec![],
            })
            .collect(),
        ..ProofState::default()
    }
}

/// Entailment answers every reasoner backend must read the same way. The last
/// is a real `Konclude consistency` line, about the premises only.
#[cfg(test)]
pub(crate) const ENTAILMENT_CASES: &[(&str, Option<bool>)] = &[
    ("Entailment: true\n", Some(true)),
    ("Entailment: false\n", Some(false)),
    ("Entailment: true for 0 of 3 axioms\n", None),
    ("it is not yet known whether the goal is entailed\n", None),
    (
        "{info} 07:20:10:234 >> Ontology 'is entailed' is consistent.\n",
        None,
    ),
];

/// Competition-format answers. Documented, not from a real run.
#[cfg(test)]
pub(crate) const YES_NO_CASES: &[(&str, Option<bool>)] = &[
    ("\nYES\nProof:\n NONE of the rules overlap\n", Some(true)),
    (
        "NO\nProof:\n Terminating or Confluent, YES would need a new order\n",
        Some(false),
    ),
    (
        "MAYBE\nConfluent and Terminating for ground terms: YES\n",
        None,
    ),
    ("ERROR: NOTHING PARSED, EYES open\n", None),
    ("", None),
];

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::{Goal, Term};

    fn goal(id: &str) -> Goal {
        Goal {
            id: id.to_string(),
            target: Term::Const(id.to_string()),
            hypotheses: vec![],
        }
    }

    #[test]
    fn a_verdict_is_a_whole_line() {
        assert!(has_line("x\n  Valid \n", "Valid"));
        assert!(!has_line("Invalid", "Valid"));
        assert!(!has_line("goal Valid: Unknown", "Valid"));
    }

    #[test]
    fn an_excerpt_is_the_first_ten_lines_that_say_something() {
        let output: String = (1..=12).map(|n| format!("line {n}\n \n\n")).collect();
        let lines: Vec<String> = (1..=10).map(|n| format!("line {n}")).collect();
        assert_eq!(excerpt(&output), lines.join("\n"));
    }

    #[test]
    fn every_goal_gets_its_own_state() {
        let mut state = ProofState::default();
        assert!(single_goal_states("P", &state).is_err());
        state.goals = vec![goal("a"), goal("b")];
        state.context.axioms.push("ax".to_string());
        let split = single_goal_states("P", &state).unwrap();
        assert_eq!(split.len(), 2);
        assert_eq!(split[1].goals[0].id, "b");
        assert!(split.iter().all(|s| s.context.axioms == ["ax"]));
    }

    #[test]
    fn a_blank_source_is_refused() {
        let mut state = ProofState::default();
        assert!(required_source("P", &state, "k").is_err());
        state.metadata.insert("k".into(), " \n".into());
        assert!(required_source("P", &state, "k").is_err());
        state.metadata.insert("k".into(), "x".into());
        assert_eq!(required_source("P", &state, "k").unwrap(), "x");
    }

    /// Lines from real MiniZinc 2.8 with Gecode and OR-Tools 9.11 runs.
    #[test]
    fn flatzinc_status_lines_decide() {
        let v = |out| flatzinc_verdict("P", out);
        assert!(v("x = 3;\n----------\n").unwrap());
        assert!(v("x = 2;\n\n----------\n==========\n").unwrap());
        assert!(!v("=====UNSATISFIABLE=====\n").unwrap());
        assert!(!v("=====UNKNOWN=====\n").unwrap());
        // `trace("----------\\n", true)` in an unsatisfiable model.
        assert!(!v("----------\n=====UNSATISFIABLE=====\n").unwrap());
        assert!(v("==========\n").is_err());
        assert!(v("Error: syntax error\n").is_err());
    }

    #[test]
    fn a_source_of_comments_states_nothing() {
        for (key, comments, code) in [
            (
                "lean_source",
                "-- a\n/- b /- c -/ d -/ ",
                "example : True := trivial",
            ),
            ("agda_source", "{- a -}\n-- b", "module M where"),
            ("idris2_source", "||| a\n{- b -}", "total"),
            ("coq_source", "(* a (* b *) c *)\n", "Lemma x : True."),
            ("fstar_source", "// a\n(* b *)", "module M"),
            ("dedukti_source", "(; a ;)", "a : Type."),
            ("mercury_source", "% a\n/* b */", ":- module m."),
            ("naproche_source", "% a\n# b", "Theorem. x = x."),
            ("dafny_source", "/* a */ // b", "lemma l() {}"),
            ("acl2_source", "; a\n#| b |#", "(defthm a t)"),
        ] {
            assert!(!states_something(key, comments), "{key}");
            assert!(!states_something(key, " \n"), "{key}");
            assert!(
                states_something(key, &format!("{comments}\n{code}")),
                "{key}"
            );
            assert!(
                states_something(key, &format!("{code}\n{comments}")),
                "{key}"
            );
        }
        // An open block swallows the rest, as it does for the prover.
        assert!(!states_something("coq_source", "(* Lemma x : True."));
        assert!(!states_something("coq_source", "(* \u{3b1}"));
    }

    #[test]
    fn tptp_takes_one_conjecture() {
        assert!(single_conjecture("P", "fof(a, conjecture, p).").is_ok());
        assert!(single_conjecture("P", "% x, conjecture, y\nfof(a,conjecture,p).").is_ok());
        assert!(single_conjecture("P", "fof(a,conjecture,p). fof(b,\nconjecture\n,q).").is_err());
        // A `%` in quotes hides nothing.
        let quoted = "fof('%',conjecture,p). fof(b,conjecture,q).";
        assert!(single_conjecture("P", quoted).is_err());
    }
}
