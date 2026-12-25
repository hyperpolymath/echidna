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
//! - [`smtlib_verdict`], [`flatzinc_verdict`] and [`single_conjecture`] do the
//!   same for formats many backends share.
//!
//! When a verdict cannot be settled the answer is an error, never `true`.

use crate::core::ProofState;
use anyhow::{bail, Context, Result};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Output, Stdio};
use tokio::process::Command;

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

/// The original source stashed under `key`, or an error when it is missing or
/// blank. A prover run on an empty file succeeds without proving anything.
pub(crate) fn required_source<'a>(
    prover: &str,
    state: &'a ProofState,
    key: &str,
) -> Result<&'a str> {
    match state.metadata.get(key).and_then(|v| v.as_str()) {
        Some(source) if !source.trim().is_empty() => Ok(source),
        _ => bail!("{prover}: no source to check (`{key}` is missing or empty)"),
    }
}

/// Verdict of an SMT-LIB 2 run whose script asserts negated goals: proved
/// when the solver answered `unsat` to every `check-sat`.
///
/// `script` is the input the solver was given. A script with `echo` can print
/// a verdict of its own, which no output parser can tell from the solver's, so
/// it is refused. So is a run that printed an `(error ...)`: solvers drop the
/// failing command and carry on, and the answer is then about another problem.
pub(crate) fn smtlib_verdict(prover: &str, script: &str, output: &str) -> Result<bool> {
    if smtlib_code(script)
        .split(|c: char| c.is_whitespace() || c == '(' || c == ')')
        .any(|token| token == "echo")
    {
        bail!("{prover}: a script that uses `echo` can print its own verdict");
    }
    if let Some(line) = output
        .lines()
        .find(|l| l.trim_start().starts_with("(error"))
    {
        bail!("{prover} reported an error: {}", line.trim());
    }
    let answers: Vec<&str> = output
        .lines()
        .map(str::trim)
        .filter(|l| matches!(*l, "sat" | "unsat" | "unknown" | "timeout"))
        .collect();
    if answers.is_empty() {
        bail!("{prover} inconclusive: {}", excerpt(output));
    }
    Ok(answers.iter().all(|a| *a == "unsat"))
}

/// `script` without SMT-LIB comments, string literals and quoted symbols.
fn smtlib_code(script: &str) -> String {
    let mut code = String::with_capacity(script.len());
    let mut chars = script.chars();
    while let Some(c) = chars.next() {
        let end = match c {
            ';' => '\n',
            '"' => '"',
            '|' => '|',
            _ => {
                code.push(c);
                continue;
            },
        };
        let _ = chars.by_ref().find(|&d| d == end);
        code.push(' ');
    }
    code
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
    let output = tokio::time::timeout(
        std::time::Duration::from_secs(timeout_secs),
        command.stdin(Stdio::null()).kill_on_drop(true).output(),
    )
    .await
    .with_context(|| format!("{prover} timed out"))?
    .with_context(|| format!("Failed to run {prover}"))?;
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

/// SMT-LIB answers every such backend must read the same way. The error line
/// is what OpenSMT 2.7.0 prints for `(assert (not zz))(assert false)`.
#[cfg(test)]
pub(crate) const SMTLIB_CASES: &[(&str, Option<bool>)] = &[
    ("unsat", Some(true)),
    ("unsat\nsat", Some(false)),
    ("unknown", Some(false)),
    ("(error \"Unknown symbol `zz '\")\n\nunsat", None),
    ("", None),
];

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

    #[test]
    fn smtlib_needs_unsat_for_every_check() {
        let v = |out| smtlib_verdict("P", "(check-sat)", out);
        assert!(v("unsat\n").unwrap());
        assert!(!v("sat\n").unwrap());
        assert!(!v("unsat\nsat\n").unwrap());
        assert!(!v("unknown\n").unwrap());
        assert!(v("").is_err());
        assert!(v("(error \"line 1: unknown constant\")\nunsat\n").is_err());
    }

    #[test]
    fn smtlib_echo_cannot_forge_a_verdict() {
        assert!(smtlib_verdict("P", "( echo \"unsat\")", "unsat\n").is_err());
        assert!(smtlib_verdict("P", "; echo\n(check-sat)", "unsat\n").unwrap());
        assert!(smtlib_verdict("P", "(assert (= |echo| 1))", "unsat\n").unwrap());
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
    fn tptp_takes_one_conjecture() {
        assert!(single_conjecture("P", "fof(a, conjecture, p).").is_ok());
        assert!(single_conjecture("P", "% x, conjecture, y\nfof(a,conjecture,p).").is_ok());
        assert!(single_conjecture("P", "fof(a,conjecture,p). fof(b,\nconjecture\n,q).").is_err());
    }
}
