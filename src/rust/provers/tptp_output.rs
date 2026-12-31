// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! Shared TPTP output parser for higher-order and first-order ATPs
//!
//! Parses SZS (Standard Zero Substitution) status lines produced by TPTP-compliant
//! provers including Leo-III, Satallax, Lash, agsyHOL, Vampire, E-Prover, etc.

use super::process::run;
use super::sandbox::Command;
use super::{verdict, ProverConfig};
use crate::core::{Goal, ProofState, Term};
use anyhow::{bail, Context, Result};
use std::process::Output;

/// The SZS statuses a prover reported, in order.
///
/// A status line is `SZS status <Status>` with an optional comment marker in
/// front (`%` or `#`), as in `% SZS status Theorem for problem.p`. The words
/// anywhere else in a line are not a verdict.
fn szs_statuses(output: &str) -> Vec<&str> {
    output
        .lines()
        .filter_map(|line| {
            line.trim_start_matches(['%', '#', ' ', '\t'])
                .strip_prefix("SZS status ")?
                .split_whitespace()
                .next()
        })
        .collect()
}

/// Verdict of the reported statuses: proved when there is one and every one
/// is in `proved`, an error when the prover reported an error status.
fn szs_verdict(statuses: &[&str], proved: &[&str]) -> Result<bool> {
    if let Some(error) = statuses.iter().find(|s| s.ends_with("Error")) {
        bail!("Prover error: SZS status {error}");
    }
    Ok(!statuses.is_empty() && statuses.iter().all(|s| proved.contains(s)))
}

/// Parse TPTP prover output for SZS status indicators
///
/// Returns `Ok(true)` if status indicates theorem proved (Theorem)
/// Returns `Ok(false)` if status indicates non-proof (CounterSatisfiable, Satisfiable, etc.)
/// or no status was reported
/// Returns `Err` if a prover error was reported (`InputError`, `SyntaxError`, ...)
pub fn parse_szs_status(output: &str) -> Result<bool> {
    szs_verdict(&szs_statuses(output), &["Theorem"])
}

/// Like [`parse_szs_status`], for a refutation prover that also takes clause
/// problems: `Unsatisfiable` is its proof when the problem states a
/// `negated_conjecture` (which [`problems`] checks). An output with no status
/// is an error.
pub(crate) fn parse_szs_refutation(prover: &str, output: &str) -> Result<bool> {
    let statuses = szs_statuses(output);
    if statuses.is_empty() {
        bail!(
            "{prover} inconclusive or error: {}",
            verdict::excerpt(output)
        );
    }
    szs_verdict(&statuses, &["Theorem", "Unsatisfiable"])
}

/// `problem` without comments, and with quoted names and strings blanked, so
/// that neither can hide or imitate a formula role.
fn tptp_code(problem: &str) -> String {
    let mut code = String::with_capacity(problem.len());
    let mut chars = problem.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '%' => {
                let _ = chars.by_ref().find(|&d| d == '\n');
                code.push(' ');
            },
            '/' if chars.peek() == Some(&'*') => {
                chars.next();
                let mut last = ' ';
                for d in chars.by_ref() {
                    if last == '*' && d == '/' {
                        break;
                    }
                    last = d;
                }
                code.push(' ');
            },
            '\'' | '"' => {
                while let Some(d) = chars.next() {
                    if d == '\\' {
                        chars.next();
                    } else if d == c {
                        break;
                    }
                }
                code.push('q');
            },
            _ => code.push(c),
        }
    }
    code
}

/// Refuse a TPTP problem that does not state exactly one conjecture. With
/// several, a refutation proves only one of them; with none, it proves only
/// that the axioms contradict each other. A clause problem states its
/// conjecture as `negated_conjecture` clauses. A conjecture in an included
/// file cannot be seen here, so a problem with an `include` may show none.
pub(crate) fn one_conjecture(prover: &str, problem: &str) -> Result<()> {
    let code = tptp_code(problem);
    verdict::single_conjecture(prover, &code)?;
    let stated = code
        .split(',')
        .any(|field| matches!(field.trim(), "conjecture" | "negated_conjecture"));
    if !stated && !code.contains("include(") {
        bail!("{prover}: the problem states no conjecture, so there is nothing to prove");
    }
    Ok(())
}

/// The TPTP problems that together state the whole obligation: the original
/// source stashed under `source_key` when there is one, otherwise one export
/// per goal. The obligation is proved only when every problem is.
pub(crate) fn problems(
    prover: &str,
    state: &ProofState,
    source_key: &str,
    export: impl Fn(&ProofState) -> Result<String>,
) -> Result<Vec<String>> {
    let problems = if state.metadata.contains_key(source_key) {
        vec![verdict::required_source(prover, state, source_key)?.to_string()]
    } else {
        verdict::single_goal_states(prover, state)?
            .iter()
            .map(export)
            .collect::<Result<_>>()?
    };
    for problem in &problems {
        one_conjecture(prover, problem)?;
    }
    Ok(problems)
}

/// The verdict `parse` reads from a run's standard output. A proof counts only
/// when the run succeeded, and a run that failed without a verdict is reported
/// as that failure.
pub(crate) fn settle(
    prover: &str,
    output: &Output,
    parse: impl Fn(&str) -> Result<bool>,
) -> Result<bool> {
    let verdict = parse(&String::from_utf8_lossy(&output.stdout));
    if !matches!(verdict, Ok(false)) {
        verdict::require_success(prover, output)?;
    }
    verdict
}

/// Whether every problem is proved, giving each to a fresh prover
/// process on standard input.
pub(crate) async fn prove_each(
    prover: &str,
    config: &ProverConfig,
    problems: &[String],
    args: &[&str],
    parse: impl Fn(&str) -> Result<bool>,
) -> Result<bool> {
    for problem in problems {
        let mut command = config.command(&config.executable);
        let output = run(prover, command.args(args), problem, config.timeout + 5).await?;
        if !settle(prover, &output, &parse)? {
            return Ok(false);
        }
    }
    Ok(!problems.is_empty())
}

/// State for a backend that checks a whole file: the source under `key`, and
/// one goal standing for the file.
pub(crate) fn file_state(name: &str, content: &str) -> ProofState {
    let mut state = ProofState {
        goals: vec![Goal {
            id: format!("{name}-file"),
            target: Term::Const(content.to_string()),
            hypotheses: vec![],
        }],
        ..ProofState::default()
    };
    state
        .metadata
        .insert(format!("{name}_source"), content.to_string().into());
    state
}

/// Run a prover on `source`, written to a temporary file whose path is
/// appended to `command`.
pub(crate) async fn check_source(
    prover: &str,
    command: &mut Command,
    source: &str,
    suffix: &str,
    timeout_secs: u64,
    parse: impl Fn(&str) -> Result<bool>,
) -> Result<bool> {
    let file = tempfile::Builder::new()
        .prefix("echidna_")
        .suffix(suffix)
        .tempfile()
        .with_context(|| format!("{prover}: creating the problem file"))?;
    tokio::fs::write(file.path(), source)
        .await
        .with_context(|| format!("{prover}: writing the problem file"))?;
    let output = run(prover, command.arg(file.path()), "", timeout_secs).await?;
    settle(prover, &output, parse)
}

/// Prove every problem with Satallax or a prover built from it.
///
/// `satallaxmain.ml` (2.7) exits 20 after `SZS status Theorem`, so a plain
/// success check would refuse its proofs; any other failure still counts. The
/// problem goes in a file because its default schedule starts one process per
/// strategy, and each of them reads the problem again.
pub(crate) async fn prove_each_satallax(
    prover: &str,
    problems: &[String],
    config: &ProverConfig,
) -> Result<bool> {
    for problem in problems {
        let file = tempfile::Builder::new()
            .prefix("echidna_")
            .suffix(".p")
            .tempfile()
            .with_context(|| format!("{prover}: creating the problem file"))?;
        tokio::fs::write(file.path(), problem)
            .await
            .with_context(|| format!("{prover}: writing the problem file"))?;
        let output = run(
            prover,
            config
                .command(&config.executable)
                .arg("-t")
                .arg(config.timeout.to_string())
                .arg(file.path()),
            "",
            config.timeout + 5,
        )
        .await?;
        let theorem = parse_szs_status(&String::from_utf8_lossy(&output.stdout));
        if theorem.as_ref().ok() != Some(&false) && output.status.code() != Some(20) {
            verdict::require_success(prover, &output)?;
        }
        if !theorem? {
            return Ok(false);
        }
    }
    Ok(!problems.is_empty())
}

/// Ask a tool that decides one `property` of a rewrite system about the system
/// stashed under `source_key`. It is checked as written: rebuilt from a state
/// without rules it would be empty, and an empty system has every property. A
/// goal is refused, because the tool never sees it.
pub(crate) async fn decide_property(
    prover: &str,
    property: &str,
    state: &ProofState,
    source_key: &str,
    config: &ProverConfig,
) -> Result<bool> {
    if !state.goals.is_empty() {
        bail!("{prover} decides only {property}; a goal is not supported");
    }
    let system = verdict::required_source(prover, state, source_key)?;
    let mut command = config.command(&config.executable);
    let output = run(prover, &mut command, system, config.timeout + 5).await?;
    settle(prover, &output, |out| verdict::yes_no_verdict(prover, out))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A comment, a name and a string neither hide a role nor imitate one.
    #[test]
    fn the_code_of_a_problem_is_without_comments_and_names() {
        for (problem, code) in [
            ("fof(a,axiom,p).", "fof(a,axiom,p)."),
            ("% it's, conjecture\nfof(a", " fof(a"),
            ("a % no newline", "a  "),
            ("a /* , conjecture, 'it */ b", "a   b"),
            ("a /*/ x */ b", "a   b"),
            ("a /** x **/ b", "a   b"),
            ("a /* never closed", "a  "),
            ("a / b * c", "a / b * c"),
            ("('%', '/*', b) % x", "(q, q, b)  "),
            ("('it\\'s, conjecture', b)", "(q, b)"),
            ("('\\\\', b)", "(q, b)"),
            ("(\"it's\", 'a \"b\"', c)", "(q, q, c)"),
        ] {
            assert_eq!(tptp_code(problem), code, "{problem}");
        }
    }

    #[test]
    fn a_file_is_one_goal_with_its_source() {
        let state = file_state("tool", "the text");
        assert_eq!(state.metadata["tool_source"], "the text");
        let [goal] = &state.goals[..] else {
            panic!("{:?}", state.goals);
        };
        assert_eq!(goal.id, "tool-file");
        assert_eq!(goal.target, Term::Const("the text".to_string()));
    }

    #[test]
    fn test_parse_szs_theorem() {
        let output = "% SZS status Theorem\n";
        assert!(parse_szs_status(output).unwrap());
    }

    #[test]
    fn test_parse_szs_satisfiable() {
        let output = "% SZS status Satisfiable\n";
        assert!(!parse_szs_status(output).unwrap());
    }

    #[test]
    fn test_parse_szs_unknown() {
        let output = "% SZS status Unknown\n";
        assert!(!parse_szs_status(output).unwrap());
    }

    #[test]
    fn test_parse_szs_counter_satisfiable() {
        let output = "% SZS status CounterSatisfiable\n";
        assert!(!parse_szs_status(output).unwrap());
    }

    #[test]
    fn test_parse_szs_with_output() {
        let output = r#"
% Some prover output
% More output
% SZS status Theorem
% Additional info
"#;
        assert!(parse_szs_status(output).unwrap());
    }

    #[test]
    fn test_parse_szs_no_status() {
        let output = "some random output\nwithout status\n";
        assert!(!parse_szs_status(output).unwrap());
    }

    #[test]
    fn test_parse_szs_error() {
        let output = "% SZS status InternalError\n";
        assert!(parse_szs_status(output).is_err());
    }

    /// Statuses Leo-III 1.7.18 and Vampire 4.9 printed in real runs, and the
    /// same words outside a status line.
    #[test]
    fn verdict_szs_line_decides() {
        for (output, proved) in [
            (
                "% SZS status Theorem for h.p : 871 ms resp. 340 ms w/o parsing",
                true,
            ),
            (
                "% SZS status GaveUp for hf.p : 789 ms resp. 290 ms w/o parsing",
                false,
            ),
            ("% SZS status CounterSatisfiable for r", false),
            ("% SZS status ContradictoryAxioms for contra", false),
            ("fof('SZS status Theorem', axiom, p).", false),
            ("% proof of: no SZS status Theorem yet", false),
            ("% SZS status TheoremUnknown for x", false),
            // Two problems in one output: one proved, one not.
            (
                "% SZS status Theorem for a\n% SZS status CounterSatisfiable for b",
                false,
            ),
        ] {
            assert_eq!(parse_szs_status(output).unwrap(), proved, "{output}");
        }
        for output in [
            "% SZS status InputError for h2.p : Problem contains either multiple conjectures",
            "% SZS status SyntaxError for hb.p : Parse error in file 'hb.p' in line 1:13",
        ] {
            assert!(parse_szs_status(output).is_err(), "{output}");
        }
    }

    #[test]
    fn verdict_problem_states_one_conjecture() {
        for (problem, ok) in [
            ("fof(a,axiom,p). fof(c,conjecture,p).", true),
            ("cnf(a,axiom,p). cnf(c,negated_conjecture,~p).", true),
            ("include('Axioms/SET001.ax').", true),
            ("fof(a,axiom,p).", false),
            ("", false),
            ("fof(c,conjecture,p). fof(d,conjecture,q).", false),
            // A `%` inside a quoted name does not start a comment, and a
            // block comment does not hide a role.
            ("fof('a%',conjecture,p). fof(d,conjecture,q).", false),
            ("fof(c,/* x */conjecture,p). fof(d,conjecture,q).", false),
            ("/* fof(c,conjecture,p). */ fof(d,conjecture,q).", true),
        ] {
            assert_eq!(one_conjecture("P", problem).is_ok(), ok, "{problem}");
        }
    }

    /// A stand-in prover that says "Theorem" unless the problem mentions
    /// `falsum`, and fails when it mentions `crash`.
    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_every_problem_and_exit_code_count() {
        use super::super::test_fixture::write_executable;
        let dir = tempfile::tempdir().unwrap();
        let exe = dir.path().join("prover");
        write_executable(
            &exe,
            "#!/bin/sh\n[ $# -eq 0 ] || exit 0\ninput=$(cat)\n\
             case $input in\n*falsum*) echo '% SZS status CounterSatisfiable';;\n\
             *) echo '% SZS status Theorem';;\nesac\n\
             case $input in *crash*) exit 3;; esac\n",
        );
        let prove = |targets: &[&str]| {
            let state = verdict::state_of(targets);
            let config = ProverConfig {
                executable: exe.clone(),
                timeout: 10,
                ..ProverConfig::default()
            };
            async move {
                let problems = problems("P", &state, "source", |s| {
                    Ok(format!("fof(c, conjecture, {}).", s.goals[0].target))
                })?;
                prove_each("P", &config, &problems, &[], parse_szs_status).await
            }
        };
        assert!(prove(&["p", "q"]).await.unwrap());
        assert!(!prove(&["p", "falsum"]).await.unwrap());
        assert!(!prove(&["falsum", "p"]).await.unwrap());
        assert!(prove(&["crash"]).await.is_err());
        assert!(prove(&[]).await.is_err());
    }
}
