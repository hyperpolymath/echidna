// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! The one place that turns an SMT solver's output into a verdict.
//!
//! A submitted SMT-LIB script is read as a refutation: it asserts the
//! negation of what is claimed, and `unsat` means the claim holds. That is
//! the reading every SMT backend, the dispatcher and the server share (owner
//! ruling 2026-12-29).
//!
//! The script is untrusted and most solvers print some of its text back
//! (`echo`, model values, symbol names), so searching the output for the
//! word `unsat` lets a script write its own verdict. [`script_verdict`]
//! instead counts the queries in the script and requires exactly that many
//! answers, all of them `unsat`, from a script made only of commands that
//! cannot hide or imitate an answer.

use super::outcome::ProverOutcome;

/// What a solver run says about a script.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScriptVerdict {
    /// Every query was answered `unsat`.
    Discharged,
    /// At least one query was answered `sat` or `unknown`.
    Open(&'static str),
    /// The solver reported an error.
    SolverError(String),
    /// The script asks nothing, or its output could not be attributed to its
    /// queries. Never a proof.
    Unreadable(String),
}

impl ScriptVerdict {
    /// The outcome a backend reports for this verdict.
    pub fn into_outcome(self, solver: &str, elapsed_ms: u64) -> ProverOutcome {
        match self {
            ScriptVerdict::Discharged => ProverOutcome::Proved { elapsed_ms },
            ScriptVerdict::Open(answer) => ProverOutcome::NoProofFound {
                elapsed_ms,
                reason: Some(format!("{solver} answered {answer}")),
            },
            ScriptVerdict::SolverError(e) => solver_error(e),
            ScriptVerdict::Unreadable(reason) => ProverOutcome::InvalidInput {
                reason,
                location: None,
            },
        }
    }

    /// The verdict as the yes, no or error that `verify_proof` answers with.
    pub fn into_result(self, solver: &str) -> anyhow::Result<bool> {
        match self {
            ScriptVerdict::Discharged => Ok(true),
            ScriptVerdict::Open(_) => Ok(false),
            ScriptVerdict::SolverError(e) => {
                Err(anyhow::anyhow!("{solver} reported an error: {e}"))
            },
            ScriptVerdict::Unreadable(reason) => Err(anyhow::anyhow!("{solver}: {reason}")),
        }
    }
}

/// Classify an SMT solver's `(error ...)` text.
pub fn solver_error(e: String) -> ProverOutcome {
    let lower = e.to_lowercase();
    if lower.contains("unsupported") || lower.contains("not supported") {
        ProverOutcome::UnsupportedFeature { feature: e }
    } else if lower.contains("parse") || lower.contains("not declared") {
        ProverOutcome::InvalidInput {
            reason: e,
            location: None,
        }
    } else {
        ProverOutcome::ProverError {
            detail: e,
            exit_code: None,
        }
    }
}

/// Commands whose output cannot be mistaken for an answer to a query.
/// Anything else (`echo`, Z3's `simplify`, `eval`, `include`, ...) makes the
/// script unreadable rather than proved. `define-*` and `declare-*` are
/// accepted by prefix.
const PLAIN_COMMANDS: &[&str] = &[
    "assert",
    "assert-soft",
    "check-sat",
    "check-sat-assuming",
    "get-assertions",
    "get-assignment",
    "get-info",
    "get-model",
    "get-objectives",
    "get-option",
    "get-proof",
    "get-unsat-assumptions",
    "get-unsat-core",
    "get-value",
    "maximize",
    "minimize",
    "pop",
    "push",
    "reset",
    "reset-assertions",
    "set-info",
    "set-logic",
    "set-option",
];

/// The verdict of `stdout`, printed by a solver that was given `source`.
///
/// Every query prints one answer, so with as many answers as queries and all
/// of them `unsat`, no real answer was anything else, whatever text the
/// script made the solver print.
pub fn script_verdict(source: &str, stdout: &str) -> ScriptVerdict {
    let queries = match count_queries(source) {
        Ok(0) => {
            return ScriptVerdict::Unreadable("the script has no (check-sat) query".to_string())
        },
        Ok(n) => n,
        Err(reason) => return ScriptVerdict::Unreadable(reason),
    };
    let lines = || stdout.lines().map(str::trim);
    if let Some(error) = lines().find(|l| l.starts_with("(error")) {
        return ScriptVerdict::SolverError(
            error
                .trim_start_matches("(error")
                .trim_end_matches(')')
                .trim()
                .trim_matches('"')
                .to_string(),
        );
    }
    let answers: Vec<&str> = lines()
        .filter(|l| matches!(*l, "sat" | "unsat" | "unknown"))
        .collect();
    if answers.contains(&"sat") {
        return ScriptVerdict::Open("sat");
    }
    if answers.contains(&"unknown") {
        return ScriptVerdict::Open("unknown");
    }
    if answers.len() != queries {
        return ScriptVerdict::Unreadable(format!(
            "{queries} queries but {} answers",
            answers.len()
        ));
    }
    ScriptVerdict::Discharged
}

/// Queries the solver reaches in `source`: those before the first `(exit)`.
fn count_queries(source: &str) -> Result<usize, String> {
    // Z3 reads `#| ... |#` as a comment and other solvers do not, so the two
    // would disagree on which commands the script contains.
    if source.contains("#|") {
        return Err("the script uses a #| ... |# block comment".to_string());
    }
    // These send answers somewhere other than the output read here.
    if source.contains("output-channel") {
        return Err("the script redirects the solver's output".to_string());
    }
    let commands =
        smt_commands(source).ok_or_else(|| "the script is not well-formed SMT-LIB".to_string())?;
    let mut queries = 0;
    for command in commands {
        match command {
            "exit" => break,
            "check-sat" | "check-sat-assuming" => queries += 1,
            c if PLAIN_COMMANDS.contains(&c)
                || c.starts_with("declare-")
                || c.starts_with("define-") => {},
            c => {
                return Err(format!(
                    "the script uses ({c} ...), whose output could pass for an answer"
                ))
            },
        }
    }
    Ok(queries)
}

/// The conjunction of `goals`, or `None` when there are none. Proving a state
/// means proving all its goals: asserting each negation on its own proves
/// only that one of them holds.
pub fn conjoin(goals: &[String]) -> Option<String> {
    match goals {
        [] => None,
        [one] => Some(one.clone()),
        many => Some(format!("(and {})", many.join(" "))),
    }
}

/// Read command names only; the real solver still validates SMT-LIB terms.
/// Strings, quoted symbols and line comments cannot introduce commands.
fn smt_commands(source: &str) -> Option<Vec<&str>> {
    let bytes = source.as_bytes();
    let mut commands = Vec::new();
    let (mut index, mut depth) = (0, 0usize);
    while index < bytes.len() {
        match bytes[index] {
            b';' => {
                while index < bytes.len() && bytes[index] != b'\n' {
                    index += 1;
                }
            },
            b'"' | b'|' => {
                if depth == 0 {
                    return None;
                }
                let delimiter = bytes[index];
                index += 1;
                loop {
                    if index == bytes.len() {
                        return None;
                    }
                    if bytes[index] == delimiter {
                        index += 1;
                        if delimiter == b'"' && bytes.get(index) == Some(&b'"') {
                            index += 1;
                        } else {
                            break;
                        }
                    } else {
                        index += 1;
                    }
                }
            },
            b'(' => {
                if depth == 0 {
                    index += 1;
                    // Whitespace and comments are legal before the command.
                    loop {
                        while bytes.get(index).is_some_and(u8::is_ascii_whitespace) {
                            index += 1;
                        }
                        if bytes.get(index) != Some(&b';') {
                            break;
                        }
                        while index < bytes.len() && bytes[index] != b'\n' {
                            index += 1;
                        }
                    }
                    let start = index;
                    while bytes
                        .get(index)
                        .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'-')
                    {
                        index += 1;
                    }
                    if index == start
                        || !bytes
                            .get(index)
                            .is_some_and(|b| b.is_ascii_whitespace() || matches!(b, b')' | b';'))
                    {
                        return None;
                    }
                    commands.push(&source[start..index]);
                } else {
                    index += 1;
                }
                depth += 1;
            },
            b')' => {
                depth = depth.checked_sub(1)?;
                index += 1;
            },
            byte if byte.is_ascii_whitespace() => {
                index += 1;
            },
            _ => {
                if depth == 0 {
                    return None;
                }
                index += 1;
            },
        }
    }
    (depth == 0).then_some(commands)
}

/// Answers to one query that every backend reading them alone must read the
/// same way. The error line is from a real OpenSMT 2.7.0 run.
#[cfg(test)]
pub(crate) const SMTLIB_CASES: &[(&str, Option<bool>)] = &[
    ("unsat", Some(true)),
    ("unsat\nsat", Some(false)),
    ("unknown", Some(false)),
    ("(error \"Unknown symbol `zz '\")\n\nunsat", None),
    ("", None),
];

#[cfg(test)]
mod tests {
    use super::*;

    const REFUTED: &str = "(assert false)\n(check-sat)\n";

    fn unreadable(source: &str, stdout: &str) -> bool {
        matches!(script_verdict(source, stdout), ScriptVerdict::Unreadable(_))
    }

    /// Which commands a script has decides what its answers mean, so a comment, a
    /// string or a quoted symbol must neither hide a command nor make one up.
    #[test]
    fn the_commands_of_a_script_are_read_as_a_solver_reads_them() {
        for (source, commands) in [
            ("(a)(b)", &["a", "b"][..]),
            ("(a (b) (c (d)))\n\t(e)", &["a", "e"]),
            ("", &[]),
            ("; (a)", &[]),
            ("(a) ; (b)", &["a"]),
            ("; one \" quote\n(a)\n; one | bar\n(b)", &["a", "b"]),
            ("(a ; ) (z)\n b)(c)", &["a", "c"]),
            ("( ; first\n ; second\n a)(b)", &["a", "b"]),
            ("(a;x\n)(b)", &["a", "b"]),
            ("(a \"; ) (z)\")(b)", &["a", "b"]),
            ("(a |; ) (z)|)(b)", &["a", "b"]),
            ("(a \"one \"\" ) (z) \"\" two\")(b)", &["a", "b"]),
            ("(a \"\")(b)", &["a", "b"]),
            ("(a |\"| b)(c)", &["a", "c"]),
            ("(a \"|\" b)(c)", &["a", "c"]),
            ("(a || b)(c)", &["a", "c"]),
            ("(check-sat)", &["check-sat"]),
        ] {
            assert_eq!(smt_commands(source).as_deref(), Some(commands), "{source}");
        }
        for source in [
            "(a",
            "(a))",
            ")(",
            "()",
            "( )",
            "((a))",
            "(a!)",
            "(a\"x\")",
            "(|a|)",
            "a",
            "(a) b",
            "(a) \"x\"",
            "(a) |x|",
            "(a \"x)",
            "(a |x)",
            "(a \"x\"\")",
            "( ; a)",
            "(a ; )",
            "(a",
        ] {
            assert_eq!(smt_commands(source), None, "{source}");
        }
    }

    /// Each phrase decides by itself what kind of error it is.
    #[test]
    fn the_error_of_a_solver_is_told_by_its_words() {
        for (words, status) in [
            ("unsupported logic", "UNSUPPORTED_FEATURE"),
            ("Logic Not Supported", "UNSUPPORTED_FEATURE"),
            ("Parse error", "INVALID_INPUT"),
            ("x is not declared", "INVALID_INPUT"),
            ("out of memory", "PROVER_ERROR"),
        ] {
            assert_eq!(solver_error(words.into()).status_str(), status, "{words}");
        }
    }

    #[test]
    fn only_unsat_to_every_query_is_a_proof() {
        use ScriptVerdict::*;
        let two = "(push 1)\n(assert false)\n(check-sat)\n(pop 1)\n(check-sat)\n";
        for (source, stdout, expected) in [
            (REFUTED, "unsat\n", Discharged),
            (REFUTED, "sat\n", Open("sat")),
            (REFUTED, "unknown\n", Open("unknown")),
            (REFUTED, "success\nunsat\n(\n)\n", Discharged),
            (two, "unsat\nunsat\n", Discharged),
            (two, "unsat\nsat\n", Open("sat")),
            (two, "sat\nunsat\n", Open("sat")),
            ("(check-sat-assuming (p))", "unsat\n", Discharged),
            (
                REFUTED,
                "(error \"line 1: unknown constant p\")\nunsat\n",
                SolverError("line 1: unknown constant p".to_string()),
            ),
        ] {
            assert_eq!(script_verdict(source, stdout), expected, "{source}{stdout}");
        }
    }

    #[test]
    fn a_script_that_asks_nothing_proves_nothing() {
        for source in [
            "",
            "  \n",
            "; (check-sat)\n",
            "(assert false)",
            "(set-info :x \"(check-sat)\")",
            "(set-info :x |(check-sat)|)",
            "(exit)\n(check-sat)",
        ] {
            assert!(unreadable(source, "unsat\n"), "{source}");
        }
    }

    #[test]
    fn a_missing_or_extra_answer_is_not_a_proof() {
        assert!(unreadable(REFUTED, ""));
        assert!(unreadable(REFUTED, "unsat\nunsat\n"));
        // The word inside other output is not an answer.
        assert!(unreadable(REFUTED, "((unsat_x 1))\n"));
        assert!(unreadable(REFUTED, "delta-sat with delta = 0.001\n"));
    }

    #[test]
    fn a_script_that_could_write_its_own_answer_is_unreadable() {
        for extra in [
            "(echo \"unsat\")",
            "(; comment\n echo \"unsat\")",
            "(simplify unsat)",
            "(eval unsat)",
            "(include \"other.smt2\")",
            "(set-option :regular-output-channel \"/dev/null\")",
            "#| (check-sat) |#",
        ] {
            let source = format!("{extra}\n(assert true)\n(check-sat)\n");
            assert!(unreadable(&source, "unsat\n"), "{source}");
        }
    }

    #[test]
    fn commands_after_exit_are_not_reached() {
        assert_eq!(
            script_verdict("(assert false)(check-sat)(exit)", "unsat\n"),
            ScriptVerdict::Discharged
        );
    }

    #[test]
    fn unbalanced_scripts_are_unreadable() {
        for source in ["(check-sat", "(check-sat))", "(check-sat) \"", "check-sat"] {
            assert!(unreadable(source, "unsat\n"), "{source}");
        }
    }

    #[test]
    fn goals_are_proved_together() {
        let goals = |g: &[&str]| conjoin(&g.iter().map(|s| s.to_string()).collect::<Vec<_>>());
        assert_eq!(goals(&[]), None);
        assert_eq!(goals(&["p"]), Some("p".to_string()));
        assert_eq!(goals(&["p", "q"]), Some("(and p q)".to_string()));
    }
}
