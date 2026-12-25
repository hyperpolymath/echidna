// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! DIMACS CNF handling shared by the SAT solver backends.
//!
//! The claim these backends check is "the clauses are satisfiable together":
//! `SATISFIABLE` is `true`, `UNSATISFIABLE` is `false`. A claim that cannot be
//! put to the solver whole (a term that is not a clause set, a premise the
//! encoding would drop, no clause at all) is an error, never `true`.

use crate::core::{ProofState, Term};
use anyhow::{anyhow, bail, Result};
use std::process::Output;

/// Parse DIMACS CNF into (variables, clause count in the header, clauses).
/// An empty clause (a bare `0`) is kept: it makes the problem unsatisfiable.
pub(super) fn parse(content: &str) -> Result<(usize, usize, Vec<Vec<i64>>)> {
    let mut num_vars: usize = 0;
    let mut num_clauses: usize = 0;
    let mut clauses: Vec<Vec<i64>> = Vec::new();
    let mut current: Vec<i64> = Vec::new();
    let mut header_found = false;

    for line in content.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        if line.starts_with('p') {
            let parts: Vec<&str> = line.split_whitespace().collect();
            let ["p", "cnf", vars, count] = parts[..] else {
                bail!("Invalid DIMACS header: {line}");
            };
            num_vars = vars
                .parse()
                .map_err(|_| anyhow!("Invalid variable count in DIMACS header"))?;
            num_clauses = count
                .parse()
                .map_err(|_| anyhow!("Invalid clause count in DIMACS header"))?;
            header_found = true;
            continue;
        }
        if !header_found {
            bail!("DIMACS clause before the `p cnf` header: {line}");
        }
        for token in line.split_whitespace() {
            let lit: i64 = token
                .parse()
                .map_err(|_| anyhow!("Invalid literal in DIMACS: {}", token))?;
            if lit == 0 {
                clauses.push(std::mem::take(&mut current));
            } else {
                current.push(lit);
            }
        }
    }
    if !current.is_empty() {
        clauses.push(current);
    }
    if clauses.len() != num_clauses {
        bail!(
            "DIMACS header declares {num_clauses} clauses but the file has {}",
            clauses.len()
        );
    }
    Ok((num_vars, num_clauses, clauses))
}

/// The clause set a term stands for: integer literals, `or`/`clause`,
/// `and` and `not`/`neg`. Any other term is an error.
pub(super) fn term_clauses(term: &Term) -> Result<Vec<Vec<i64>>> {
    match term {
        Term::Const(s) | Term::Var(s) => match s.trim().parse::<i32>() {
            Ok(lit) if lit != 0 && lit != i32::MIN => Ok(vec![vec![i64::from(lit)]]),
            _ => bail!("`{s}` is not a DIMACS literal"),
        },
        Term::App { func, args } => match func.as_ref() {
            Term::Const(f) if f == "and" => {
                let mut clauses = Vec::new();
                for arg in args {
                    clauses.extend(term_clauses(arg)?);
                }
                Ok(clauses)
            },
            Term::Const(f) if f == "or" || f == "clause" => {
                let mut clause = Vec::new();
                for arg in args {
                    match &term_clauses(arg)?[..] {
                        [part] => clause.extend(part),
                        _ => bail!("`{term}` is not in conjunctive normal form"),
                    }
                }
                Ok(vec![clause])
            },
            Term::Const(f) if f == "not" || f == "neg" => match &args[..] {
                // The negation of a clause is a conjunction of unit clauses.
                [inner] => match &term_clauses(inner)?[..] {
                    [clause] if !clause.is_empty() => {
                        Ok(clause.iter().map(|lit| vec![-lit]).collect())
                    },
                    _ => bail!("`{term}` is not in conjunctive normal form"),
                },
                _ => bail!("`{f}` takes one argument"),
            },
            _ => bail!("`{term}` is not a clause set"),
        },
        _ => bail!("`{term}` is not a clause set"),
    }
}

/// Every goal of `state` as one clause set, with its highest variable.
pub(super) fn state_clauses(prover: &str, state: &ProofState) -> Result<(usize, Vec<Vec<i64>>)> {
    if !state.context.axioms.is_empty() || state.goals.iter().any(|g| !g.hypotheses.is_empty()) {
        bail!("{prover}: axioms and hypotheses are not supported; state them as clauses");
    }
    let mut clauses = Vec::new();
    for goal in &state.goals {
        clauses.extend(term_clauses(&goal.target)?);
    }
    if clauses.is_empty() {
        bail!("{prover}: the proof state has no clause, so there is nothing to solve");
    }
    let max_var = clauses.iter().flatten().map(|lit| lit.unsigned_abs());
    Ok((max_var.max().unwrap_or(0) as usize, clauses))
}

/// The answer in `text`, accepted only when the solver's exit status agrees:
/// 10 for satisfiable, 20 for unsatisfiable (the SAT competition convention,
/// which MiniSat, Kissat and CaDiCaL follow).
pub(super) fn verdict(
    prover: &str,
    text: &str,
    output: &Output,
    parse_answer: fn(&str) -> Result<bool>,
) -> Result<bool> {
    let satisfiable = parse_answer(text)?;
    let expected = if satisfiable { 10 } else { 20 };
    if output.status.code() != Some(expected) {
        bail!(
            "{prover}: the answer does not match the exit status ({})",
            output.status
        );
    }
    Ok(satisfiable)
}

/// Give the clauses to a SAT solver on standard input and read its verdict.
pub(super) async fn solve(
    prover: &str,
    config: &super::ProverConfig,
    dimacs: &str,
    parse_answer: fn(&str) -> Result<bool>,
) -> Result<bool> {
    let mut command = tokio::process::Command::new(&config.executable);
    let output = super::process::run(prover, &mut command, dimacs, config.timeout).await?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    verdict(prover, &stdout, &output, parse_answer)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::Goal;

    fn app(f: &str, args: Vec<Term>) -> Term {
        Term::App {
            func: Box::new(Term::Const(f.to_string())),
            args,
        }
    }

    fn lit(n: i64) -> Term {
        Term::Const(n.to_string())
    }

    #[test]
    fn verdict_dimacs_keeps_the_empty_clause() {
        assert_eq!(parse("p cnf 1 1\n0\n").unwrap().2, vec![Vec::<i64>::new()]);
    }

    #[test]
    fn verdict_dimacs_refuses_a_file_it_did_not_read_whole() {
        for bad in [
            "1 0\n",
            "p cnf 1 2\n1 0\n",
            "p cnf 1\n1 0\n",
            "p dnf 1 1\n1 0\n",
        ] {
            assert!(parse(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn verdict_terms_become_every_clause_or_an_error() {
        let both = app("and", vec![lit(1), app("or", vec![lit(-1), lit(2)])]);
        assert_eq!(term_clauses(&both).unwrap(), [vec![1], vec![-1, 2]]);
        let nor = app("not", vec![app("or", vec![lit(1), lit(2)])]);
        assert_eq!(term_clauses(&nor).unwrap(), [vec![-1], vec![-2]]);
        assert_eq!(
            term_clauses(&app("or", vec![])).unwrap(),
            [Vec::<i64>::new()]
        );
        for bad in [
            Term::Const("p".into()),
            lit(0),
            app("xor", vec![lit(1), lit(2)]),
            app("not", vec![both.clone()]),
            app("or", vec![both.clone()]),
        ] {
            assert!(term_clauses(&bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn verdict_nothing_to_solve_is_an_error() {
        let mut state = ProofState::default();
        assert!(state_clauses("P", &state).is_err());
        state.goals.push(Goal {
            id: "g".into(),
            target: app("and", vec![]),
            hypotheses: vec![],
        });
        assert!(state_clauses("P", &state).is_err());
        state.goals[0].target = lit(1);
        assert_eq!(state_clauses("P", &state).unwrap(), (1, vec![vec![1]]));
        state.context.axioms.push("-1".into());
        assert!(state_clauses("P", &state).is_err());
    }
}
