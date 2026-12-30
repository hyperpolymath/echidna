// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! DIMACS CNF handling shared by the SAT solver backends.
//!
//! A clause set is read as a refutation, as an SMT-LIB script is
//! (`smt_verdict`): it states the negation of the claim, and `UNSATISFIABLE`
//! means the claim holds. So a file becomes one goal, the empty clause, with the
//! clauses of the file as its hypotheses. A goal that was made otherwise is the
//! claim itself; [`negated_claim`] gives the solver its negation. A claim that
//! cannot be put to the solver whole (a term that is not a clause set, a premise
//! the encoding would drop, no clause at all) is an error, never `true`.

use crate::core::{Goal, Hypothesis, ProofState, Tactic, TacticResult, Term};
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

/// A clause as a term: a literal, or `or` of any other number of them.
pub(super) fn clause_term(clause: &[i64]) -> Term {
    match clause {
        [literal] => Term::Const(literal.to_string()),
        _ => Term::App {
            func: Box::new(Term::Const("or".to_string())),
            args: clause.iter().map(|l| Term::Const(l.to_string())).collect(),
        },
    }
}

fn hypothesis(name: String, clause: &[i64]) -> Hypothesis {
    Hypothesis {
        name,
        ty: clause_term(clause),
        body: None,
        type_info: None,
    }
}

/// The proof state of a DIMACS file: from its clauses, the empty clause.
pub(super) fn refutation(content: &str) -> Result<ProofState> {
    let (num_vars, _, clauses) = parse(content)?;
    let mut state = ProofState::default();
    state
        .metadata
        .insert("num_vars".to_string(), num_vars.into());
    state.goals.push(Goal {
        id: "sat_problem".to_string(),
        target: clause_term(&[]),
        hypotheses: clauses
            .iter()
            .enumerate()
            .map(|(i, clause)| hypothesis(format!("clause_{}", i + 1), clause))
            .collect(),
    });
    Ok(state)
}

/// Use a clause as a lemma: every goal may assume it, and it is to be proved
/// from what that goal assumed before.
pub(super) fn add_clause(state: &ProofState, clause: &[i64], tactic: &Tactic) -> ProofState {
    let mut state = state.clone();
    let lemmas: Vec<Goal> = state
        .goals
        .iter()
        .map(|goal| Goal {
            id: format!("{}_lemma_{}", goal.id, state.proof_script.len() + 1),
            target: clause_term(clause),
            hypotheses: goal.hypotheses.clone(),
        })
        .collect();
    for goal in &mut state.goals {
        let name = format!("lemma_{}", state.proof_script.len() + 1);
        goal.hypotheses.push(hypothesis(name, clause));
    }
    state.goals.extend(lemmas);
    state.proof_script.push(tactic.clone());
    state
}

/// The tactics that the backend of `prover` knows. All but `add-clause` are only
/// written down in the proof script; the solver does that work itself.
pub(super) fn apply_tactic(prover: &str, state: &ProofState, tactic: &Tactic) -> TacticResult {
    let noted = || {
        let mut state = state.clone();
        state.proof_script.push(tactic.clone());
        TacticResult::Success(state)
    };
    match tactic {
        Tactic::Custom {
            prover: named,
            command,
            args,
        } if *named == prover.to_lowercase() => match command.as_str() {
            "add-clause" => {
                let clause: std::result::Result<Vec<i64>, _> =
                    args.iter().map(|literal| literal.parse()).collect();
                match clause {
                    Ok(clause) => TacticResult::Success(add_clause(state, &clause, tactic)),
                    Err(_) => TacticResult::Error(
                        "add-clause requires integer literal arguments".to_string(),
                    ),
                }
            },
            "unit-propagate" | "resolution" => noted(),
            _ => TacticResult::Error(format!("Unknown {prover} tactic: {command}")),
        },
        Tactic::Simplify => noted(),
        _ => TacticResult::Error(format!("Tactic {tactic:?} not supported for {prover}")),
    }
}

/// The tactics to suggest for the backend named `prover`.
pub(super) fn tactics(prover: &str) -> Vec<Tactic> {
    let custom = |command: &str, args: &[&str]| Tactic::Custom {
        prover: prover.to_string(),
        command: command.to_string(),
        args: args.iter().map(|arg| (*arg).to_string()).collect(),
    };
    vec![
        custom("add-clause", &["1", "2"]),
        custom("unit-propagate", &[]),
        custom("resolution", &[]),
        Tactic::Simplify,
    ]
}

/// A clause set as a DIMACS file.
pub(super) fn write(prover: &str, num_vars: usize, clauses: &[Vec<i64>]) -> String {
    let mut text = format!(
        "c ECHIDNA {prover} Export\nc Generated DIMACS CNF file\np cnf {num_vars} {}\n",
        clauses.len()
    );
    for clause in clauses {
        for literal in clause {
            text.push_str(&format!("{literal} "));
        }
        text.push_str("0\n");
    }
    text
}

/// A clause set that no assignment satisfies exactly if every goal of `state`
/// holds, with its highest variable.
///
/// A goal is false if its hypotheses hold and one clause of its target does
/// not. With one such case these are the clauses. With more, each gets a new
/// variable that implies it, and one of these variables has to be true.
pub(super) fn negated_claim(prover: &str, state: &ProofState) -> Result<(usize, Vec<Vec<i64>>)> {
    if !state.context.axioms.is_empty() {
        bail!("{prover}: axioms are not supported; state them as hypotheses");
    }
    let mut goals = Vec::new();
    for goal in &state.goals {
        let mut given = Vec::new();
        for hypothesis in &goal.hypotheses {
            if hypothesis.body.is_some() {
                bail!(
                    "{prover}: the definition `{}` is not a clause",
                    hypothesis.name
                );
            }
            given.extend(term_clauses(&hypothesis.ty)?);
        }
        goals.push((given, term_clauses(&goal.target)?));
    }
    let highest = |clauses: &[Vec<i64>]| {
        let literals = clauses.iter().flatten();
        literals.map(|lit| lit.abs()).max().unwrap_or(0)
    };
    let mut clauses = Vec::new();
    if let [(given, target)] = &goals[..] {
        if let [claim] = &target[..] {
            clauses.extend(given.iter().cloned());
            clauses.extend(claim.iter().map(|lit| vec![-lit]));
            if clauses.is_empty() {
                bail!("{prover}: the proof state has no clause, so there is nothing to solve");
            }
            return Ok((highest(&clauses) as usize, clauses));
        }
    }

    let used = goals
        .iter()
        .map(|(given, target)| highest(given).max(highest(target)))
        .max();
    let mut last = used.unwrap_or(0);
    let mut fresh = || {
        last += 1;
        last
    };
    let mut cases = Vec::new();
    for (given, target) in &goals {
        let assumed = fresh();
        for clause in given {
            clauses.push([&clause[..], &[-assumed]].concat());
        }
        for claim in target {
            let case = fresh();
            clauses.push(vec![-case, assumed]);
            clauses.extend(claim.iter().map(|lit| vec![-case, -lit]));
            cases.push(case);
        }
    }
    if cases.is_empty() {
        bail!("{prover}: the proof state has no clause, so there is nothing to solve");
    }
    clauses.push(cases);
    if last > i64::from(i32::MAX) {
        bail!("{prover}: the variables of the proof state are too high");
    }
    Ok((last as usize, clauses))
}

/// The answer in `text`, accepted only when the solver's exit status agrees:
/// 10 for satisfiable, 20 for unsatisfiable (the SAT competition convention,
/// which MiniSat, Kissat and CaDiCaL follow). Unsatisfiable clauses prove the
/// claim they negate. `parse_answer` says whether they are satisfiable.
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
    Ok(!satisfiable)
}

/// Give the clauses to a SAT solver on standard input and read its verdict.
pub(super) async fn solve(
    prover: &str,
    config: &super::ProverConfig,
    dimacs: &str,
    parse_answer: fn(&str) -> Result<bool>,
) -> Result<bool> {
    let mut command = config.command(&config.executable);
    let output = super::process::run(prover, &mut command, dimacs, config.timeout).await?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    verdict(prover, &stdout, &output, parse_answer)
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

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

    fn goal(hypotheses: &[&[i64]], target: Term) -> Goal {
        Goal {
            id: "g".into(),
            target,
            hypotheses: hypotheses
                .iter()
                .map(|clause| hypothesis("h".into(), clause))
                .collect(),
        }
    }

    fn state(goals: Vec<Goal>) -> ProofState {
        ProofState {
            goals,
            ..ProofState::default()
        }
    }

    #[test]
    fn verdict_nothing_to_solve_is_an_error() {
        assert!(negated_claim("P", &state(vec![])).is_err());
        assert!(negated_claim("P", &state(vec![goal(&[], app("and", vec![]))])).is_err());
        assert!(negated_claim("P", &refutation("p cnf 0 0\n").unwrap()).is_err());
        let mut one = state(vec![goal(&[], lit(1))]);
        assert_eq!(negated_claim("P", &one).unwrap(), (1, vec![vec![-1]]));
        one.context.axioms.push("-1".into());
        assert!(negated_claim("P", &one).is_err());
        let mut defined = state(vec![goal(&[&[1]], lit(1))]);
        defined.goals[0].hypotheses[0].body = Some(lit(2));
        assert!(negated_claim("P", &defined).is_err());
    }

    #[test]
    fn the_suggested_tactics_are_known_to_their_backend_only() {
        let before = refutation("p cnf 1 1\n1 0\n").unwrap();
        for tactic in tactics("cadical") {
            let known = apply_tactic("CaDiCaL", &before, &tactic);
            let TacticResult::Success(after) = known else {
                panic!("{tactic:?}: {known:?}");
            };
            assert_eq!(after.proof_script.len(), 1);
            // A lemma is one more goal, and nothing else is.
            let lemma =
                matches!(&tactic, Tactic::Custom { command, .. } if command == "add-clause");
            assert_eq!(after.goals.len(), 1 + usize::from(lemma));
            let other = apply_tactic("Kissat", &before, &tactic);
            let refused = matches!(other, TacticResult::Error(_));
            assert_eq!(refused, !matches!(tactic, Tactic::Simplify), "{tactic:?}");
        }
    }

    #[test]
    fn an_empty_clause_is_written_as_one() {
        let text = write("P", 2, &[vec![1, -2], vec![]]);
        assert!(text.ends_with("p cnf 2 2\n1 -2 0\n0\n"), "{text}");
        assert_eq!(parse(&text).unwrap().2, [vec![1, -2], vec![]]);
    }

    #[test]
    fn verdict_a_file_is_given_to_the_solver_as_it_is() {
        let state = refutation("p cnf 3 3\n1 -2 0\n3 0\n0\n").unwrap();
        let clauses = vec![vec![1, -2], vec![3], vec![]];
        assert_eq!(negated_claim("P", &state).unwrap(), (3, clauses));
    }

    /// The clauses of a goal's hypotheses, and those of its target.
    type Claim = (Vec<Vec<i64>>, Vec<Vec<i64>>);

    /// Whether `test` holds of every assignment to `vars` variables.
    fn always(vars: usize, test: impl Fn(&dyn Fn(&[i64]) -> bool) -> bool) -> bool {
        (0..1_u32 << vars).all(|bits| {
            test(&|clause: &[i64]| {
                clause
                    .iter()
                    .any(|lit| (bits >> (lit.unsigned_abs() - 1) & 1 == 1) == (*lit > 0))
            })
        })
    }

    fn clauses(most: usize) -> impl Strategy<Value = Vec<Vec<i64>>> {
        let literal = (1..=3_i64, any::<bool>()).prop_map(|(v, yes)| if yes { v } else { -v });
        prop::collection::vec(prop::collection::vec(literal, 0..3), 0..=most)
    }

    fn holds(goals: &[Claim]) -> bool {
        always(3, |yes| {
            goals.iter().all(|(given, target)| {
                !given.iter().all(|c| yes(c)) || target.iter().all(|c| yes(c))
            })
        })
    }

    fn state_of(goals: &[Claim]) -> ProofState {
        let make = |(given, target): &Claim| {
            let given: Vec<&[i64]> = given.iter().map(|c| &c[..]).collect();
            goal(
                &given,
                app("and", target.iter().map(|c| clause_term(c)).collect()),
            )
        };
        state(goals.iter().map(make).collect())
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(4000))]

        /// Against truth tables: the clauses cannot be satisfied exactly if the
        /// goals hold, before and after a lemma is added.
        #[test]
        fn verdict_the_clauses_are_the_negated_claim(
            goals in prop::collection::vec((clauses(3), clauses(2)), 1..=2),
            lemma in clauses(1),
        ) {
            let first = state_of(&goals);
            if let Ok((vars, negated)) = negated_claim("P", &first) {
                let unsatisfiable = always(vars, |yes| !negated.iter().all(|c| yes(c)));
                prop_assert_eq!(unsatisfiable, holds(&goals));
            }
            // With a lemma a claim may become unproved, but never proved.
            if let [lemma] = &lemma[..] {
                let next = add_clause(&first, lemma, &Tactic::Simplify);
                let (vars, negated) = negated_claim("P", &next).unwrap();
                if vars <= 16 && always(vars, |yes| !negated.iter().all(|c| yes(c))) {
                    prop_assert!(holds(&goals), "{lemma:?} proves too much");
                }
            }
        }
    }
}
