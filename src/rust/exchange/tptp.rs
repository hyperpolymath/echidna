// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

//! TPTP (Thousands of Problems for Theorem Provers) exchange format
//!
//! The universal exchange format for first-order ATP backends
//! (Vampire, E, SPASS, Princess, iProver, Twee, …).
//!
//! Supports importing and exporting CNF and FOF problems, plus
//! best-effort translation to/from SMT-LIB v2 for cross-prover
//! interoperability. TFF/THF dialects are recognised at parse time
//! but rejected for translation to keep this module conservative.

#![allow(dead_code)]

use serde::{Deserialize, Serialize};

/// Common error type for proof exchange modules.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExchangeError {
    /// The TPTP dialect (TFF / THF) is not supported for this operation.
    UnsupportedDialect(String),
    /// Parser failed at the given message.
    ParseError(String),
    /// A semantic translation step could not be performed.
    TranslationError(String),
    /// The problem contains neither axioms nor a conjecture.
    EmptyProblem,
}

impl std::fmt::Display for ExchangeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ExchangeError::UnsupportedDialect(d) => write!(f, "unsupported TPTP dialect: {}", d),
            ExchangeError::ParseError(m) => write!(f, "parse error: {}", m),
            ExchangeError::TranslationError(m) => write!(f, "translation error: {}", m),
            ExchangeError::EmptyProblem => write!(f, "empty problem (no axioms, no conjecture)"),
        }
    }
}

impl std::error::Error for ExchangeError {}

/// Recognised TPTP dialects.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum TptpDialect {
    Cnf,
    Fof,
    Tff,
    Thf,
    Tcf,
}

impl TptpDialect {
    fn from_keyword(kw: &str) -> Option<Self> {
        match kw {
            "cnf" => Some(TptpDialect::Cnf),
            "fof" => Some(TptpDialect::Fof),
            "tff" => Some(TptpDialect::Tff),
            "thf" => Some(TptpDialect::Thf),
            "tcf" => Some(TptpDialect::Tcf),
            _ => None,
        }
    }

    fn keyword(&self) -> &'static str {
        match self {
            TptpDialect::Cnf => "cnf",
            TptpDialect::Fof => "fof",
            TptpDialect::Tff => "tff",
            TptpDialect::Thf => "thf",
            TptpDialect::Tcf => "tcf",
        }
    }
}

/// Role of a TPTP-annotated formula.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum TptpRole {
    Axiom,
    Hypothesis,
    Definition,
    Conjecture,
    NegatedConjecture,
    Theorem,
    Lemma,
    Type,
    Unknown,
}

impl TptpRole {
    fn from_str(s: &str) -> Self {
        match s.trim() {
            "axiom" => TptpRole::Axiom,
            "hypothesis" => TptpRole::Hypothesis,
            "definition" => TptpRole::Definition,
            "conjecture" => TptpRole::Conjecture,
            "negated_conjecture" => TptpRole::NegatedConjecture,
            "theorem" => TptpRole::Theorem,
            "lemma" => TptpRole::Lemma,
            "type" => TptpRole::Type,
            _ => TptpRole::Unknown,
        }
    }

    fn as_str(&self) -> &'static str {
        match self {
            TptpRole::Axiom => "axiom",
            TptpRole::Hypothesis => "hypothesis",
            TptpRole::Definition => "definition",
            TptpRole::Conjecture => "conjecture",
            TptpRole::NegatedConjecture => "negated_conjecture",
            TptpRole::Theorem => "theorem",
            TptpRole::Lemma => "lemma",
            TptpRole::Type => "type",
            TptpRole::Unknown => "unknown",
        }
    }
}

/// A single TPTP-annotated formula. The `formula` field stores raw text;
/// callers should not assume any further structural parsing.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TptpFormula {
    pub name: String,
    pub role: TptpRole,
    pub formula: String,
    pub source: Option<String>,
}

/// A complete TPTP problem.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TptpProblem {
    pub name: Option<String>,
    pub axioms: Vec<TptpFormula>,
    pub conjecture: Option<TptpFormula>,
    pub includes: Vec<String>,
    pub dialect: TptpDialect,
}

/// TPTP exchange driver.
#[derive(Debug, Clone, Default)]
pub struct TptpExchange {
    /// Whether to emit comments on export.
    pub emit_comments: bool,
}

impl TptpExchange {
    pub fn new() -> Self {
        Self {
            emit_comments: true,
        }
    }

    /// Import a TPTP source file into a structured problem.
    pub fn import_problem(content: &str) -> Result<TptpProblem, ExchangeError> {
        let mut axioms: Vec<TptpFormula> = Vec::new();
        let mut conjecture: Option<TptpFormula> = None;
        let mut includes: Vec<String> = Vec::new();
        let mut dialect: Option<TptpDialect> = None;

        for raw_stmt in split_statements(content)? {
            let stmt = raw_stmt.trim();
            if stmt.is_empty() {
                continue;
            }

            let malformed =
                || ExchangeError::ParseError(format!("malformed annotated formula: {}", stmt));
            let (kw, body) = stmt.split_once('(').ok_or_else(malformed)?;
            let parts = split_annotated(body.strip_suffix(')').ok_or_else(malformed)?);
            if parts.iter().any(|part| part.trim().is_empty()) {
                return Err(malformed());
            }

            let kw = kw.trim();
            if kw == "include" {
                // `include('file', [names])` takes only some of the file.
                let [file] = parts.as_slice() else {
                    return Err(malformed());
                };
                includes.push(file_name(file.trim()).ok_or_else(malformed)?.to_string());
                continue;
            }

            let dial = TptpDialect::from_keyword(kw)
                .ok_or_else(|| ExchangeError::ParseError(format!("unknown keyword: {}", kw)))?;
            // A problem is written back under one keyword, and a `cnf` clause
            // does not mean what the same text means as `fof`.
            if *dialect.get_or_insert(dial) != dial {
                return Err(ExchangeError::ParseError(format!(
                    "{} after another dialect: {}",
                    kw, stmt
                )));
            }

            // name, role, formula [, source [, info]]
            if parts.len() < 3 {
                return Err(malformed());
            }
            let name = parts[0].trim().to_string();
            let role = TptpRole::from_str(parts[1].trim());
            let formula = parts[2].trim().to_string();
            let source = (parts.len() > 3).then(|| parts[3..].join(",").trim().to_string());

            let f = TptpFormula {
                name,
                role,
                formula,
                source,
            };

            match role {
                TptpRole::Conjecture => {
                    if conjecture.replace(f).is_some() {
                        return Err(ExchangeError::ParseError("more than one conjecture".into()));
                    }
                },
                _ => axioms.push(f),
            }
        }

        let dialect = dialect.unwrap_or(TptpDialect::Fof);

        Ok(TptpProblem {
            name: None,
            axioms,
            conjecture,
            includes,
            dialect,
        })
    }

    /// Emit a TPTP problem back to text.
    pub fn export_problem(problem: &TptpProblem) -> Result<String, ExchangeError> {
        if problem.axioms.is_empty() && problem.conjecture.is_none() && problem.includes.is_empty()
        {
            return Err(ExchangeError::EmptyProblem);
        }
        let mut out = String::new();
        if let Some(name) = &problem.name {
            out.push_str(&format!("%% problem: {}\n", name));
        }
        for inc in &problem.includes {
            out.push_str(&format!("include('{}').\n", inc));
        }
        let kw = problem.dialect.keyword();
        for f in problem.axioms.iter().chain(&problem.conjecture) {
            let source = f
                .source
                .iter()
                .map(|s| format!(", {s}"))
                .collect::<String>();
            out.push_str(&format!(
                "{}({}, {}, {}{}).\n",
                kw,
                f.name,
                f.role.as_str(),
                f.formula,
                source
            ));
        }
        Ok(out)
    }

    /// Convert a CNF or FOF TPTP problem to SMT-LIB v2 text.
    pub fn translate_to_smtlib(problem: &TptpProblem) -> Result<String, ExchangeError> {
        match problem.dialect {
            TptpDialect::Cnf | TptpDialect::Fof => {},
            d => {
                return Err(ExchangeError::UnsupportedDialect(format!("{:?}", d)));
            },
        }
        if problem.axioms.is_empty() && problem.conjecture.is_none() {
            return Err(ExchangeError::EmptyProblem);
        }
        let mut out = String::new();
        out.push_str("(set-logic UF)\n");
        // Collect predicate / function symbols by a cheap lexical scan.
        let mut symbols: Vec<String> = Vec::new();
        for f in problem.axioms.iter().chain(problem.conjecture.iter()) {
            collect_symbols(&f.formula, &mut symbols);
        }
        symbols.sort();
        symbols.dedup();
        for sym in &symbols {
            out.push_str(&format!("(declare-fun {} () Bool)\n", sym));
        }
        for f in &problem.axioms {
            out.push_str(&format!(
                "(assert {}) ; from {}\n",
                tptp_to_smt(&f.formula),
                f.name
            ));
        }
        if let Some(c) = &problem.conjecture {
            // Conjecture is asserted negated for refutational provers.
            out.push_str(&format!(
                "(assert (not {})) ; conjecture {}\n",
                tptp_to_smt(&c.formula),
                c.name
            ));
        }
        out.push_str("(check-sat)\n");
        Ok(out)
    }

    /// Best-effort reverse translation from SMT-LIB v2 to a TPTP FOF problem.
    pub fn translate_from_smtlib(smt: &str) -> Result<TptpProblem, ExchangeError> {
        let mut axioms = Vec::new();
        let mut conjecture = None;
        let mut counter = 0usize;
        for line in smt.lines() {
            let l = line.trim();
            if let Some(rest) = l.strip_prefix("(assert ") {
                let body = rest.trim_end_matches(')').trim();
                let is_neg_conjecture = body.starts_with("(not ");
                let formula = smt_to_tptp(body);
                let f = TptpFormula {
                    name: format!("smt_{}", counter),
                    role: if is_neg_conjecture {
                        TptpRole::Conjecture
                    } else {
                        TptpRole::Axiom
                    },
                    formula,
                    source: None,
                };
                if is_neg_conjecture && conjecture.is_none() {
                    conjecture = Some(f);
                } else {
                    axioms.push(f);
                }
                counter += 1;
            }
        }
        if axioms.is_empty() && conjecture.is_none() {
            return Err(ExchangeError::EmptyProblem);
        }
        Ok(TptpProblem {
            name: None,
            axioms,
            conjecture,
            includes: vec![],
            dialect: TptpDialect::Fof,
        })
    }
}

/// Split TPTP text into its statements, each without the `.` that ends it.
/// Comments and line breaks become spaces; quoted text is kept as it is.
fn split_statements(content: &str) -> Result<Vec<String>, ExchangeError> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut buf = String::new();
    let mut quote = None;
    let mut chars = content.chars().peekable();
    while let Some(c) = chars.next() {
        if let Some(q) = quote {
            buf.push(c);
            if c == '\\' {
                buf.extend(chars.next());
            } else if c == q {
                quote = None;
            }
            continue;
        }
        match c {
            '%' => {
                while chars.next_if(|&c| c != '\n').is_some() {}
                buf.push(' ');
                continue;
            },
            '/' if chars.next_if_eq(&'*').is_some() => {
                let mut last = ' ';
                loop {
                    match chars.next() {
                        Some('/') if last == '*' => break,
                        Some(c) => last = c,
                        None => return Err(ExchangeError::ParseError("open comment".into())),
                    }
                }
                buf.push(' ');
                continue;
            },
            '\'' | '"' => quote = Some(c),
            '(' | '[' => depth += 1,
            ')' | ']' => {
                depth = depth.checked_sub(1).ok_or_else(|| {
                    ExchangeError::ParseError(format!("unbalanced '{c}' after: {buf}"))
                })?;
            },
            '.' if depth == 0 => {
                out.push(std::mem::take(&mut buf).trim().to_string());
                continue;
            },
            _ => {},
        }
        buf.push(if c.is_whitespace() { ' ' } else { c });
    }
    if quote.is_some() || !buf.trim().is_empty() {
        return Err(ExchangeError::ParseError(format!(
            "statement not ended: {}",
            buf.trim()
        )));
    }
    Ok(out)
}

/// The name in an `include`, as it is written between single quotes. Nothing if `text`
/// is more than one name, or cannot be written like that.
fn file_name(text: &str) -> Option<&str> {
    let inside = |quote: char| text.strip_prefix(quote)?.strip_suffix(quote);
    let (name, ends) = match (inside('\''), inside('"')) {
        (Some(name), _) => (name, &['\''][..]),
        (None, name) => (name.unwrap_or(text), &['\'', '"'][..]),
    };
    let mut chars = name.chars();
    while let Some(c) = chars.next() {
        if ends.contains(&c) || (c == '\\' && chars.next().is_none()) {
            return None;
        }
    }
    Some(name).filter(|name| !name.is_empty())
}

/// Split a TPTP annotated formula body on commas at depth 0.
fn split_annotated(body: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = 0;
    let mut depth = 0i32;
    let mut quote = None;
    let mut chars = body.char_indices();
    while let Some((i, c)) = chars.next() {
        match (quote, c) {
            (Some(_), '\\') => drop(chars.next()),
            (Some(q), _) if c == q => quote = None,
            (Some(_), _) => {},
            (None, '\'' | '"') => quote = Some(c),
            (None, '(' | '[') => depth += 1,
            (None, ')' | ']') => depth -= 1,
            (None, ',') if depth == 0 => {
                out.push(&body[start..i]);
                start = i + 1;
            },
            _ => {},
        }
    }
    out.push(&body[start..]);
    out
}

/// Cheap lexical scan for predicate-like identifiers.
fn collect_symbols(formula: &str, into: &mut Vec<String>) {
    let mut current = String::new();
    for c in formula.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            current.push(c);
        } else {
            if !current.is_empty() {
                let token = current.clone();
                if token.chars().next().is_some_and(|c| c.is_ascii_lowercase())
                    && !matches!(
                        token.as_str(),
                        "true" | "false" | "and" | "or" | "not" | "implies"
                    )
                {
                    into.push(token);
                }
                current.clear();
            }
        }
    }
    if !current.is_empty()
        && current
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_lowercase())
    {
        into.push(current);
    }
}

/// Map TPTP connective tokens to SMT-LIB. Conservative — only handles the
/// most common syntactic patterns and otherwise passes through.
fn tptp_to_smt(f: &str) -> String {
    f.replace("&", " and ")
        .replace("|", " or ")
        .replace("=>", " implies ")
        .replace("~", " not ")
}

fn smt_to_tptp(f: &str) -> String {
    f.replace("(and ", "(")
        .replace("(or ", "(")
        .replace("(not ", "~(")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fof_roundtrip() {
        let src = "fof(ax1, axiom, (p | q)).\nfof(g, conjecture, p).\n";
        let problem = TptpExchange::import_problem(src).unwrap();
        assert_eq!(problem.axioms.len(), 1);
        assert!(problem.conjecture.is_some());
        let emitted = TptpExchange::export_problem(&problem).unwrap();
        let reparsed = TptpExchange::import_problem(&emitted).unwrap();
        assert_eq!(reparsed.axioms.len(), 1);
        assert!(reparsed.conjecture.is_some());
        assert_eq!(reparsed.dialect, TptpDialect::Fof);
    }

    /// Regression (found by `fuzz_exchange`): a quote in the name ended it when it was
    /// written, and what followed was read as something else.
    #[test]
    fn an_included_name_is_written_as_it_was_read() {
        for (text, name) in [
            ("'Axioms/SET001-0.ax'", "Axioms/SET001-0.ax"),
            ("SET001-0.ax", "SET001-0.ax"),
            ("\"a b\"", "a b"),
            (" 'a\nb' ", "a\nb"),
            (r"'it\'s'", r"it\'s"),
            (r"'a\\'", r"a\\"),
            ("'a\"b'", "a\"b"),
        ] {
            let problem = TptpExchange::import_problem(&format!("include({text}).")).unwrap();
            assert_eq!(problem.includes, [name], "{text}");
            let written = TptpExchange::export_problem(&problem).unwrap();
            assert_eq!(written, format!("include('{name}').\n"));
            assert_eq!(TptpExchange::import_problem(&written), Ok(problem));
        }
        for text in [
            "a '\n' b",
            "'a' 'b'",
            "\"it's\"",
            "\"a\" \"b\"",
            "''",
            "a\\",
        ] {
            let read = TptpExchange::import_problem(&format!("include({text})."));
            assert!(read.is_err(), "{text}: {read:?}");
        }
    }

    #[test]
    fn test_axiom_only_problem_has_no_conjecture() {
        let src = "fof(ax1, axiom, p).\nfof(ax2, axiom, q).\n";
        let problem = TptpExchange::import_problem(src).unwrap();
        assert_eq!(problem.axioms.len(), 2);
        assert!(problem.conjecture.is_none());
    }

    #[test]
    fn test_cnf_to_smtlib() {
        let src = "cnf(c1, axiom, p | ~q).\ncnf(g, conjecture, p).\n";
        let problem = TptpExchange::import_problem(src).unwrap();
        let smt = TptpExchange::translate_to_smtlib(&problem).unwrap();
        assert!(smt.contains("(set-logic UF)"));
        assert!(smt.contains("(check-sat)"));
        assert!(smt.contains("(declare-fun p () Bool)"));
    }

    #[test]
    fn test_export_empty_problem_errors() {
        let p = TptpProblem {
            name: None,
            axioms: vec![],
            conjecture: None,
            includes: vec![],
            dialect: TptpDialect::Fof,
        };
        assert_eq!(
            TptpExchange::export_problem(&p),
            Err(ExchangeError::EmptyProblem)
        );
    }

    #[test]
    fn test_thf_rejected_for_smtlib() {
        let p = TptpProblem {
            name: None,
            axioms: vec![TptpFormula {
                name: "a".into(),
                role: TptpRole::Axiom,
                formula: "p".into(),
                source: None,
            }],
            conjecture: None,
            includes: vec![],
            dialect: TptpDialect::Thf,
        };
        match TptpExchange::translate_to_smtlib(&p) {
            Err(ExchangeError::UnsupportedDialect(_)) => {},
            other => panic!("expected UnsupportedDialect, got {:?}", other),
        }
    }

    #[test]
    fn test_translate_from_smtlib_recovers_conjecture() {
        let smt = "(set-logic UF)\n(assert p)\n(assert (not q))\n(check-sat)\n";
        let problem = TptpExchange::translate_from_smtlib(smt).unwrap();
        assert_eq!(problem.axioms.len(), 1);
        assert!(problem.conjecture.is_some());
    }
}
