// SPDX-FileCopyrightText: 2026 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! Claims a program source states without proof, for the program verifiers.
//!
//! These verifiers prove everything that follows from the assumptions in the
//! file, print an ordinary success summary and exit 0, so the assumptions are
//! only visible in the source. Both axiom trackers (this crate's and
//! `src/rust/verification/axiom_tracker.rs`) read this one table.
//!
//! ## Levels
//!
//! The levels follow what the trackers do for Lean and Coq:
//!
//! * **Warning** for a construct that stands in for a proof or switches a check
//!   off, like `sorry` and `Admitted`: `assume`, `admit`, `{:axiom}`,
//!   `{:verify false}`, `--no-termination`.
//! * **Noted** for a declared premise, like `axiom` and `Axiom`: `axiom`, and a
//!   contract on a routine that has no body here.
//! * **Reject** for `unsafeCoerce`, as for Idris 2.
//!
//! Rules match whole words in the code, not lines: `assumed` is not `assume`,
//! and an attribute split over two lines is still found. String literals count
//! as code (see [`crate::comment_strip`]), so a rule can over-report, and a
//! contract that itself contains a brace can hide that a routine has no body.

use crate::axiom_tracker::DangerLevel;
use crate::comment_strip::{strip_comments, SourceSyntax};

/// A program verifier's input language.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Language {
    Dafny,
    Boogie,
    Viper,
    LiquidHaskell,
    Why3,
    /// C with ACSL annotations (Frama-C).
    Acsl,
}

/// One assumption found in a source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Assumption {
    pub construct: &'static str,
    pub level: DangerLevel,
    pub explanation: &'static str,
    /// 1-based line of the construct.
    pub line: usize,
}

enum Rule {
    /// The word on its own.
    Word(&'static str),
    /// The word as the name of a `{:name ...}` attribute.
    Attribute(&'static str),
    /// The word that starts a `{-@ ... @-}` annotation, in any letter case.
    Annotation(&'static str),
    /// A `--name` option that `getOpt` would take for one of these. It accepts
    /// any unambiguous beginning of a name, so `--noterm` is `--notermination`.
    Options(&'static [&'static str]),
    /// Any occurrence of the text.
    Text(&'static str),
    /// A routine introduced by `keyword` that has an `ensures` and no body.
    NoBody(&'static str),
    /// A C prototype under an ACSL contract.
    Prototype,
}

/// The options of Liquid Haskell that weaken its checks and do not start with
/// `--no-` (`UX/CmdLine.hs`).
const LIQUID_OPTIONS: &[&str] = &[
    "notermination",
    "nostruct",
    "noclasscheck",
    "rw-no-termination-check",
    "allow-unsafe-constructors",
    "skip-module",
    "check-var",
    "checks",
    "expect-any-error",
    "expect-error-containing",
];

type Entry = (Rule, &'static str, DangerLevel, &'static str);

const ASSUMED: &str = "Assumes a claim instead of proving it";
const PREMISE: &str = "Declares a premise that nothing here proves";
const UNCHECKED: &str = "Switches a check off";
const BODILESS: &str = "Trusts the contract of a routine that has no body here";

fn table(language: Language) -> (SourceSyntax, &'static [Entry]) {
    use DangerLevel::{Noted, Reject, Warning};
    use Rule::{Annotation, Attribute, NoBody, Options, Prototype, Text, Word};
    match language {
        Language::Dafny => (
            SourceSyntax::Dafny,
            &[
                (Word("assume"), "assume", Warning, ASSUMED),
                (Word("expect"), "expect", Warning, ASSUMED),
                (Attribute("axiom"), "{:axiom}", Warning, ASSUMED),
                (Attribute("verify"), "{:verify}", Warning, UNCHECKED),
                (Attribute("extern"), "{:extern}", Noted, BODILESS),
                (NoBody("lemma"), "lemma without a body", Noted, BODILESS),
                (NoBody("method"), "method without a body", Noted, BODILESS),
                (
                    NoBody("function"),
                    "function without a body",
                    Noted,
                    BODILESS,
                ),
            ],
        ),
        Language::Boogie => (
            SourceSyntax::Boogie,
            &[
                (Word("assume"), "assume", Warning, ASSUMED),
                (Word("free"), "free", Warning, ASSUMED),
                (Attribute("verify"), "{:verify}", Warning, UNCHECKED),
                (Word("axiom"), "axiom", Noted, PREMISE),
                (
                    NoBody("procedure"),
                    "procedure without a body",
                    Noted,
                    BODILESS,
                ),
            ],
        ),
        Language::Viper => (
            SourceSyntax::Viper,
            &[
                (Word("assume"), "assume", Warning, ASSUMED),
                (Word("inhale"), "inhale", Warning, ASSUMED),
                (Word("axiom"), "axiom", Noted, PREMISE),
                (NoBody("method"), "method without a body", Noted, BODILESS),
                (
                    NoBody("function"),
                    "function without a body",
                    Noted,
                    BODILESS,
                ),
            ],
        ),
        Language::LiquidHaskell => (
            SourceSyntax::LiquidHaskell,
            &[
                (
                    Word("unsafeCoerce"),
                    "unsafeCoerce",
                    Reject,
                    "UNSOUND: bypasses the type system",
                ),
                (Word("undefined"), "undefined", Warning, ASSUMED),
                // `Language.Haskell.Liquid.ProofCombinators` calls these two unsafe.
                (Text("==!"), "==!", Warning, ASSUMED),
                (Word("Admit"), "Admit", Warning, ASSUMED),
                (Word("liquidAssume"), "liquidAssume", Warning, ASSUMED),
                (Word("liquidAssumeB"), "liquidAssumeB", Warning, ASSUMED),
                (Word("unsafeError"), "unsafeError", Warning, ASSUMED),
                (Annotation("assume"), "assume", Warning, ASSUMED),
                (Annotation("invariant"), "invariant", Warning, ASSUMED),
                (Annotation("using"), "using", Warning, ASSUMED),
                (Annotation("define"), "define", Warning, ASSUMED),
                (Annotation("ignore"), "ignore", Warning, UNCHECKED),
                (Annotation("lazy"), "lazy", Warning, UNCHECKED),
                (
                    Annotation("fail"),
                    "fail",
                    Warning,
                    "Asks for the check to fail",
                ),
                (Text("--no-"), "--no-...", Warning, UNCHECKED),
                (Options(LIQUID_OPTIONS), "option", Warning, UNCHECKED),
            ],
        ),
        Language::Why3 => (
            SourceSyntax::Why3,
            &[
                (Word("assume"), "assume", Warning, ASSUMED),
                (Word("axiom"), "axiom", Noted, PREMISE),
                (Word("val"), "val", Noted, BODILESS),
            ],
        ),
        Language::Acsl => (
            SourceSyntax::Acsl,
            &[
                (Word("admit"), "admit", Warning, ASSUMED),
                (Word("axiom"), "axiom", Noted, PREMISE),
                (Word("axiomatic"), "axiomatic", Noted, PREMISE),
                (Prototype, "contract on a prototype", Noted, BODILESS),
            ],
        ),
    }
}

/// Every assumption `source` states, in the order of the table and then of the
/// source.
pub fn find_assumptions(language: Language, source: &str) -> Vec<Assumption> {
    let (syntax, entries) = table(language);
    let code = strip_comments(syntax, source);
    let words = words(&code);
    let mut found = Vec::new();
    for (rule, construct, level, explanation) in entries {
        let at: Vec<usize> = match rule {
            Rule::Word(word) => positions(&words, word),
            Rule::Attribute(name) => positions(&words, name)
                .into_iter()
                .filter(|&i| {
                    let before = code[..i].trim_end();
                    before
                        .strip_suffix(':')
                        .is_some_and(|b| b.trim_end().ends_with('{'))
                })
                .collect(),
            Rule::Annotation(word) => words
                .iter()
                .filter(|(i, w)| {
                    w.eq_ignore_ascii_case(word) && code[..*i].trim_end().ends_with("{-@")
                })
                .map(|(i, _)| *i)
                .collect(),
            Rule::Options(names) => code
                .match_indices("--")
                .map(|(i, _)| i)
                .filter(|i| {
                    let rest = &code[i + 2..];
                    let end = rest.find(|c: char| !c.is_ascii_alphanumeric() && c != '-');
                    let option = &rest[..end.unwrap_or(rest.len())];
                    !option.is_empty() && names.iter().any(|name| name.starts_with(option))
                })
                .collect(),
            Rule::Text(text) => code.match_indices(text).map(|(i, _)| i).collect(),
            Rule::NoBody(keyword) => positions(&words, keyword)
                .into_iter()
                .filter(|&i| lacks_a_body(&code, &words, i))
                .collect(),
            Rule::Prototype => prototypes(&code),
        };
        found.extend(at.into_iter().map(|i| Assumption {
            construct,
            level: *level,
            explanation,
            line: code[..i].matches('\n').count() + 1,
        }));
    }
    found
}

/// The words of `code` with their byte offsets.
fn words(code: &str) -> Vec<(usize, &str)> {
    let in_word = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '$' | '#' | '?');
    let mut words = Vec::new();
    let mut start = None;
    for (i, c) in code.char_indices().chain([(code.len(), ' ')]) {
        match (in_word(c), start) {
            (true, None) => start = Some(i),
            (false, Some(s)) => {
                words.push((s, &code[s..i]));
                start = None;
            },
            _ => {},
        }
    }
    words
}

fn positions(words: &[(usize, &str)], word: &str) -> Vec<usize> {
    words
        .iter()
        .filter(|(_, w)| *w == word)
        .map(|(i, _)| *i)
        .collect()
}

/// Words that start another declaration, and so end the one before.
const DECLARATIONS: [&str; 22] = [
    "lemma",
    "method",
    "function",
    "predicate",
    "procedure",
    "implementation",
    "class",
    "trait",
    "datatype",
    "codatatype",
    "newtype",
    "module",
    "import",
    "const",
    "type",
    "domain",
    "field",
    "axiom",
    "var",
    "constructor",
    "iterator",
    "twostate",
];

/// Whether the routine whose keyword is at `start` has an `ensures` and no `{`
/// before the next declaration. Attributes `{:...}` are not bodies.
fn lacks_a_body(code: &str, words: &[(usize, &str)], start: usize) -> bool {
    let end = words
        .iter()
        .find(|(i, w)| *i > start && DECLARATIONS.contains(w))
        .map_or(code.len(), |(i, _)| *i);
    let text = &code[start..end];
    let promises = words
        .iter()
        .any(|(i, w)| (start..end).contains(i) && *w == "ensures");
    let body = text
        .match_indices('{')
        .any(|(i, _)| !text[i + 1..].trim_start().starts_with(':'));
    promises && !body
}

/// Offsets of the ACSL contracts that sit on a C prototype: an annotation with
/// `ensures` or `assigns`, then `type name(...);`.
fn prototypes(code: &str) -> Vec<usize> {
    let mut found = Vec::new();
    let blocks = code.match_indices("/*@").map(|(start, _)| (start, "*/"));
    let lines = code.match_indices("//@").map(|(start, _)| (start, "\n"));
    for (start, end) in blocks.chain(lines) {
        let Some(length) = code[start..].find(end) else {
            continue;
        };
        let (contract, after) = code[start..].split_at(length + end.len());
        let promises = words(contract)
            .iter()
            .any(|(_, w)| matches!(*w, "ensures" | "assigns"));
        let declaration = after.split([';', '{']).next().unwrap_or("");
        let ends_here = after[declaration.len()..].starts_with(';');
        let head = declaration.split('(').next().unwrap_or("");
        if promises && ends_here && declaration.contains('(') && words(head).len() >= 2 {
            found.push(start);
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use DangerLevel::{Noted, Reject, Warning};

    fn worst(language: Language, source: &str) -> Option<(&'static str, DangerLevel)> {
        find_assumptions(language, source)
            .into_iter()
            .reduce(|a, b| if b.level > a.level { b } else { a })
            .map(|a| (a.construct, a.level))
    }

    /// Each Dafny, Boogie and Why3 source here was run: Dafny 4.11.0 (the
    /// bodiless lemma and `{:verify false}` on 2.3.0), Boogie 3.5.8 and Why3
    /// 1.6.0 with Z3 all report `false` as proved and exit 0.
    #[test]
    fn assumptions_that_prove_false_are_found() {
        for (language, source, construct, level) in [
            (
                Language::Dafny,
                "lemma L() ensures false { assume {:axiom} false; }",
                "assume",
                Warning,
            ),
            (
                Language::Dafny,
                "method M() ensures false { expect false; }",
                "expect",
                Warning,
            ),
            (
                Language::Dafny,
                "lemma {:axiom} L() ensures false",
                "{:axiom}",
                Warning,
            ),
            (
                Language::Dafny,
                "lemma {:\naxiom} L() ensures false",
                "{:axiom}",
                Warning,
            ),
            (
                Language::Dafny,
                "lemma {:verify false} L() ensures false { }",
                "{:verify}",
                Warning,
            ),
            (
                Language::Dafny,
                "lemma L() ensures false\nlemma M() ensures false { L(); }",
                "lemma without a body",
                Noted,
            ),
            (
                Language::Boogie,
                "procedure P() ensures false; { assume false; }",
                "assume",
                Warning,
            ),
            (
                Language::Boogie,
                "procedure Q(); free ensures false;",
                "free",
                Warning,
            ),
            (
                Language::Boogie,
                "procedure {:verify false} P() ensures false; { }",
                "{:verify}",
                Warning,
            ),
            (
                Language::Boogie,
                "axiom false; procedure P() ensures false; { }",
                "axiom",
                Noted,
            ),
            (
                Language::Boogie,
                "procedure Q(); ensures false; procedure P() ensures false; { call Q(); }",
                "procedure without a body",
                Noted,
            ),
            (
                Language::Why3,
                "let f () ensures { false } = assume { false }",
                "assume",
                Warning,
            ),
            (
                Language::Why3,
                "axiom a : false goal g : false",
                "axiom",
                Noted,
            ),
            (
                Language::Why3,
                "val q () : unit ensures { false }",
                "val",
                Noted,
            ),
        ] {
            assert_eq!(
                worst(language, source),
                Some((construct, level)),
                "{source}"
            );
        }
    }

    /// Each source was run, and the tool reports `false`, or `x = x + 1`, as
    /// proved and exits 0: Silicon 1.1-SNAPSHOT (6b540aa4, the current
    /// ViperTools), Liquid Haskell 0.9.4.7.0 with GHC 9.4.7 (`module` and
    /// `import` lines left out here), Frama-C 31.0 (WP) with Z3 4.8.12.
    #[test]
    fn assumptions_of_the_other_verifiers_are_found() {
        const VIPER: Language = Language::Viper;
        const LIQUID: Language = Language::LiquidHaskell;
        const ACSL: Language = Language::Acsl;
        const LOOP: &str = "{-@ f :: Int -> {v:Int | false} @-}\nf :: Int -> Int\nf x = f x\n";
        const PLAIN: &str = "{-@ f :: Int -> {v:Int | false} @-}\nf :: Int -> Int\nf x = x\n";
        const PROVE: &str = "/*@ ensures \\false; */ void f(void) { }\n";
        const CALL: &str = "/*@ ensures \\false; */ void f(void) { g(); }\n";
        for (language, source, rest, construct, level) in [
            (
                VIPER,
                "method f() ensures false { inhale false }",
                "",
                "inhale",
                Warning,
            ),
            (
                VIPER,
                "method f() ensures false { assume false }",
                "",
                "assume",
                Warning,
            ),
            (
                VIPER,
                "domain D { function h(): Int axiom { h() == 1 && h() == 2 } }\n",
                "method f() ensures false { var x: Int := h() }",
                "axiom",
                Noted,
            ),
            (
                VIPER,
                "method g() ensures false\n",
                "method f() ensures false { g() }",
                "method without a body",
                Noted,
            ),
            (
                VIPER,
                "function g(): Bool ensures false\n",
                "method f() ensures false { var b: Bool := g() }",
                "function without a body",
                Noted,
            ),
            (
                LIQUID,
                "{-@ assume f :: Int -> {v:Int | false} @-}\n",
                "f x = x\n{-@ g :: Int -> {v:Int | false} 17944 17944}\ng x = f x",
                "assume",
                Warning,
            ),
            (
                LIQUID,
                "{-@ invariant {v:Int | false} @-}\n",
                PLAIN,
                "invariant",
                Warning,
            ),
            (
                LIQUID,
                "{-@ using (Int) as {v:Int | false} @-}\n",
                PLAIN,
                "using",
                Warning,
            ),
            (LIQUID, "{-@ fail f @-}\n", PLAIN, "fail", Warning),
            (LIQUID, "{-@ lazy f @-}\n", LOOP, "lazy", Warning),
            (
                LIQUID,
                "{-@ LIQUID \"--no-termination\" @-}\n",
                LOOP,
                "--no-...",
                Warning,
            ),
            (
                LIQUID,
                "{-@ LIQUID \"--notermination\" @-}\n",
                LOOP,
                "option",
                Warning,
            ),
            (
                LIQUID,
                "{-@ liquid \"--noterm\" @-}\n",
                LOOP,
                "option",
                Warning,
            ),
            (
                LIQUID,
                "{-# OPTIONS_GHC -fplugin-opt=LiquidHaskell:--notermination #-}\n",
                LOOP,
                "option",
                Warning,
            ),
            // SAFE, with `f` left out of the check.
            (
                LIQUID,
                "{-@ LIQUID \"--check-var=g\" @-}\n",
                PLAIN,
                "option",
                Warning,
            ),
            (
                LIQUID,
                "{-@ f :: Int -> {v:Int | false} @-}\n",
                "f x = undefined",
                "undefined",
                Warning,
            ),
            (
                LIQUID,
                "{-@ f :: Int -> {v:Int | false} @-}\n",
                "f x = unsafeCoerce x",
                "unsafeCoerce",
                Reject,
            ),
            (
                LIQUID,
                "{-@ f :: x:Int -> {v:Int | x = x + 1} @-}\n",
                "f x = x ==! x + 1",
                "==!",
                Warning,
            ),
            (
                LIQUID,
                "{-@ f :: x:Int -> {x = x + 1} @-}\n",
                "f x = x *** Admit",
                "Admit",
                Warning,
            ),
            (
                LIQUID,
                "{-@ f :: x:Int -> {v:Int | x = x + 1} 20430 20430}\n",
                "f x = unsafeError \"no\"",
                "unsafeError",
                Warning,
            ),
            (
                LIQUID,
                "{-@ f :: x:Int -> {v:Int | x = x + 1} @-}\n",
                "f x = liquidAssume (x == x + 1) x",
                "liquidAssume",
                Warning,
            ),
            (
                ACSL,
                "void f(void) { /*@ admit \\false; */ /*@ assert \\false; */ }",
                "",
                "admit",
                Warning,
            ),
            (
                ACSL,
                "/*@ admit ensures \\false; */ void f(void) { }",
                "",
                "admit",
                Warning,
            ),
            (
                ACSL,
                "/*@ admit requires \\false; assigns \\nothing; */ void g(void) { }\n",
                "void f(void) { g(); /*@ assert \\false; */ }",
                "admit",
                Warning,
            ),
            (
                ACSL,
                "//@ admit lemma l: \\false;\n",
                PROVE,
                "admit",
                Warning,
            ),
            (
                ACSL,
                "/*@ axiomatic A { axiom a: \\false; } */\n",
                PROVE,
                "axiom",
                Noted,
            ),
            (
                ACSL,
                "/*@ ensures \\false; assigns \\nothing; */ void g(void);\n",
                CALL,
                "contract on a prototype",
                Noted,
            ),
            (
                ACSL,
                "//@ ensures \\false;\nvoid g(void);\n",
                CALL,
                "contract on a prototype",
                Noted,
            ),
            (
                ACSL,
                "/*@ behavior b: ensures \\false; */\nextern void g(void);\n",
                CALL,
                "contract on a prototype",
                Noted,
            ),
        ] {
            let source = format!("{source}{rest}");
            assert_eq!(
                worst(language, &source),
                Some((construct, level)),
                "{source}"
            );
        }
    }

    /// From the documentation and source of Liquid Haskell, without a run that
    /// proves a falsehood: `ignore` ("will disable the checking",
    /// `options.md`; a run did skip the check), `define` ("force LiquidHaskell
    /// to treat each occurrence ... as a predefined logical expression",
    /// `options.md`; newer than the version here), and the other option names
    /// (`UX/CmdLine.hs`).
    #[test]
    fn documented_liquid_haskell_assumptions_are_found() {
        for (source, construct) in [
            ("{-@ ignore f @-}", "ignore"),
            ("{-@ define f x = (x + 1) @-}", "define"),
            ("{-@ LIQUID \"--allow-unsafe-constructors\" @-}", "option"),
            ("{-@ LIQUID \"--rw-no-termination-check\" @-}", "option"),
            ("{-@ LIQUID \"--skip-module\" @-}", "option"),
        ] {
            assert_eq!(
                worst(Language::LiquidHaskell, source),
                Some((construct, Warning)),
                "{source}"
            );
        }
    }

    #[test]
    fn honest_sources_are_clean() {
        for (language, source) in [
            (
                Language::Dafny,
                "// assume\n/* {:axiom} */ lemma assumed() ensures true { assert true; }",
            ),
            (
                Language::Dafny,
                "method axiom_verify(x: int) requires x > 0 { }",
            ),
            (
                Language::Boogie,
                "procedure P(x: int) returns (y: int) ensures y == x; { y := x; }",
            ),
            (
                Language::Viper,
                "field f: Int method m(x: Ref) requires acc(x.f) ensures acc(x.f) { x.f := 1 }",
            ),
            (
                Language::LiquidHaskell,
                "-- assume\n{- lazy -}\n{-@ f :: Nat -> Nat @-}\nf x = x",
            ),
            // Ordinary names, and options that weaken nothing.
            (
                Language::LiquidHaskell,
                "{-@ LIQUID \"--ple\" 22175 22175}\n{-@ LIQUID \"--reflection\" 22175 22175}\nfail x = ignore (lazy x)",
            ),
            (Language::Why3, "(* assume *) goal value : true"),
            (
                Language::Acsl,
                "// admit\n/* axiom */\n/*@ ensures \\result == x; */\nint f(int x) { return x; }",
            ),
            (
                Language::Acsl,
                "void f(void) { /*@ assert \\true; */ g(1); }",
            ),
        ] {
            assert_eq!(find_assumptions(language, source), [], "{source}");
        }
    }

    /// A string may not hide code from the scan. Dafny 4.11.0 verifies the
    /// first source: a backslash does not escape the quote in `@"\"`.
    #[test]
    fn strings_do_not_hide_an_assumption() {
        for (language, source) in [
            (
                Language::Dafny,
                "const a := @\"\\\"; const b := \"// \"; method M() { assume false; }",
            ),
            (
                Language::Dafny,
                "const c := '\"'; const b := \"/* \"; method M() { assume false; }",
            ),
            (
                Language::Why3,
                "let ( *) = 1 let mul = (*) let f () = assume { false }",
            ),
            (
                Language::Acsl,
                "char q = '\"'; char *s = \"/*\"; void f(void) { //@ admit \\false;\n}",
            ),
        ] {
            assert!(!find_assumptions(language, source).is_empty(), "{source}");
        }
    }

    #[test]
    fn a_finding_carries_its_line() {
        let found = find_assumptions(Language::Boogie, "// x\n\nassume false;");
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].line, 3);
    }
}
