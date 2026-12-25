// SPDX-License-Identifier: MPL-2.0

//! Comment stripping for the axiom scan.
//!
//! The scan used to drop a whole line when it *started* with a comment
//! opener, so `(* x *) Admitted.` hid a Coq `Admitted` from the tracker
//! while `coqc` accepted the file. This module instead blanks out exactly
//! the comment text, so the code after a comment, on the same line, is
//! still scanned.
//!
//! ## Contract
//!
//! [`strip_comments`] returns a string with the same number of lines as its
//! input, in which every character of a recognised comment is replaced by a
//! space and every other character is kept. A pattern that the scan finds in
//! the result therefore sits on the line where it sits in the input, and two
//! tokens on either side of a comment are never joined into one.
//!
//! ## Fail closed
//!
//! The lexer has to agree with the prover about where comments are. Where it
//! might not, it errs towards treating text as code, because a comment it
//! invents can hide a real escape hatch, while code it invents can only
//! cause a false finding:
//!
//! * String literals are skipped, so a comment opener inside one does not
//!   start a comment. Their text is kept and scanned.
//! * `--` starts a line comment only when the character before it cannot
//!   end a name and the character after the dashes is not an operator
//!   symbol (the Haskell rule), so `a--b` and `-->` are code.
//! * Where this crate is not sure that block comments nest (Isabelle, F*),
//!   a comment ends at the first closer. Those regions are a subset of the
//!   true ones under either reading.
//! * Agda's `{-# … #-}` pragmas are code: `--type-in-type` in one is found.
//! * Isabelle cartouches and verbatim text, and HOL4 term quotations, are
//!   code: a comment opener inside them does not start a comment.
//! * An unterminated block comment runs to the end of the input; the prover
//!   refuses such a file anyway.

/// The source languages whose comments the scan strips.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SourceSyntax {
    /// Lean 4: `--`, nested `/- -/`, `"…"` with `\` escapes, raw strings,
    /// character literals.
    Lean,
    /// Agda: `--`, nested `{- -}`, `{-# … #-}` pragmas (code).
    Agda,
    /// Idris 2: `--`, nested `{- -}`.
    Idris2,
    /// Coq / Rocq: nested `(* *)`; strings are `"…"` with `""` escapes and
    /// are lexed inside comments too, as `coqc` does.
    Coq,
    /// Isabelle: `(* *)` (first closer ends it), strings, cartouches,
    /// `{* … *}` verbatim text.
    Isabelle,
    /// HOL4 (Standard ML): nested `(* *)`, strings, term quotations.
    Hol4,
    /// F*: `(* *)` (first closer ends it) and `//`.
    FStar,
    /// Dafny: `//`, nested `/* */`, `"…"` with `\` escapes,
    /// verbatim `@"…"` with `""` escapes, character literals.
    Dafny,
    /// Boogie: `//`, nested `/* */`, strings.
    Boogie,
    /// Viper: `//`, `/* */` (first closer ends it).
    Viper,
    /// Haskell with Liquid Haskell: `--`, `{- -}` (first closer ends it);
    /// `{-@ … @-}` and `{-# … #-}` are code.
    LiquidHaskell,
    /// Why3: nested `(* *)`; `(*)` is an operator.
    Why3,
    /// C with ACSL: `//`, `/* */`; `/*@ … */` and `//@` are code.
    Acsl,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Escape {
    Backslash,
    Doubled,
}

/// A region kept as code, inside which comment openers mean nothing.
struct Protected {
    opens: &'static [&'static str],
    closes: &'static [&'static str],
    nested: bool,
}

#[derive(Clone, Copy)]
struct Rules {
    dash_line: bool,
    slash_line: bool,
    block: (&'static str, &'static str),
    nested: bool,
    pragmas: &'static [(&'static str, &'static str)],
    /// Text that starts with a comment opener and is code.
    not_comments: &'static [&'static str],
    verbatim_strings: bool,
    string_quotes: &'static [char],
    escape: Escape,
    strings_in_comments: bool,
    char_literals: bool,
    lean_raw_strings: bool,
    protected: &'static [Protected],
}

const ISABELLE_PROTECTED: &[Protected] = &[
    Protected {
        opens: &["\u{2039}", "\\<open>"],
        closes: &["\u{203a}", "\\<close>"],
        nested: true,
    },
    Protected {
        opens: &["{*"],
        closes: &["*}"],
        nested: false,
    },
];

const HOL4_PROTECTED: &[Protected] = &[
    Protected {
        opens: &["`"],
        closes: &["`"],
        nested: false,
    },
    Protected {
        opens: &["\u{201c}"],
        closes: &["\u{201d}"],
        nested: false,
    },
];

fn rules(syntax: SourceSyntax) -> Rules {
    let base = Rules {
        dash_line: false,
        slash_line: false,
        block: ("(*", "*)"),
        nested: true,
        pragmas: &[],
        not_comments: &[],
        verbatim_strings: false,
        string_quotes: &['"'],
        escape: Escape::Backslash,
        strings_in_comments: false,
        char_literals: false,
        lean_raw_strings: false,
        protected: &[],
    };
    let slashes = Rules {
        slash_line: true,
        block: ("/*", "*/"),
        nested: false,
        ..base
    };
    match syntax {
        SourceSyntax::Lean => Rules {
            dash_line: true,
            block: ("/-", "-/"),
            char_literals: true,
            lean_raw_strings: true,
            ..base
        },
        SourceSyntax::Agda => Rules {
            dash_line: true,
            block: ("{-", "-}"),
            pragmas: &[("{-#", "#-}")],
            char_literals: true,
            ..base
        },
        SourceSyntax::Idris2 => Rules {
            dash_line: true,
            block: ("{-", "-}"),
            char_literals: true,
            ..base
        },
        SourceSyntax::Coq => Rules {
            escape: Escape::Doubled,
            strings_in_comments: true,
            ..base
        },
        SourceSyntax::Isabelle => Rules {
            nested: false,
            string_quotes: &['"', '`'],
            protected: ISABELLE_PROTECTED,
            ..base
        },
        SourceSyntax::Hol4 => Rules {
            protected: HOL4_PROTECTED,
            ..base
        },
        SourceSyntax::FStar => Rules {
            slash_line: true,
            nested: false,
            char_literals: true,
            ..base
        },
        SourceSyntax::Dafny => Rules {
            nested: true,
            verbatim_strings: true,
            char_literals: true,
            ..slashes
        },
        SourceSyntax::Boogie => Rules {
            nested: true,
            ..slashes
        },
        SourceSyntax::Viper => slashes,
        SourceSyntax::LiquidHaskell => Rules {
            dash_line: true,
            block: ("{-", "-}"),
            nested: false,
            pragmas: &[("{-@", "@-}"), ("{-#", "#-}")],
            char_literals: true,
            ..base
        },
        SourceSyntax::Why3 => Rules {
            not_comments: &["(*)"],
            ..base
        },
        SourceSyntax::Acsl => Rules {
            pragmas: &[("/*@", "*/")],
            not_comments: &["//@"],
            char_literals: true,
            ..slashes
        },
    }
}

/// Characters that make up Haskell-style operator symbols.
fn is_symbol(c: char) -> bool {
    "!#$%&*+./<=>?@\\^|~:".contains(c)
}

/// Characters that can end a name (so a quote or dash after them is part
/// of the name, not a literal or a comment).
fn is_name_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\'' || c == '.'
}

struct Lexer<'a> {
    chars: Vec<char>,
    out: String,
    i: usize,
    rules: &'a Rules,
}

impl Lexer<'_> {
    fn at(&self, s: &str) -> bool {
        (self.i..)
            .zip(s.chars())
            .all(|(j, c)| self.chars.get(j) == Some(&c))
    }

    fn at_any(&self, ss: &[&str]) -> Option<usize> {
        ss.iter().find(|s| self.at(s)).map(|s| s.chars().count())
    }

    /// Copy `n` characters as code.
    fn keep(&mut self, n: usize) {
        for _ in 0..n {
            if let Some(&c) = self.chars.get(self.i) {
                self.out.push(c);
                self.i += 1;
            }
        }
    }

    /// Blank `n` characters as comment, keeping line breaks.
    fn blank(&mut self, n: usize) {
        for _ in 0..n {
            if let Some(&c) = self.chars.get(self.i) {
                self.out.push(if c == '\n' { '\n' } else { ' ' });
                self.i += 1;
            }
        }
    }

    fn prev(&self) -> Option<char> {
        self.i
            .checked_sub(1)
            .and_then(|j| self.chars.get(j).copied())
    }

    /// A string literal starting at `self.i` with `quote`. Copied as code,
    /// or blanked when `blank` (a string inside a comment).
    fn string(&mut self, quote: char, escape: Escape, blank: bool) {
        let emit = |lx: &mut Self, n: usize| if blank { lx.blank(n) } else { lx.keep(n) };
        emit(self, 1);
        while let Some(&c) = self.chars.get(self.i) {
            if escape == Escape::Backslash && c == '\\' {
                emit(self, 2);
            } else if c == quote {
                if escape == Escape::Doubled && self.chars.get(self.i + 1) == Some(&quote) {
                    emit(self, 2);
                } else {
                    emit(self, 1);
                    return;
                }
            } else {
                emit(self, 1);
            }
        }
    }

    /// A Lean raw string `r"…"` or `r#"…"#` at `self.i`, if there is one.
    fn lean_raw_string(&mut self) -> bool {
        if self.chars.get(self.i) != Some(&'r') || self.prev().is_some_and(is_name_char) {
            return false;
        }
        let mut j = self.i + 1;
        let mut hashes = 0;
        while self.chars.get(j) == Some(&'#') {
            hashes += 1;
            j += 1;
        }
        if self.chars.get(j) != Some(&'"') {
            return false;
        }
        self.keep(j + 1 - self.i);
        while self.i < self.chars.len() {
            if self.chars[self.i] == '"'
                && (1..=hashes).all(|k| self.chars.get(self.i + k) == Some(&'#'))
            {
                self.keep(1 + hashes);
                return true;
            }
            self.keep(1);
        }
        true
    }

    /// The length of a character literal at `self.i`, if there is one.
    fn char_literal_len(&self) -> Option<usize> {
        if self.chars.get(self.i) != Some(&'\'') || self.prev().is_some_and(is_name_char) {
            return None;
        }
        match self.chars.get(self.i + 1) {
            Some('\\') => (self.i + 3..(self.i + 14).min(self.chars.len()))
                .find(|&j| self.chars[j] == '\'')
                .map(|j| j + 1 - self.i),
            Some(_) if self.chars.get(self.i + 2) == Some(&'\'') => Some(3),
            _ => None,
        }
    }

    /// `--` starts a line comment here.
    fn at_dash_comment(&self) -> bool {
        if !self.at("--") || self.prev().is_some_and(|c| is_name_char(c) || is_symbol(c)) {
            return false;
        }
        let mut j = self.i;
        while self.chars.get(j) == Some(&'-') {
            j += 1;
        }
        !self.chars.get(j).is_some_and(|&c| is_symbol(c))
    }

    fn line_comment(&mut self) {
        while let Some(&c) = self.chars.get(self.i) {
            if c == '\n' {
                return;
            }
            self.blank(1);
        }
    }

    fn block_comment(&mut self) {
        let (open, close) = self.rules.block;
        let (open_n, close_n) = (open.chars().count(), close.chars().count());
        self.blank(open_n);
        let mut depth = 1usize;
        while self.i < self.chars.len() {
            if self.rules.strings_in_comments {
                if let Some(&q) = self.chars.get(self.i) {
                    if self.rules.string_quotes.contains(&q) {
                        self.string(q, self.rules.escape, true);
                        continue;
                    }
                }
            }
            if self.at(close) {
                self.blank(close_n);
                depth -= 1;
                if depth == 0 {
                    return;
                }
            } else if self.rules.nested && self.at(open) {
                self.blank(open_n);
                depth += 1;
            } else {
                self.blank(1);
            }
        }
    }

    /// Copy a region up to and including its closer, as code.
    fn copy_until(&mut self, opens: &[&str], closes: &[&str], nested: bool, open_n: usize) {
        self.keep(open_n);
        let mut depth = 1usize;
        while self.i < self.chars.len() {
            if let Some(n) = self.at_any(closes) {
                self.keep(n);
                depth -= 1;
                if depth == 0 {
                    return;
                }
            } else if let Some(n) = nested.then(|| self.at_any(opens)).flatten() {
                self.keep(n);
                depth += 1;
            } else {
                self.keep(1);
            }
        }
    }

    fn run(mut self) -> String {
        let r = self.rules;
        while self.i < self.chars.len() {
            if let Some((open, close)) = r.pragmas.iter().find(|(open, _)| self.at(open)) {
                self.copy_until(&[*open], &[*close], false, open.chars().count());
                continue;
            }
            if let Some(n) = self.at_any(r.not_comments) {
                self.keep(n);
                continue;
            }
            if r.verbatim_strings && self.at("@\"") {
                self.keep(1);
                self.string('"', Escape::Doubled, false);
                continue;
            }
            if self.at(r.block.0) {
                self.block_comment();
                continue;
            }
            if let Some((p, n)) = r
                .protected
                .iter()
                .find_map(|p| self.at_any(p.opens).map(|n| (p, n)))
            {
                self.copy_until(p.opens, p.closes, p.nested, n);
                continue;
            }
            if r.dash_line && self.at_dash_comment() {
                self.line_comment();
                continue;
            }
            if r.slash_line && self.at("//") {
                self.line_comment();
                continue;
            }
            if r.lean_raw_strings && self.lean_raw_string() {
                continue;
            }
            if r.char_literals {
                if let Some(n) = self.char_literal_len() {
                    self.keep(n);
                    continue;
                }
            }
            let c = self.chars[self.i];
            if r.string_quotes.contains(&c) {
                self.string(c, r.escape, false);
                continue;
            }
            self.keep(1);
        }
        self.out
    }
}

/// Blank out every comment in `src` for `syntax`; see the module docs for
/// the contract.
pub fn strip_comments(syntax: SourceSyntax, src: &str) -> String {
    let rules = rules(syntax);
    Lexer {
        chars: src.chars().collect(),
        out: String::with_capacity(src.len()),
        i: 0,
        rules: &rules,
    }
    .run()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(syntax: SourceSyntax, src: &str) -> String {
        let out = strip_comments(syntax, src);
        assert_eq!(
            out.lines().count(),
            src.lines().count(),
            "{src:?} -> {out:?}"
        );
        out
    }

    #[test]
    fn code_after_a_leading_comment_is_kept() {
        assert!(s(SourceSyntax::Coq, "(* x *) Admitted.").contains("Admitted."));
        assert!(s(SourceSyntax::Lean, "/- x -/ sorry").contains("sorry"));
        assert!(s(SourceSyntax::Agda, "{- x -} postulate").contains("postulate"));
        assert!(s(SourceSyntax::Idris2, "{- x -} believe_me").contains("believe_me"));
        assert!(s(SourceSyntax::Isabelle, "(* x *) sorry").contains("sorry"));
        assert!(s(SourceSyntax::Hol4, "(* x *) mk_thm").contains("mk_thm"));
        assert!(s(SourceSyntax::FStar, "(* x *) admit ()").contains("admit"));
    }

    #[test]
    fn comment_text_is_blanked() {
        assert!(!s(SourceSyntax::Coq, "(* Admitted *) Qed.").contains("Admitted"));
        assert!(!s(SourceSyntax::Lean, "theorem t : True := trivial -- sorry").contains("sorry"));
        assert!(!s(SourceSyntax::Lean, "/- a\n sorry\n -/ x").contains("sorry"));
        assert!(!s(SourceSyntax::Agda, "-- postulate").contains("postulate"));
        assert!(!s(SourceSyntax::FStar, "// admit").contains("admit"));
        // Tokens either side of a comment are not joined.
        assert!(!s(SourceSyntax::Coq, "Adm(**)itted").contains("Admitted"));
    }

    #[test]
    fn nesting() {
        // Coq nests: `x` is still comment, `Admitted` is code.
        let out = s(SourceSyntax::Coq, "(* a (* b *) x *) Admitted.");
        assert!(!out.contains('x') && out.contains("Admitted"));
        // Isabelle ends at the first closer, which exposes more, never less.
        let out = s(SourceSyntax::Isabelle, "(* a (* b *) sorry *)");
        assert!(out.contains("sorry"));
    }

    #[test]
    fn an_opener_in_a_string_starts_no_comment() {
        let out = s(SourceSyntax::Coq, "Definition s := \"(*\". Admitted. (* *)");
        assert!(out.contains("Admitted."), "{out}");
        let out = s(SourceSyntax::Coq, "Definition s := \"a\"\"(*\". Admitted.");
        assert!(out.contains("Admitted."), "{out}");
        let out = s(
            SourceSyntax::Lean,
            "def s := \"/-\"\ntheorem t : False := sorry\n-- -/",
        );
        assert!(out.contains("sorry"), "{out}");
        let out = s(
            SourceSyntax::Lean,
            "def s := r#\"/-\"#\ntheorem t : False := sorry",
        );
        assert!(out.contains("sorry"), "{out}");
        // A character literal of a quote does not start a string.
        let out = s(
            SourceSyntax::Lean,
            "def c := '\"'\n/- x -/ theorem t : False := sorry",
        );
        assert!(out.contains("sorry"), "{out}");
    }

    #[test]
    fn coq_strings_inside_comments() {
        // `coqc` lexes strings in comments: the `*)` inside the string does
        // not close the comment, the last one does.
        let out = s(SourceSyntax::Coq, "(* \" *) \" *) Admitted.");
        assert!(out.contains("Admitted."), "{out}");
        assert!(!out.contains('"'), "{out}");
    }

    #[test]
    fn agda_pragmas_are_code() {
        let out = s(SourceSyntax::Agda, "{-# OPTIONS --type-in-type #-}");
        assert!(out.contains("OPTIONS --type-in-type"), "{out}");
    }

    #[test]
    fn dashes_inside_names_and_operators_are_code() {
        assert!(s(SourceSyntax::Agda, "x--y postulate").contains("postulate"));
        assert!(s(SourceSyntax::Idris2, "f --> believe_me").contains("believe_me"));
    }

    #[test]
    fn isabelle_cartouches_and_hol_quotations_are_code() {
        let out = s(
            SourceSyntax::Isabelle,
            "text \u{2039}(*\u{203a} lemma l: False sorry text \u{2039}*)\u{203a}",
        );
        assert!(out.contains("sorry"), "{out}");
        let out = s(
            SourceSyntax::Isabelle,
            "text \\<open>(*\\<close> sorry (* *)",
        );
        assert!(out.contains("sorry"), "{out}");
        let out = s(SourceSyntax::Isabelle, "text {* (* *} sorry text {* *) *}");
        assert!(out.contains("sorry"), "{out}");
        let out = s(
            SourceSyntax::Hol4,
            "val t = `(*` ; val th = mk_thm ([], F) (* *)",
        );
        assert!(out.contains("mk_thm"), "{out}");
    }

    #[test]
    fn line_numbers_are_kept() {
        let src = "(* a\nb\nc *) Admitted.\nQed.";
        let out = s(SourceSyntax::Coq, src);
        assert_eq!(out.lines().nth(2).map(str::trim), Some("Admitted."));
    }
}
