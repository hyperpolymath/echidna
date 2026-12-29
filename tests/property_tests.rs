// SPDX-License-Identifier: MPL-2.0
//! Property tests: what must hold for every input, tried on a thousand
//! generated inputs for each property.
//!
//! `proptest` shrinks a failure to its smallest form and keeps its seed in
//! `property_tests.proptest-regressions`, which is committed.

/// Every prover's parser reads text that echidna did not write. Whatever the
/// text is, the parser returns a proof state or an error: a panic would lose
/// the request, and a stack overflow would end the process.
#[cfg(test)]
mod untrusted_text {
    use echidna::nesting::MAX_NESTING;
    use echidna::provers::{ProverBackend, ProverConfig, ProverFactory, ProverKind};
    use proptest::prelude::*;
    use proptest::sample::{select, Index};
    use proptest::test_runner::TestRunner;
    use std::path::Path;
    use strum::IntoEnumIterator;

    /// Words that make the parsers leave their first branch, and characters
    /// that take two, three and four bytes.
    const WORDS: &str = "( ) [ ] { } < > : :: := ; ;; . , | || & ~ ! ? @ # $ % ^ * + - = == => -> \
        <- <-> \\ / /\\ \\/ _ ' \" ` (* *) /* */ // -- {- -} $( $) $a $p $e $f $c $v $. $= ${ $} \
        \u{e9} \u{df} \u{2200} \u{2203} \u{3bb} \u{2192} \u{1d53d} \u{0} \n \t \r\n 0 1 -1 \
        99999999999999999999999 x y f theorem lemma Theorem Proof. Qed. axiom def fun forall \
        exists assert check-sat declare-fun define-fun set-logic let in goal prove new_definition \
        environ for being holds take thus hence per cases suppose end definition scheme THEORY \
        BEGIN END THEOREM FORALL LAMBDA IF THEN defthm lambda data where module import postulate \
        Admitted. p cnf d c fof( tff( thf( cnf( include( axiom, conjecture, requires ensures \
        invariant ctl query begin proof qed by simp apply val type prop MODULE VAR INIT TRANS";

    /// Real proof files, one directory of `proofs/` for each.
    const FILES: [(&str, ProverKind); 14] = [
        ("acl2", ProverKind::ACL2),
        ("agda", ProverKind::Agda),
        ("coq", ProverKind::Coq),
        ("cvc5", ProverKind::CVC5),
        ("fstar", ProverKind::FStar),
        ("hol4", ProverKind::HOL4),
        ("hol_light", ProverKind::HOLLight),
        ("isabelle", ProverKind::Isabelle),
        ("lean", ProverKind::Lean),
        ("metamath", ProverKind::Metamath),
        ("mizar", ProverKind::Mizar),
        ("pvs", ProverKind::PVS),
        ("tptp", ProverKind::Vampire),
        ("z3", ProverKind::Z3),
    ];

    /// `proofs/` has no TypedWasm program.
    const TWASM: &str = "region Player { hp: i32; linear pos: ref(Vec); nullable tag: ?i64; }[4]\n\
        module game export region Player\nregion.get Player[1] .hp\n\
        region.set Player[2] .hp, 7\neffect Player { read; write; }\n\
        linear.acquire Player\nlinear.release Player\n";

    /// `WORDS`, and as often one of the short strings in the parser's own
    /// source, which are the words it looks for.
    fn words(kind: ProverKind) -> impl Strategy<Value = String> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let name = format!("{kind:?}").to_lowercase();
        let mut sources: Vec<_> = std::fs::read_dir(root.join("src/rust/provers"))
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| {
                let stem = path.file_stem().unwrap().to_string_lossy();
                stem.replace('_', "") == name
            })
            .collect();
        if kind == ProverKind::TypedWasm {
            sources.push(root.join("crates/typed_wasm/src/lib.rs"));
        }
        if sources.is_empty() {
            sources.push(root.join("src/rust/provers/hp_ecosystem.rs"));
        }
        let literal = regex::Regex::new(r#""((?:[^"\\]|\\.)*)""#).unwrap();
        let mut own: Vec<String> = Vec::new();
        for path in sources {
            let source = std::fs::read_to_string(path).unwrap();
            let code = source.split("mod tests {").next().unwrap();
            own.extend(
                literal
                    .captures_iter(code)
                    .map(|c| {
                        c[1].replace("\\n", "\n")
                            .replace("\\\"", "\"")
                            .replace("\\\\", "\\")
                    })
                    .filter(|word| !word.is_empty() && word.split(' ').count() <= 4),
            );
        }
        let mut common: Vec<_> = WORDS.split(' ').filter(|w| !w.is_empty()).collect();
        common.extend([" ", "\n"]);
        let common = select(common).prop_map(str::to_string);
        prop_oneof![common, select(own)]
    }

    fn soup(kind: ProverKind) -> impl Strategy<Value = String> {
        let gap = select(vec!["", " ", " ", "\n"]);
        let words = proptest::collection::vec((words(kind), gap), 0..40)
            .prop_map(|v| v.into_iter().map(|(w, gap)| w + gap).collect());
        prop_oneof![3 => words, 1 => any::<String>()]
    }

    /// A real file with a few places damaged.
    fn damaged(kind: ProverKind, files: Vec<String>) -> impl Strategy<Value = String> {
        let edit = (any::<Index>(), any::<Index>(), words(kind), 0..5u8);
        let edits = proptest::collection::vec(edit, 1..8);
        (select(files), edits).prop_map(|(text, edits)| {
            let mut text: Vec<char> = text.chars().collect();
            for (at, len, word, kind) in edits {
                let at = at.index(text.len() + 1);
                let end = (at + len.index(60)).min(text.len());
                match kind {
                    0 => drop(text.splice(at..at, word.chars())),
                    1 => drop(text.splice(at..end, word.chars())),
                    2 => {
                        let copy = text[at..end].to_vec();
                        drop(text.splice(at..at, copy));
                    },
                    3 if end > at => text.swap(at, end - 1),
                    _ => text.truncate(at.max(1)),
                }
            }
            text.into_iter().collect()
        })
    }

    fn backend(kind: ProverKind) -> Box<dyn ProverBackend> {
        ProverFactory::create(kind, ProverConfig::default()).unwrap()
    }

    fn block_on<T>(work: impl std::future::Future<Output = T>) -> T {
        thread_local! {
            static RUNTIME: tokio::runtime::Runtime =
                tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
        }
        RUNTIME.with(|runtime| runtime.block_on(work))
    }

    fn parse(backend: &dyn ProverBackend, text: &str) -> anyhow::Result<echidna::core::ProofState> {
        block_on(backend.parse_string(text))
    }

    fn runner() -> TestRunner {
        TestRunner::new(ProptestConfig {
            source_file: Some(file!()),
            ..ProptestConfig::with_cases(1000)
        })
    }

    #[test]
    fn no_parser_panics_on_any_text() {
        for kind in ProverKind::iter() {
            let backend = backend(kind);
            runner()
                .run(&soup(kind), |text| {
                    let _ = parse(&*backend, &text);
                    Ok(())
                })
                .unwrap_or_else(|failure| panic!("{kind:?}: {failure}"));
        }
    }

    #[test]
    fn no_parser_panics_on_a_damaged_proof_file() {
        let mut files = vec![(ProverKind::TypedWasm, vec![TWASM.to_string()])];
        for (dir, kind) in FILES {
            let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("proofs")
                .join(dir);
            let texts: Vec<String> = std::fs::read_dir(&dir)
                .unwrap()
                .filter_map(|entry| std::fs::read_to_string(entry.unwrap().path()).ok())
                .collect();
            assert!(!texts.is_empty(), "no files in {dir:?}");
            files.push((kind, texts));
        }
        for (kind, texts) in files {
            let backend = backend(kind);
            assert!(texts.iter().any(|text| parse(&*backend, text).is_ok()));
            runner()
                .run(&damaged(kind, texts), |text| {
                    let _ = parse(&*backend, &text);
                    Ok(())
                })
                .unwrap_or_else(|failure| panic!("{kind:?}: {failure}"));
        }
    }

    /// The ways a text grows a tall tree: brackets, prefix operators, and
    /// chains that recurse in no parser but are as tall when they are dropped.
    fn towers(n: usize) -> Vec<String> {
        let up = |open: &str, close: &str| (open.repeat(n), close.repeat(n));
        let ((l, r), (f, fr), (nl, nr), (tl, tr)) = (
            up("(", ")"),
            up("(f ", ")"),
            up("(not ", ")"),
            up("[x -> ", "]"),
        );
        let row = |link: &str| link.repeat(n);
        let pvs = |goal: String| format!("t: THEORY BEGIN\n a: THEOREM {goal}\nEND t\n");
        let hol4 = |goal: String| format!("Theorem t:\n  {goal}\nProof\n simp[]\nQED\n");
        let coq = |goal: String| format!("Theorem t : {goal}.\nProof. auto. Qed.\n");
        let lean = |goal: String| format!("theorem t : {goal} := by simp\n");
        let sig = |ty: String| format!("t : {ty}\nt = r\n");
        let miz = |goal: String| format!("environ\nbegin\ntheorem T: {goal};\n");
        vec![
            format!("{l}x{r}"),
            format!("(assert {nl}x{nr})\n(check-sat)\n"),
            format!("(assert (forall ({}) x))\n(check-sat)\n", row("(x Int) ")),
            format!("(assert (let ({}) x))\n(check-sat)\n", row("(x y) ")),
            format!("(defthm t {f}x{fr})\n"),
            format!("(defthm t (lambda ({}) x))\n", row("x ")),
            format!("(defthm t {}x)\n", row("'")),
            pvs(format!("{l}x{r}")),
            pvs(format!("{}x", row("NOT "))),
            pvs(format!("{}x", row("FORALL (x:int): "))),
            pvs(format!("x{}", row(" AND x"))),
            pvs(format!("x{}", row(" + x"))),
            pvs(format!("{}x{r}", row("x = -("))),
            format!("t: THEORY BEGIN\n x: VAR {tl}x{tr}\nEND t\n"),
            hol4(format!("{l}x{r}")),
            hol4(format!("x{}", row(" /\\ x"))),
            hol4(format!("x{}", row(" x"))),
            coq(format!("{l}x{r}")),
            coq(format!("{}x", row("forall x, "))),
            coq(format!("x{}", row(" -> x"))),
            coq(format!("{}x", row("~"))),
            lean(format!("{l}x{r}")),
            lean(format!("x{}", row(" \u{2192} x"))),
            lean(format!("x{}", row(" x"))),
            sig(format!("x{}", row(" -> x"))),
            sig(format!("x{}", row(" \u{2192} x"))),
            sig(format!("x{}", row(" x"))),
            miz(format!("{}x = x", row("for x holds "))),
            miz(format!("x{}", row(" + x"))),
            miz(format!("{}x{r}", row("f("))),
            format!("fof(a, axiom, {}x{r}).\n", row("~(")),
            format!("region r {{ f: {}i32; }}\n", row("?")),
            format!("{}x{}", row("(* "), row(" *)")),
            format!("$c x $. t $p x{} $= x $.\n", row(" x")),
        ]
    }

    /// What reads a parsed state later: printing, serialising, writing it for
    /// its own prover and for the exchange formats, and dropping it.
    fn use_state(backend: &dyn ProverBackend, state: echidna::core::ProofState) {
        use echidna::exchange::{dedukti::DeduktiExporter, opentheory::OpenTheoryExporter};
        assert!(serde_json::to_string(&state).is_ok());
        for goal in &state.goals {
            assert!(!goal.target.to_string().is_empty());
        }
        let _ = format!("{state:?}");
        let _ = block_on(backend.export(&state));
        let _ = OpenTheoryExporter::export(&state);
        let module = DeduktiExporter::export(&state).unwrap();
        let _ = DeduktiExporter::import(&module);
    }

    #[test]
    fn a_tower_is_used_whole_or_refused_and_never_overflows() {
        let mut refused = std::collections::BTreeSet::new();
        for kind in ProverKind::iter() {
            let backend = backend(kind);
            // One link of a tower is up to three levels of the tree.
            for levels in [
                MAX_NESTING / 3,
                MAX_NESTING - 10,
                5 * MAX_NESTING,
                40 * MAX_NESTING,
            ] {
                for text in towers(levels) {
                    match parse(&*backend, &text) {
                        Ok(state) => use_state(&*backend, state),
                        Err(error) if format!("{error:#}").contains("levels deep") => {
                            assert!(levels > MAX_NESTING / 3, "{kind:?} refused {levels} levels");
                            refused.insert(format!("{kind:?}"));
                        },
                        Err(_) => {},
                    }
                }
            }
        }
        // The recursive parsers, each met by at least one tower.
        for kind in [
            "ACL2", "Agda", "CVC5", "Coq", "Idris2", "Mizar", "PVS", "Z3",
        ] {
            assert!(
                refused.contains(kind),
                "no tower reached {kind}: {refused:?}"
            );
        }
    }

    /// Only height counts: a wide formula of many operators is shallow.
    #[test]
    fn a_wide_formula_is_read() {
        let product = ["x"; 20].join(" * ");
        let sum = vec![product; 20].join(" + ");
        let equations = vec!["(x + y) * z = x * z + y * z"; 200].join(" AND ");
        for goal in [sum, equations] {
            let text = format!("t: THEORY BEGIN\n a: THEOREM {goal}\nEND t\n");
            let state = parse(&*backend(ProverKind::PVS), &text).unwrap();
            assert!(state.goals.len() + state.context.theorems.len() > 0);
        }
    }

    /// Inputs that crashed a parser, or that it never finished, by shrinking
    /// what the properties above found.
    #[test]
    fn inputs_that_once_broke_a_parser_are_read() {
        let statement = |kind, text| {
            let state = parse(&*backend(kind), text).unwrap();
            let theorem = state
                .context
                .theorems
                .first()
                .map(|t| t.statement.to_string());
            theorem.or(state.goals.first().map(|g| g.target.to_string()))
        };
        // Bytes were read as characters, and characters counted as bytes.
        assert_eq!(statement(ProverKind::HOLLight, "\u{e9}"), None);
        let coq = "Theorem t : \u{e9} -> b.\nProof. auto. Qed.\n";
        assert_eq!(
            statement(ProverKind::Coq, coq).unwrap(),
            "(\u{3a0} _: \u{e9}. b)"
        );
        assert!(parse(
            &*backend(ProverKind::Mizar),
            "environ\nbegin\ntheorem \u{e9}\u{e9} = x;"
        )
        .is_ok());
        // A name that starts with `end` ended the theory for one check and not
        // for the other, and the parser went round for ever.
        let pvs = "t: THEORY BEGIN\n endpoint: int\n a: THEOREM x=>y\nEND t\n";
        assert!(statement(ProverKind::PVS, pvs).unwrap().contains("IMPLIES"));
        // Two assertions on one line were one goal, cut in the wrong places.
        let smt = "(assert (> x 0)) (assert (< x 9))\n(check-sat)\n";
        let goal = statement(ProverKind::CVC5, smt).unwrap();
        assert_eq!(goal, "(and (> x 0) (< x 9))");
        // A bracket that is never closed.
        for (kind, text) in [
            (ProverKind::Lean, "theorem t ("),
            (ProverKind::CVC5, "(assert (\u{e9}"),
        ] {
            let _ = parse(&*backend(kind), text);
        }
    }
}

/// Several provers' answers become one verdict. It may not depend on which of
/// them answered first, nor claim more than they said.
#[cfg(test)]
mod verdicts {
    use echidna::provers::outcome::ProverOutcome;
    use echidna::provers::ProverKind;
    use echidna::verification::result_arbiter::{ArbitrationPolicy, ProverAttempt, ResultArbiter};
    use proptest::prelude::*;

    const PROVERS: [ProverKind; 6] = [
        ProverKind::Z3,
        ProverKind::CVC5,
        ProverKind::Coq,
        ProverKind::Lean,
        ProverKind::Vampire,
        ProverKind::Metamath,
    ];

    fn outcome() -> impl Strategy<Value = ProverOutcome> {
        let elapsed_ms = 5;
        prop_oneof![
            4 => Just(ProverOutcome::Proved { elapsed_ms }),
            2 => Just(ProverOutcome::NoProofFound { elapsed_ms, reason: None }),
            1 => Just(ProverOutcome::Timeout { limit_secs: 1 }),
            1 => Just(ProverOutcome::InvalidInput { reason: "syntax".into(), location: None }),
            1 => Just(ProverOutcome::InconsistentPremises { detail: None }),
            1 => Just(ProverOutcome::SystemError { detail: "gone".into() }),
        ]
    }

    /// Up to six provers, each with one answer, and the same in another order.
    fn attempts() -> impl Strategy<Value = (Vec<ProverAttempt>, Vec<ProverAttempt>)> {
        proptest::collection::vec((outcome(), 0u64..900), 0..=PROVERS.len()).prop_flat_map(|v| {
            let attempts: Vec<_> = PROVERS
                .into_iter()
                .zip(v)
                .map(|(prover, (outcome, ms))| ProverAttempt::new(prover, outcome, ms))
                .collect();
            (Just(attempts.clone()), Just(attempts).prop_shuffle())
        })
    }

    fn policy() -> impl Strategy<Value = ArbitrationPolicy> {
        prop_oneof![
            Just(ArbitrationPolicy::Portfolio),
            (0.0f64..=1.0).prop_map(|prior_p_true| ArbitrationPolicy::Bayesian { prior_p_true }),
            Just(ArbitrationPolicy::DempsterShafer),
        ]
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1000))]

        #[test]
        fn the_order_of_the_answers_changes_nothing(
            (attempts, shuffled) in attempts(), policy in policy()
        ) {
            let arbiter = ResultArbiter::new(policy, 1000);
            let (a, b) = (arbiter.arbitrate(&attempts), arbiter.arbitrate(&shuffled));
            prop_assert_eq!(a.verified, b.verified);
            prop_assert_eq!(a.verdict, b.verdict);
            prop_assert_eq!(a.needs_review, b.needs_review);
            prop_assert_eq!(a.level, b.level);
            prop_assert!((a.conflict - b.conflict).abs() < 1e-9);
        }

        #[test]
        fn proved_means_a_prover_proved_it_and_none_refuted_it(
            (attempts, _) in attempts(), policy in policy()
        ) {
            let verdict = ResultArbiter::new(policy, 1000).arbitrate(&attempts);
            let said = |proved: bool| attempts.iter().any(|a| match a.outcome {
                ProverOutcome::Proved { .. } => proved,
                ProverOutcome::NoProofFound { .. } => !proved,
                _ => false,
            });
            if verdict.verified == Some(true) {
                prop_assert!(said(true) && !said(false));
            }
            if verdict.verified == Some(false) {
                prop_assert!(said(false) && !said(true));
            }
        }
    }
}

/// The exchange formats: what is written is read back as the same problem.
#[cfg(test)]
mod exchange {
    use echidna::exchange::{lambdapi::LambdapiExchange, smtlib::SmtLibExchange};
    use echidna::exchange::{smtcoq::SmtCoqExchange, tptp::TptpExchange};
    use proptest::prelude::*;

    fn text(words: &'static [&'static str]) -> impl Strategy<Value = String> {
        let word = proptest::sample::select(words);
        let words = proptest::collection::vec((word, prop_oneof![Just(""), Just(" ")]), 0..30)
            .prop_map(|v| v.iter().flat_map(|(w, gap)| [*w, *gap]).collect());
        prop_oneof![9 => words, 1 => any::<String>()]
    }

    fn smtlib() -> impl Strategy<Value = String> {
        text(&[
            "(",
            "(",
            ")",
            ")",
            "(assert ",
            "(declare-fun ",
            "(define-fun ",
            "(declare-sort ",
            "(set-logic ",
            "(set-info :status ",
            "(push ",
            "(check-sat)\n",
            "(exit)",
            "()",
            "x",
            "\"a ; (\"",
            "|a ; (|",
            "; note\n",
            "\n",
            "Int",
            "2",
            "\u{e9}",
        ])
    }

    fn certificate() -> impl Strategy<Value = String> {
        text(&[
            "(step t1 ",
            "(step ",
            "(assume h1 ",
            "(cl ",
            ":rule ",
            ":premises ",
            ":args ",
            "(",
            ")",
            ")\n",
            "\n",
            "h1 ",
            "p ",
            "d 1 0\n",
            "-1 2 0\n",
            "[x] ",
            " --> ",
            "def ",
            " := ",
            ".\n",
            "#REQUIRE ",
            "\u{e9}",
        ])
    }

    fn tptp() -> impl Strategy<Value = String> {
        text(&[
            "fof(",
            "cnf(",
            "fof(a, axiom, ",
            "fof(g, conjecture, ",
            "include('A.ax').\n",
            ").\n",
            ").\n",
            ")",
            "(",
            "[X] : ",
            "p",
            "'a, b). %'",
            "\"q.\"",
            ",",
            " & ",
            "% note\n",
            "/* fof(z, axiom, z). */",
            "\n",
            ", file('A.ax', a)",
            "3.14",
            "\u{e9}",
        ])
    }

    fn lambdapi() -> impl Strategy<Value = String> {
        text(&[
            "require open ",
            "require ",
            "open ",
            "symbol ",
            "constant symbol ",
            "opaque symbol ",
            "rule ",
            " : ",
            " \u{2254} ",
            " \u{21aa} ",
            ";\n",
            ";\n",
            "x",
            "N",
            "(",
            ")",
            "// note\n",
            "/* a; */",
            "\u{e9}",
        ])
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(4000))]

        #[test]
        fn smtlib_survives_a_round_trip(text in smtlib()) {
            if let Ok(script) = SmtLibExchange::parse(&text) {
                if let Ok(written) = SmtLibExchange::emit(&script) {
                    prop_assert_eq!(SmtLibExchange::parse(&written).unwrap(), script, "{}", written);
                }
            }
        }

        #[test]
        fn tptp_survives_a_round_trip(text in tptp()) {
            if let Ok(problem) = TptpExchange::import_problem(&text) {
                if let Ok(written) = TptpExchange::export_problem(&problem) {
                    prop_assert_eq!(
                        TptpExchange::import_problem(&written).unwrap(), problem, "{}", written
                    );
                }
            }
        }

        #[test]
        fn lambdapi_survives_a_round_trip(text in lambdapi()) {
            if let Ok(mut module) = LambdapiExchange::import(&text) {
                let written = LambdapiExchange::export(&module).unwrap();
                let mut read = LambdapiExchange::import(&written).unwrap();
                // Every `require` is written before any `open`, and one of each.
                for names in [&mut module.requires, &mut module.opens, &mut read.requires, &mut read.opens] {
                    names.sort();
                    names.dedup();
                }
                prop_assert_eq!(read, module, "{}", written);
            }
        }

        #[test]
        fn proof_certificates_are_read_or_refused(text in certificate()) {
            let _ = SmtCoqExchange::parse_alethe_proof(&text);
            let _ = SmtCoqExchange::parse_lfsc_proof(&text);
            let _ = SmtCoqExchange::parse_drat_unsat(&text);
            let _ = LambdapiExchange::translate_from_dedukti(&text);
            let _ = LambdapiExchange::translate_to_dedukti(&text);
        }
    }
}

/// Trust-hardening property tests that exercise the actual verification modules
#[cfg(test)]
mod trust_hardening_property_tests {
    use proptest::prelude::*;

    use echidna::core::Term;
    use echidna::provers::ProverKind;
    use echidna::verification::axiom_tracker::{AxiomTracker, DangerLevel};
    use echidna::verification::confidence::{compute_trust_level, TrustFactors, TrustLevel};
    use echidna::verification::mutation::{MutationKind, MutationResult, MutationTester};
    use echidna::verification::pareto::{ParetoFrontier, ProofCandidate, ProofObjective};

    // ===== Confidence Scoring Properties =====

    // Property: Trust level is monotonically non-decreasing with more confirming provers
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1000))]

        #[test]
        fn trust_level_monotonic_with_provers(confirming in 1u32..10) {
            let factors_low = TrustFactors {
                prover: ProverKind::Lean,
                confirming_provers: 1,
                small_kernel_confirmations: 0,
                has_certificate: true,
                certificate_verified: true,
                worst_axiom_danger: DangerLevel::Safe,
                solver_integrity_ok: true,
                portfolio_confidence: None,
            };

            let factors_high = TrustFactors {
                prover: ProverKind::Lean,
                confirming_provers: confirming.max(2),
                small_kernel_confirmations: 0,
                has_certificate: true,
                certificate_verified: true,
                worst_axiom_danger: DangerLevel::Safe,
                solver_integrity_ok: true,
                portfolio_confidence: None,
            };

            let level_low = compute_trust_level(&factors_low);
            let level_high = compute_trust_level(&factors_high);

            prop_assert!(level_high >= level_low,
                "More provers should not decrease trust: {:?} vs {:?}", level_low, level_high);
        }
    }

    // Property: Dangerous axioms always cap trust at Level 1
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1000))]

        #[test]
        fn dangerous_axioms_always_level1(
            confirming in 1u32..10,
            has_cert in proptest::bool::ANY,
            cert_verified in proptest::bool::ANY,
        ) {
            let factors = TrustFactors {
                prover: ProverKind::Lean,
                confirming_provers: confirming,
                small_kernel_confirmations: 0,
                has_certificate: has_cert,
                certificate_verified: cert_verified,
                worst_axiom_danger: DangerLevel::Reject,
                solver_integrity_ok: true,
                portfolio_confidence: None,
            };

            let level = compute_trust_level(&factors);
            prop_assert_eq!(level, TrustLevel::Level1,
                "Reject-level axioms must always yield Level 1");
        }
    }

    // Property: Failed integrity check always caps at Level 1
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1000))]

        #[test]
        fn failed_integrity_always_level1(
            confirming in 1u32..10,
            has_cert in proptest::bool::ANY,
        ) {
            let factors = TrustFactors {
                prover: ProverKind::Lean,
                confirming_provers: confirming,
                small_kernel_confirmations: 0,
                has_certificate: has_cert,
                certificate_verified: has_cert,
                worst_axiom_danger: DangerLevel::Safe,
                solver_integrity_ok: false,
                portfolio_confidence: None,
            };

            let level = compute_trust_level(&factors);
            prop_assert_eq!(level, TrustLevel::Level1,
                "Failed integrity must always yield Level 1");
        }
    }

    // Property: Trust level values are always between 1 and 5
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1000))]

        #[test]
        fn trust_level_always_valid(
            confirming in 1u32..10,
            has_cert in proptest::bool::ANY,
            cert_verified in proptest::bool::ANY,
            integrity_ok in proptest::bool::ANY,
        ) {
            let factors = TrustFactors {
                prover: ProverKind::Z3,
                confirming_provers: confirming,
                small_kernel_confirmations: 0,
                has_certificate: has_cert,
                certificate_verified: cert_verified,
                worst_axiom_danger: DangerLevel::Safe,
                solver_integrity_ok: integrity_ok,
                portfolio_confidence: None,
            };

            let level = compute_trust_level(&factors);
            let value = level.value();
            prop_assert!((1..=5).contains(&value),
                "Trust level must be 1-5, got {}", value);
        }
    }

    // ===== Axiom Tracking Properties =====

    // Property: Clean content never triggers axiom warnings
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1000))]

        #[test]
        fn clean_content_no_warnings(content in "[a-z0-9 ]+") {
            let tracker = AxiomTracker::new();
            let usages = tracker.scan(ProverKind::Lean, &content);

            // Clean alphanumeric content should not contain dangerous patterns
            // (sorry, native_decide, etc. won't appear in purely alphanumeric strings)
            for usage in &usages {
                // If any dangerous construct is found, it must actually be in the content
                prop_assert!(content.contains(&usage.construct),
                    "False positive: found '{}' in '{}'", usage.construct, content);
            }
        }
    }

    // Property: Content with sorry always gets at least Warning level
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1000))]

        #[test]
        fn sorry_always_detected(prefix in "[a-z ]*", suffix in "[a-z ]*") {
            let content = format!("{} sorry {}", prefix, suffix);
            let tracker = AxiomTracker::new();
            let usages = tracker.scan(ProverKind::Lean, &content);

            let has_sorry = usages.iter().any(|u| u.construct == "sorry");
            prop_assert!(has_sorry, "sorry should always be detected");

            let worst = usages.iter().map(|u| u.danger_level).max();
            prop_assert!(worst >= Some(DangerLevel::Warning),
                "sorry should be at least Warning level");
        }
    }

    // ===== Mutation Testing Properties =====

    // Property: Mutation score is always between 0 and 100
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1000))]

        #[test]
        fn mutation_score_valid_range(
            caught_count in 0usize..20,
            total_count in 1usize..20,
        ) {
            let tester = MutationTester::new();
            let caught = caught_count.min(total_count);

            let results: Vec<MutationResult> = (0..total_count).map(|i| {
                MutationResult {
                    kind: MutationKind::NegateSubterm { position: i },
                    caught: i < caught,
                    description: format!("mutation {}", i),
                }
            }).collect();

            let summary = tester.compute_summary(results);

            prop_assert!(summary.mutation_score >= 0.0 && summary.mutation_score <= 100.0,
                "Score must be 0-100, got {}", summary.mutation_score);
            prop_assert_eq!(summary.total_mutations, total_count);
            prop_assert_eq!(summary.mutations_caught + summary.mutations_survived, total_count);
        }
    }

    // Property: All caught = 100% score; none caught = 0% score
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1000))]

        #[test]
        fn mutation_score_boundary_values(total in 1usize..50) {
            let tester = MutationTester::new();

            // All caught
            let all_caught: Vec<MutationResult> = (0..total).map(|i| {
                MutationResult {
                    kind: MutationKind::NegateSubterm { position: i },
                    caught: true,
                    description: "caught".to_string(),
                }
            }).collect();

            let summary = tester.compute_summary(all_caught);
            prop_assert_eq!(summary.mutation_score, 100.0);

            // None caught
            let none_caught: Vec<MutationResult> = (0..total).map(|i| {
                MutationResult {
                    kind: MutationKind::NegateSubterm { position: i },
                    caught: false,
                    description: "survived".to_string(),
                }
            }).collect();

            let summary = tester.compute_summary(none_caught);
            prop_assert_eq!(summary.mutation_score, 0.0);
        }
    }

    // Property: Generating mutations from any term always includes at least negation
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1000))]

        #[test]
        fn mutation_generation_always_includes_negation(name in "[a-z]+") {
            let tester = MutationTester::new();
            let term = Term::Const(name);
            let mutations = tester.generate_mutations(&term);

            // Should always include at least the negation mutation
            prop_assert!(!mutations.is_empty(),
                "Should always generate at least one mutation");

            let has_negation = mutations.iter().any(|(kind, _)| {
                matches!(kind, MutationKind::NegateSubterm { .. })
            });
            prop_assert!(has_negation, "Should always include a negation mutation");
        }
    }

    // ===== Pareto Frontier Properties =====

    // Property: A single candidate is always Pareto-optimal
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1000))]

        #[test]
        fn single_candidate_always_optimal(
            time in 1u64..10000,
            mem in 1u64..1000000,
            steps in 1usize..1000,
        ) {
            let mut candidates = vec![
                ProofCandidate {
                    id: "only".to_string(),
                    objectives: ProofObjective {
                        proof_time_ms: time,
                        trust_level: TrustLevel::Level3,
                        memory_bytes: mem,
                        proof_steps: steps,
                    },
                    is_pareto_optimal: false,
                },
            ];

            let frontier = ParetoFrontier::compute(&mut candidates);
            prop_assert_eq!(frontier.len(), 1);
            prop_assert!(candidates[0].is_pareto_optimal);
        }
    }

    // Property: If candidate A is strictly better on ALL objectives, B is not Pareto-optimal
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1000))]

        #[test]
        fn dominated_candidate_not_optimal(
            time_a in 1u64..5000,
            mem_a in 1u64..500000,
            steps_a in 1usize..500,
        ) {
            let mut candidates = vec![
                ProofCandidate {
                    id: "good".to_string(),
                    objectives: ProofObjective {
                        proof_time_ms: time_a,
                        trust_level: TrustLevel::Level4,
                        memory_bytes: mem_a,
                        proof_steps: steps_a,
                    },
                    is_pareto_optimal: false,
                },
                ProofCandidate {
                    id: "bad".to_string(),
                    objectives: ProofObjective {
                        proof_time_ms: time_a + 1,  // strictly worse
                        trust_level: TrustLevel::Level3,  // strictly worse
                        memory_bytes: mem_a + 1,  // strictly worse
                        proof_steps: steps_a + 1,  // strictly worse
                    },
                    is_pareto_optimal: false,
                },
            ];

            let frontier = ParetoFrontier::compute(&mut candidates);
            prop_assert!(candidates[0].is_pareto_optimal, "Better candidate must be optimal");
            prop_assert!(!candidates[1].is_pareto_optimal, "Dominated candidate must not be optimal");
            prop_assert_eq!(frontier.len(), 1);
        }
    }

    // Property: ProofState serialization round-trips via serde_json
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1000))]

        #[test]
        fn proof_state_serde_roundtrip(name in "[a-z]+") {
            use echidna::core::{ProofState, Theorem};

            let mut state = ProofState::default();
            state.context.theorems.push(Theorem {
                name: name.clone(),
                statement: Term::Const(name.clone()),
                proof: None,
                aspects: vec![],
            });

            let json = serde_json::to_string(&state).unwrap();
            let deserialized: ProofState = serde_json::from_str(&json).unwrap();

            prop_assert_eq!(deserialized.context.theorems.len(), 1);
            prop_assert_eq!(&deserialized.context.theorems[0].name, &name);
        }
    }

    // ===== Dispatch Properties =====

    // Property: Prover selection is deterministic
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1000))]

        #[test]
        fn prover_selection_deterministic(content in "[a-z() ]+") {
            use echidna::dispatch::ProverDispatcher;

            let result1 = ProverDispatcher::select_prover(&content, None);
            let result2 = ProverDispatcher::select_prover(&content, None);

            prop_assert_eq!(result1, result2,
                "Prover selection must be deterministic for same content");
        }
    }
}
