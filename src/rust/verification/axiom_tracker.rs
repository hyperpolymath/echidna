// SPDX-License-Identifier: MPL-2.0

//! Axiom usage tracking and enforcement
//!
//! Scans proof results for dangerous axioms, escape hatches, and unsound
//! constructs across all supported provers. Enforces policies on axiom usage
//! to ensure proof trustworthiness.

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

use crate::provers::ProverKind;
use echidna_core::trust::assumptions::{find_assumptions, Language};
use echidna_core::trust::comment_strip::{strip_comments, SourceSyntax};

/// The comment syntax the scan strips for `prover`, for the provers it has
/// patterns for.
fn source_syntax(prover: ProverKind) -> Option<SourceSyntax> {
    match prover {
        ProverKind::Lean => Some(SourceSyntax::Lean),
        ProverKind::Coq => Some(SourceSyntax::Coq),
        ProverKind::Agda => Some(SourceSyntax::Agda),
        ProverKind::Isabelle => Some(SourceSyntax::Isabelle),
        ProverKind::HOL4 => Some(SourceSyntax::Hol4),
        ProverKind::Idris2 => Some(SourceSyntax::Idris2),
        ProverKind::FStar => Some(SourceSyntax::FStar),
        _ => None,
    }
}

/// The program-verifier language of `prover`, whose assumptions the trust kernel
/// lists in one table (`trust::assumptions`).
fn verifier_language(prover: ProverKind) -> Option<Language> {
    match prover {
        ProverKind::Dafny => Some(Language::Dafny),
        ProverKind::Boogie => Some(Language::Boogie),
        ProverKind::Viper => Some(Language::Viper),
        ProverKind::LiquidHaskell => Some(Language::LiquidHaskell),
        ProverKind::Why3 => Some(Language::Why3),
        ProverKind::FramaC => Some(Language::Acsl),
        _ => None,
    }
}

/// The prover whose rules apply to `prover`: a second backend for a language
/// reads the same source.
fn same_language(prover: ProverKind) -> ProverKind {
    match prover {
        ProverKind::Rocq => ProverKind::Coq,
        ProverKind::CubicalAgda => ProverKind::Agda,
        ProverKind::Lean3 => ProverKind::Lean,
        ProverKind::IsabelleZF => ProverKind::Isabelle,
        other => other,
    }
}

impl From<echidna_core::trust::axiom_tracker::DangerLevel> for DangerLevel {
    fn from(level: echidna_core::trust::axiom_tracker::DangerLevel) -> Self {
        use echidna_core::trust::axiom_tracker::DangerLevel as Kernel;
        match level {
            Kernel::Safe => DangerLevel::Safe,
            Kernel::Noted => DangerLevel::Noted,
            Kernel::Warning => DangerLevel::Warning,
            Kernel::Reject => DangerLevel::Reject,
        }
    }
}

/// Danger level of an axiom usage
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum DangerLevel {
    /// Standard library axiom -- allowed without restriction
    Safe,
    /// Classical axiom in constructive system -- noted but allowed
    Noted,
    /// Incomplete proof marker (sorry/Admitted) -- warning
    Warning,
    /// Known unsound construct -- REJECT
    Reject,
}

/// A tracked axiom usage found in proof content
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AxiomUsage {
    /// Prover that produced the proof
    pub prover: ProverKind,
    /// The axiom or construct found
    pub construct: String,
    /// Danger level
    pub danger_level: DangerLevel,
    /// Explanation of why this is dangerous
    pub explanation: String,
    /// Line number where found (if available)
    pub line: Option<usize>,
}

/// Axiom policy enforcement result
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum AxiomPolicy {
    /// Proof is clean -- only standard axioms used
    Clean,
    /// Proof has noted classical axiom usage
    ClassicalAxioms(Vec<AxiomUsage>),
    /// Proof has incomplete markers -- warning
    IncompleteProof(Vec<AxiomUsage>),
    /// Proof uses known unsound constructs -- REJECTED
    Rejected(Vec<AxiomUsage>),
}

impl AxiomPolicy {
    /// Whether the policy allows this proof to be trusted
    pub fn is_acceptable(&self) -> bool {
        !matches!(self, AxiomPolicy::Rejected(_))
    }

    /// Get the worst danger level in this policy
    pub fn worst_danger(&self) -> DangerLevel {
        match self {
            AxiomPolicy::Clean => DangerLevel::Safe,
            AxiomPolicy::ClassicalAxioms(_) => DangerLevel::Noted,
            AxiomPolicy::IncompleteProof(_) => DangerLevel::Warning,
            AxiomPolicy::Rejected(_) => DangerLevel::Reject,
        }
    }

    /// Get all axiom usages
    pub fn all_usages(&self) -> Vec<&AxiomUsage> {
        match self {
            AxiomPolicy::Clean => vec![],
            AxiomPolicy::ClassicalAxioms(u)
            | AxiomPolicy::IncompleteProof(u)
            | AxiomPolicy::Rejected(u) => u.iter().collect(),
        }
    }
}

/// Axiom tracker that scans proof content for dangerous constructs
pub struct AxiomTracker {
    /// Known dangerous patterns per prover
    patterns: HashMap<ProverKind, Vec<DangerousPattern>>,
}

/// A dangerous pattern to search for in proof content
#[derive(Debug, Clone)]
struct DangerousPattern {
    /// Pattern to search for (substring match)
    pattern: String,
    /// Danger level if found
    danger_level: DangerLevel,
    /// Explanation
    explanation: String,
}

impl AxiomTracker {
    /// Create a new axiom tracker with all known dangerous patterns
    pub fn new() -> Self {
        let mut patterns: HashMap<ProverKind, Vec<DangerousPattern>> = HashMap::new();

        // Lean4 dangerous constructs
        patterns.insert(
            ProverKind::Lean,
            vec![
                DangerousPattern {
                    pattern: "sorry".to_string(),
                    danger_level: DangerLevel::Warning,
                    explanation: "Incomplete proof -- 'sorry' is a placeholder for missing proof"
                        .to_string(),
                },
                DangerousPattern {
                    pattern: "native_decide".to_string(),
                    danger_level: DangerLevel::Warning,
                    explanation: "Uses native code evaluation -- bypasses kernel checking"
                        .to_string(),
                },
                DangerousPattern {
                    pattern: "Decidable.decide".to_string(),
                    danger_level: DangerLevel::Noted,
                    explanation: "Decision procedure -- may not verify constructively".to_string(),
                },
                DangerousPattern {
                    pattern: "axiom ".to_string(),
                    danger_level: DangerLevel::Noted,
                    explanation: "User-defined axiom -- not verified by kernel".to_string(),
                },
            ],
        );

        // Coq dangerous constructs
        patterns.insert(
            ProverKind::Coq,
            vec![
                DangerousPattern {
                    pattern: "Admitted".to_string(),
                    danger_level: DangerLevel::Warning,
                    explanation: "Incomplete proof -- 'Admitted' accepts unproven goal".to_string(),
                },
                DangerousPattern {
                    pattern: "admit".to_string(),
                    danger_level: DangerLevel::Warning,
                    explanation: "Tactic 'admit' -- leaves goal unproven".to_string(),
                },
                DangerousPattern {
                    pattern: "Axiom ".to_string(),
                    danger_level: DangerLevel::Noted,
                    explanation: "User-defined axiom -- not verified by kernel".to_string(),
                },
            ],
        );

        // Agda dangerous constructs
        patterns.insert(
            ProverKind::Agda,
            vec![
                DangerousPattern {
                    pattern: "postulate".to_string(),
                    danger_level: DangerLevel::Warning,
                    explanation: "Postulate -- assumed without proof".to_string(),
                },
                DangerousPattern {
                    pattern: "{!!}".to_string(),
                    danger_level: DangerLevel::Warning,
                    explanation: "Agda hole -- incomplete proof term".to_string(),
                },
                DangerousPattern {
                    pattern: "--type-in-type".to_string(),
                    danger_level: DangerLevel::Reject,
                    explanation:
                        "UNSOUND: --type-in-type collapses type hierarchy (Girard's paradox)"
                            .to_string(),
                },
                DangerousPattern {
                    pattern: "OPTIONS --type-in-type".to_string(),
                    danger_level: DangerLevel::Reject,
                    explanation: "UNSOUND: --type-in-type in pragma collapses type hierarchy"
                        .to_string(),
                },
            ],
        );

        // Isabelle dangerous constructs
        patterns.insert(
            ProverKind::Isabelle,
            vec![
                DangerousPattern {
                    pattern: "sorry".to_string(),
                    danger_level: DangerLevel::Warning,
                    explanation: "Incomplete proof -- 'sorry' skips proof obligation".to_string(),
                },
                DangerousPattern {
                    pattern: "oops".to_string(),
                    danger_level: DangerLevel::Warning,
                    explanation: "Isabelle 'oops' -- intentionally incomplete proof".to_string(),
                },
            ],
        );

        // HOL4 dangerous constructs
        patterns.insert(
            ProverKind::HOL4,
            vec![DangerousPattern {
                pattern: "mk_thm".to_string(),
                danger_level: DangerLevel::Reject,
                explanation: "UNSOUND: mk_thm bypasses HOL4 kernel entirely".to_string(),
            }],
        );

        // Idris2 dangerous constructs
        patterns.insert(
            ProverKind::Idris2,
            vec![
                DangerousPattern {
                    pattern: "believe_me".to_string(),
                    danger_level: DangerLevel::Reject,
                    explanation: "UNSOUND: believe_me asserts any type equality without proof"
                        .to_string(),
                },
                DangerousPattern {
                    pattern: "assert_total".to_string(),
                    danger_level: DangerLevel::Warning,
                    explanation: "Asserts totality without proof -- may hide non-termination"
                        .to_string(),
                },
                DangerousPattern {
                    pattern: "assert_smaller".to_string(),
                    danger_level: DangerLevel::Warning,
                    explanation:
                        "assert_smaller bypasses termination checker without proof".to_string(),
                },
                DangerousPattern {
                    pattern: "unsafePerformIO".to_string(),
                    danger_level: DangerLevel::Reject,
                    explanation:
                        "unsafePerformIO breaks referential transparency in Idris2".to_string(),
                },
                DangerousPattern {
                    pattern: "really_believe_me".to_string(),
                    danger_level: DangerLevel::Reject,
                    explanation:
                        "UNSOUND: really_believe_me is even more dangerous than believe_me — bypasses all checks".to_string(),
                },
                DangerousPattern {
                    pattern: "prim__crash".to_string(),
                    danger_level: DangerLevel::Reject,
                    explanation:
                        "prim__crash unconditionally crashes — masks proof obligations".to_string(),
                },
                DangerousPattern {
                    pattern: "unsafeCoerce".to_string(),
                    danger_level: DangerLevel::Reject,
                    explanation: "UNSOUND: unsafeCoerce bypasses the type system entirely"
                        .to_string(),
                },
            ],
        );

        // F* dangerous constructs
        patterns.insert(
            ProverKind::FStar,
            vec![
                DangerousPattern {
                    pattern: "admit".to_string(),
                    danger_level: DangerLevel::Warning,
                    explanation: "F* admit accepts goal without proof".to_string(),
                },
                DangerousPattern {
                    pattern: "assume".to_string(),
                    danger_level: DangerLevel::Warning,
                    explanation: "F* assume introduces unverified assumption".to_string(),
                },
            ],
        );

        Self { patterns }
    }

    /// Scan proof content for dangerous axiom usage
    pub fn scan(&self, prover: ProverKind, content: &str) -> Vec<AxiomUsage> {
        let mut usages: Vec<AxiomUsage> = verifier_language(prover)
            .map(|language| find_assumptions(language, content))
            .unwrap_or_default()
            .into_iter()
            .map(|a| AxiomUsage {
                prover,
                construct: a.construct.to_string(),
                danger_level: a.level.into(),
                explanation: a.explanation.to_string(),
                line: Some(a.line),
            })
            .collect();

        let rules = same_language(prover);
        if let Some(prover_patterns) = self.patterns.get(&rules) {
            // Blank out comment text only (shared with the kernel copy).
            // This used to skip any line that *started* with a comment
            // opener, so `(* x *) Admitted.` hid a Coq `Admitted`.
            let code = match source_syntax(rules) {
                Some(syntax) => strip_comments(syntax, content),
                None => content.to_string(),
            };
            for (line_num, line) in code.lines().enumerate() {
                for pattern in prover_patterns {
                    // No other text on the line exempts a match. The scan
                    // reads submitted proof content, and a submitter can
                    // write any marker it would trust. The
                    // `ECHIDNA_SCAFFOLD_SORRY` comment that echidna writes
                    // on its generated stubs is a label only: a stub is a
                    // hole, and is flagged like any other.
                    if line.contains(&pattern.pattern) {
                        usages.push(AxiomUsage {
                            prover,
                            construct: pattern.pattern.clone(),
                            danger_level: pattern.danger_level,
                            explanation: pattern.explanation.clone(),
                            line: Some(line_num + 1),
                        });
                    }
                }
            }
        }

        usages
    }

    /// Enforce axiom policy on scanned usages
    pub fn enforce_policy(&self, usages: &[AxiomUsage]) -> AxiomPolicy {
        if usages.is_empty() {
            return AxiomPolicy::Clean;
        }

        let has_rejected = usages.iter().any(|u| u.danger_level == DangerLevel::Reject);
        let has_warning = usages
            .iter()
            .any(|u| u.danger_level == DangerLevel::Warning);
        let has_noted = usages.iter().any(|u| u.danger_level == DangerLevel::Noted);

        if has_rejected {
            let rejected: Vec<AxiomUsage> = usages
                .iter()
                .filter(|u| u.danger_level == DangerLevel::Reject)
                .cloned()
                .collect();
            AxiomPolicy::Rejected(rejected)
        } else if has_warning {
            let warnings: Vec<AxiomUsage> = usages
                .iter()
                .filter(|u| u.danger_level >= DangerLevel::Warning)
                .cloned()
                .collect();
            AxiomPolicy::IncompleteProof(warnings)
        } else if has_noted {
            let noted: Vec<AxiomUsage> = usages
                .iter()
                .filter(|u| u.danger_level >= DangerLevel::Noted)
                .cloned()
                .collect();
            AxiomPolicy::ClassicalAxioms(noted)
        } else {
            AxiomPolicy::Clean
        }
    }

    /// Convenience: scan and enforce in one call
    pub fn analyze(&self, prover: ProverKind, content: &str) -> AxiomPolicy {
        let usages = self.scan(prover, content);
        self.enforce_policy(&usages)
    }

    /// SPARK cross-check: run enforce_policy in Rust, then call the SPARK
    /// bridge and require both to agree. Active only under `--features spark`.
    ///
    /// Returns the Rust result only after a successful cross-check. A bridge
    /// failure or disagreement is an error in every build, never a successful
    /// policy decision or a process-wide panic.
    #[cfg(feature = "spark")]
    pub fn enforce_policy_with_spark_crosscheck(
        &self,
        usages: &[AxiomUsage],
    ) -> Result<AxiomPolicy, crate::ffi::spark_axiom::SparkError> {
        let rust_policy = self.enforce_policy(usages);

        crate::ffi::spark_axiom::crosscheck_enforce_policy(usages, &rust_policy)
            .map_err(crate::ffi::spark_axiom::SparkError::CrosscheckFailed)?;

        Ok(rust_policy)
    }
}

impl Default for AxiomTracker {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lean_sorry_detected() {
        let tracker = AxiomTracker::new();
        let content = "theorem foo : 1 + 1 = 2 := by sorry";
        let usages = tracker.scan(ProverKind::Lean, content);

        assert_eq!(usages.len(), 1);
        assert_eq!(usages[0].danger_level, DangerLevel::Warning);
        assert_eq!(usages[0].construct, "sorry");
    }

    /// Regression (audit 2026-12-24, F1): a submitted proof of `False`
    /// carried the scaffold marker on its `sorry` line and was reported as
    /// valid at Level 2. The marker must exempt nothing.
    #[test]
    fn test_lean_scaffold_marker_does_not_exempt_sorry() {
        let tracker = AxiomTracker::new();
        let content =
            "theorem echidna_poc_false : False := by\n  sorry -- ECHIDNA_SCAFFOLD_SORRY\n";
        let usages = tracker.scan(ProverKind::Lean, content);

        assert_eq!(usages.len(), 1, "{usages:?}");
        assert_eq!(usages[0].construct, "sorry");
        assert_eq!(usages[0].danger_level, DangerLevel::Warning);
        assert_eq!(usages[0].line, Some(2));
        let policy = tracker.enforce_policy(&usages);
        // Warning is the danger that caps dispatch trust at Level 1.
        assert!(
            matches!(policy, AxiomPolicy::IncompleteProof(_)),
            "{policy:?}"
        );
        assert_eq!(policy.worst_danger(), DangerLevel::Warning);

        // The marker anywhere on the line, in any spelling a submitter
        // chooses, changes nothing.
        for line in [
            "  sorry /- ECHIDNA_SCAFFOLD_SORRY -/",
            "  exact (sorry : False) -- ECHIDNA_SCAFFOLD_SORRY",
            "  exact sorry -- ECHIDNA_SCAFFOLD_SORRY ECHIDNA_SCAFFOLD_SORRY",
        ] {
            let content = format!("theorem t : False := by\n{line}\n");
            let usages = tracker.scan(ProverKind::Lean, &content);
            assert_eq!(usages.len(), 1, "{line}: {usages:?}");
        }
    }

    /// The stub echidna's own Lean export writes is still a hole.
    #[test]
    fn test_lean_generated_stub_is_flagged() {
        let tracker = AxiomTracker::new();
        let content =
            "theorem _echidna_goal : 1 = 1 := by\n  simp\n  sorry -- ECHIDNA_SCAFFOLD_SORRY";
        let usages = tracker.scan(ProverKind::Lean, content);

        assert_eq!(usages.len(), 1, "{usages:?}");
        assert_eq!(usages[0].danger_level, DangerLevel::Warning);
    }

    /// The Isabelle path had the same skip. `sorry` and `oops` are flagged
    /// whatever marker the line carries.
    #[test]
    fn test_isabelle_scaffold_marker_does_not_exempt_sorry_or_oops() {
        let tracker = AxiomTracker::new();
        let content = "lemma foo:\n  \"False\"\n  sorry (* ECHIDNA_SCAFFOLD_SORRY *)";
        let usages = tracker.scan(ProverKind::Isabelle, content);
        assert_eq!(usages.len(), 1, "{usages:?}");
        assert_eq!(usages[0].construct, "sorry");
        assert_eq!(usages[0].danger_level, DangerLevel::Warning);

        let content = "lemma foo:\n  \"False\"\n  oops (* ECHIDNA_SCAFFOLD_SORRY *)";
        let usages = tracker.scan(ProverKind::Isabelle, content);
        assert_eq!(usages.len(), 1, "{usages:?}");
        assert_eq!(usages[0].construct, "oops");
    }

    #[test]
    fn test_agda_type_in_type_rejected() {
        let tracker = AxiomTracker::new();
        let content = "{-# OPTIONS --type-in-type #-}";
        let policy = tracker.analyze(ProverKind::Agda, content);

        assert!(!policy.is_acceptable());
        assert_eq!(policy.worst_danger(), DangerLevel::Reject);
    }

    #[test]
    fn test_clean_proof_passes() {
        let tracker = AxiomTracker::new();
        let content = "theorem plus_comm : forall a b, a + b = b + a := by omega";
        let policy = tracker.analyze(ProverKind::Lean, content);

        assert!(policy.is_acceptable());
        assert_eq!(policy.worst_danger(), DangerLevel::Safe);
    }

    #[test]
    fn test_hol4_mk_thm_rejected() {
        let tracker = AxiomTracker::new();
        let content = "val fake_thm = mk_thm ([], ``T``)";
        let policy = tracker.analyze(ProverKind::HOL4, content);

        assert!(!policy.is_acceptable());
        assert_eq!(policy.worst_danger(), DangerLevel::Reject);
    }

    #[test]
    fn test_coq_admitted_warning() {
        let tracker = AxiomTracker::new();
        let content = "Theorem foo : True.\nProof. Admitted.";
        let policy = tracker.analyze(ProverKind::Coq, content);

        assert!(policy.is_acceptable()); // Warning but not rejected
        assert_eq!(policy.worst_danger(), DangerLevel::Warning);
    }

    #[test]
    fn test_idris2_believe_me_rejected() {
        let tracker = AxiomTracker::new();
        let content = "unsafeProof : a = b\nunsafeProof = believe_me";
        let policy = tracker.analyze(ProverKind::Idris2, content);

        assert!(!policy.is_acceptable());
    }

    #[test]
    fn test_comment_not_flagged() {
        let tracker = AxiomTracker::new();
        let content = "-- sorry, this is just a comment\ntheorem foo : 1 = 1 := rfl";
        let usages = tracker.scan(ProverKind::Lean, content);

        // The 'sorry' in the comment should not be flagged
        assert!(usages.is_empty());
    }

    /// Regression (2026-12-24): a line that started with a comment opener
    /// was skipped whole. `(* x *) Admitted.` closed a Coq proof of `False`
    /// that `coqc` accepted, and the tracker saw nothing.
    #[test]
    fn test_code_after_a_leading_comment_is_flagged() {
        let tracker = AxiomTracker::new();
        for (prover, content, construct, level) in [
            (
                ProverKind::Coq,
                "Theorem coq_poc_false : False.\nProof.\n(* x *) Admitted.\n",
                "Admitted",
                DangerLevel::Warning,
            ),
            (
                ProverKind::Lean,
                "theorem t : False := by\n  /- x -/ sorry\n",
                "sorry",
                DangerLevel::Warning,
            ),
            (
                ProverKind::Agda,
                "{- x -} postulate bad : ⊥\n",
                "postulate",
                DangerLevel::Warning,
            ),
            (
                ProverKind::Idris2,
                "{- x -} f = believe_me ()\n",
                "believe_me",
                DangerLevel::Reject,
            ),
            (
                ProverKind::Isabelle,
                "lemma l: \"False\"\n  (* x *) sorry\n",
                "sorry",
                DangerLevel::Warning,
            ),
            (
                ProverKind::HOL4,
                "(* x *) val th = mk_thm ([], F)\n",
                "mk_thm",
                DangerLevel::Reject,
            ),
            (
                ProverKind::FStar,
                "(* x *) let f () = admit ()\n",
                "admit",
                DangerLevel::Warning,
            ),
            (
                ProverKind::FStar,
                "let f () : Lemma False = assume False\n",
                "assume",
                DangerLevel::Warning,
            ),
        ] {
            let usages = tracker.scan(prover, content);
            let found = usages.iter().find(|u| u.construct == construct);
            assert!(found.is_some(), "{prover:?}: {content:?} -> {usages:?}");
            assert_eq!(found.map(|u| u.danger_level), Some(level));
        }

        // The Coq PoC is reported on its own line.
        let usages = tracker.scan(
            ProverKind::Coq,
            "Theorem coq_poc_false : False.\nProof.\n(* x *) Admitted.\n",
        );
        assert!(usages.iter().all(|u| u.line == Some(3)), "{usages:?}");
    }

    /// Comment text is still ignored, including the inner lines of a block
    /// comment, which the old per-line test did scan.
    #[test]
    fn test_block_comment_text_is_not_flagged() {
        let tracker = AxiomTracker::new();
        let content =
            "(* An old attempt:\n   Admitted.\n*)\nTheorem t : True.\nProof. exact I. Qed.\n";
        assert!(tracker.scan(ProverKind::Coq, content).is_empty());
        let content = "/- old:\n  sorry\n-/\ntheorem t : True := trivial\n";
        assert!(tracker.scan(ProverKind::Lean, content).is_empty());
        // The languages whose text differs in nothing but the comment marks.
        for (prover, word) in [
            (ProverKind::Isabelle, "sorry"),
            (ProverKind::HOL4, "mk_thm"),
            (ProverKind::FStar, "admit"),
            (ProverKind::Idris2, "believe_me"),
        ] {
            let (open, close) = match prover {
                ProverKind::Idris2 => ("{-", "-}"),
                _ => ("(*", "*)"),
            };
            assert!(!tracker.scan(prover, word).is_empty(), "{prover:?}");
            let content = format!("{open} old:\n{word}\n{close}\n");
            assert!(tracker.scan(prover, &content).is_empty(), "{prover:?}");
        }
    }

    /// A comment opener inside a string starts no comment, so it cannot be
    /// used to hide the code that follows.
    #[test]
    fn test_comment_opener_in_a_string_hides_nothing() {
        let tracker = AxiomTracker::new();
        let content = "Definition s := \"(*\".\nTheorem t : False.\nProof.\nAdmitted.\n(* *)\n";
        let usages = tracker.scan(ProverKind::Coq, content);
        assert!(
            usages.iter().any(|u| u.construct == "Admitted"),
            "{usages:?}"
        );
    }

    /// The policy names the usages that decided it, and what is worse, but not what is
    /// allowed anyway.
    #[test]
    fn test_policy_lists_what_decided_it() {
        use DangerLevel::{Noted, Reject, Safe, Warning};
        let tracker = AxiomTracker::new();
        for (found, worst, listed) in [
            (&[][..], Safe, &[][..]),
            (&[Safe], Safe, &[]),
            (&[Safe, Noted, Noted], Noted, &[Noted, Noted]),
            (&[Safe, Warning, Noted], Warning, &[Warning]),
            (&[Noted, Reject, Warning, Safe], Reject, &[Reject]),
        ] {
            let usages: Vec<AxiomUsage> = found
                .iter()
                .map(|&danger_level| AxiomUsage {
                    prover: ProverKind::Lean,
                    construct: String::new(),
                    danger_level,
                    explanation: String::new(),
                    line: None,
                })
                .collect();
            let policy = tracker.enforce_policy(&usages);
            assert_eq!(policy.worst_danger(), worst, "{found:?}");
            let levels: Vec<_> = policy.all_usages().iter().map(|u| u.danger_level).collect();
            assert_eq!(levels, listed, "{found:?}");
        }
    }

    /// Agda pragmas are code: `--type-in-type` in one is still rejected.
    #[test]
    fn test_agda_pragma_is_scanned() {
        let tracker = AxiomTracker::new();
        let policy = tracker.analyze(ProverKind::Agda, "{-# OPTIONS --type-in-type #-}\n");
        assert_eq!(policy.worst_danger(), DangerLevel::Reject);
    }

    /// The program verifiers' rules live in the trust kernel; this checks that
    /// each prover kind reaches its own.
    #[test]
    fn test_program_verifier_assumptions_are_tracked() {
        let tracker = AxiomTracker::new();
        for (prover, content, construct, level) in [
            (
                ProverKind::Dafny,
                "lemma L() ensures false { assume {:axiom} false; }",
                "assume",
                DangerLevel::Warning,
            ),
            (
                ProverKind::Boogie,
                "procedure P(); free ensures false;",
                "free",
                DangerLevel::Warning,
            ),
            (
                ProverKind::Boogie,
                "axiom false;",
                "axiom",
                DangerLevel::Noted,
            ),
            (
                ProverKind::Viper,
                "method m() { inhale false }",
                "inhale",
                DangerLevel::Warning,
            ),
            (
                ProverKind::LiquidHaskell,
                "f = unsafeCoerce",
                "unsafeCoerce",
                DangerLevel::Reject,
            ),
            (
                ProverKind::Why3,
                "axiom a : false",
                "axiom",
                DangerLevel::Noted,
            ),
            (
                ProverKind::FramaC,
                "void f() { //@ admit \\false;\n}",
                "admit",
                DangerLevel::Warning,
            ),
        ] {
            let usages = tracker.scan(prover, content);
            let found = usages.iter().find(|u| u.construct == construct);
            assert_eq!(
                found.map(|u| u.danger_level),
                Some(level),
                "{prover:?}: {usages:?}"
            );
        }
    }

    /// A second backend for a language reads the same source, so it gets the
    /// same rules.
    #[test]
    fn test_backends_sharing_a_language_share_its_rules() {
        let tracker = AxiomTracker::new();
        for (prover, content) in [
            (ProverKind::Rocq, "Theorem t : False. Admitted."),
            (ProverKind::CubicalAgda, "postulate bad : Empty"),
            (ProverKind::Lean3, "theorem t : false := sorry"),
            (ProverKind::IsabelleZF, "lemma l: \"False\" sorry"),
        ] {
            let usages = tracker.scan(prover, content);
            assert_eq!(usages.len(), 1, "{prover:?}: {usages:?}");
            assert_eq!(usages[0].prover, prover);
            assert_eq!(usages[0].danger_level, DangerLevel::Warning);
        }
    }
}
