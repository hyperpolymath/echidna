// SPDX-License-Identifier: MPL-2.0
//! Dafny auto-active verification backend
#![allow(dead_code)]
use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

pub struct DafnyBackend {
    config: ProverConfig,
}

impl DafnyBackend {
    pub fn new(config: ProverConfig) -> Self {
        DafnyBackend { config }
    }

    fn to_input_format(&self, state: &ProofState) -> Result<String> {
        let mut s = String::from("// SPDX-License-Identifier: MPL-2.0\nmethod EchidnaGoal() {\n");
        // Axioms are stated assumptions; without `{:axiom}` Dafny 4 fails the run.
        for ax in &state.context.axioms {
            s.push_str(&format!("  assume {{:axiom}} {};\n", ax));
        }
        for g in &state.goals {
            let goal_expr = self.term_to_dafny_expr(&g.target)?;
            s.push_str(&format!("  assert {};\n", goal_expr));
        }
        s.push_str("}\n");
        Ok(s)
    }

    /// Render a term as a Dafny expression. A term with no Dafny form is an
    /// error: writing `true` in its place would prove a different goal.
    fn term_to_dafny_expr(&self, term: &Term) -> Result<String> {
        Ok(match term {
            Term::Const(name) | Term::Var(name) => name.clone(),
            Term::App { func, args } => {
                let f = self.term_to_dafny_expr(func)?;
                let a = args
                    .iter()
                    .map(|arg| self.term_to_dafny_expr(arg))
                    .collect::<Result<Vec<_>>>()?
                    .join(", ");
                format!("{}({})", f, a)
            },
            Term::Pi {
                param,
                param_type,
                body,
            } => {
                let t = self.term_to_dafny_expr(param_type)?;
                let b = self.term_to_dafny_expr(body)?;
                format!("(forall {}: {} :: {})", param, t, b)
            },
            Term::Lambda {
                param,
                param_type: Some(param_type),
                body,
            } => {
                let t = self.term_to_dafny_expr(param_type)?;
                let b = self.term_to_dafny_expr(body)?;
                format!("(({}: {}) => {})", param, t, b)
            },
            other => anyhow::bail!("Dafny: no translation for the term `{}`", other),
        })
    }

    fn parse_result(&self, output: &str) -> Result<bool> {
        verifier_summary("Dafny", output)
    }

    /// Run Dafny on one file and read its verdict.
    async fn run_file(&self, path: &std::path::Path) -> Result<bool> {
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout + 5),
            Command::new(&self.config.executable)
                .arg("verify")
                .arg(path)
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .output(),
        )
        .await
        .context("Dafny timed out")??;
        let proved = self.parse_result(&verdict::combined(&output))?;
        if proved {
            verdict::require_success("Dafny", &output)?;
        }
        Ok(proved)
    }

    /// Run Dafny on `source`, in a file with the extension Dafny insists on.
    async fn run_source(&self, source: &str) -> Result<bool> {
        let dir = tempfile::tempdir().context("Failed to create temp dir")?;
        let path = dir.path().join("goal.dfy");
        tokio::fs::write(&path, source.as_bytes())
            .await
            .context("Failed to write Dafny source to temp file")?;
        self.run_file(&path).await
    }

    /// Extract named declarations (method, lemma, function, predicate) from Dafny source.
    fn extract_declarations(&self, content: &str) -> Vec<String> {
        let mut results = Vec::new();
        for line in content.lines() {
            let l = line.trim();
            // Check if line starts with declaration keyword
            for keyword in &["method ", "lemma ", "function ", "predicate "] {
                if l.starts_with(keyword) {
                    // Extract identifier after keyword
                    if let Some(rest) = l.strip_prefix(keyword) {
                        // Get the first word (identifier)
                        if let Some(ident) = rest
                            .split_whitespace()
                            .next()
                            .and_then(|w| w.split('(').next())
                        {
                            if !ident.is_empty() {
                                results.push(ident.to_string());
                            }
                        }
                    }
                    break;
                }
            }
        }
        results
    }

    /// Simple scan for ensures clauses in Dafny source.
    fn extract_ensures_goals(&self, content: &str) -> Vec<Goal> {
        let mut goals = Vec::new();

        for line in content.lines() {
            if line.contains("ensures") {
                // Extract the ensures clause content (simple heuristic)
                if let Some(ensures_start) = line.find("ensures") {
                    let rest = &line[ensures_start + 7..].trim();
                    // Find the end: either ; or { or newline
                    let goal_text = rest.split([';', '{', '\n']).next().unwrap_or(rest).trim();
                    if !goal_text.is_empty() {
                        goals.push(Goal {
                            id: format!("goal_{}", goals.len()),
                            target: Term::Const(goal_text.to_string()),
                            hypotheses: vec![],
                        });
                    }
                }
            }
        }

        goals
    }
}
/// Read the summary line that Dafny and Boogie end a run with, for example
/// `Dafny program verifier finished with 2 verified, 0 errors`. Anything
/// after the error count (`1 time out`, `1 inconclusive`) is an open goal.
/// A run that verified nothing proves nothing.
pub(super) fn verifier_summary(tool: &str, output: &str) -> Result<bool> {
    let prefix = format!("{tool} program verifier finished with ");
    let summary: Vec<&str> = output
        .lines()
        .filter_map(|line| line.trim().strip_prefix(prefix.as_str()))
        .collect();
    let [summary] = summary[..] else {
        anyhow::bail!("{tool} gave no verdict: {}", verdict::excerpt(output));
    };
    match summary.strip_suffix(" verified, 0 errors") {
        Some("0") => anyhow::bail!("{tool} found nothing to verify"),
        Some(count) => Ok(count.parse::<u64>().is_ok()),
        None => Ok(false),
    }
}

/// Dafny `source` without its comments, as far as that is certain. A quote in
/// what looks like a comment may mean that it is a string instead, so from
/// there on the text is kept: that can refuse a file, never hide code.
fn without_comments(source: &str) -> String {
    let mut code = String::with_capacity(source.len());
    let mut rest = source;
    while let Some(start) = rest.find("//").into_iter().chain(rest.find("/*")).min() {
        code.push_str(&rest[..start]);
        rest = &rest[start..];
        let end = if rest.starts_with("//") {
            Some(rest.find('\n').unwrap_or(rest.len()))
        } else {
            block_comment_end(rest)
        };
        match end {
            Some(end) if !rest[..end].contains('"') => rest = &rest[end..],
            _ => break,
        }
        code.push(' ');
    }
    code + rest
}

/// Where the block comment that `text` starts with ends. They nest.
fn block_comment_end(text: &str) -> Option<usize> {
    let mut depth = 0usize;
    let mut at = 0;
    while let Some(next) = text[at..]
        .find("/*")
        .into_iter()
        .chain(text[at..].find("*/"))
        .min()
    {
        at += next;
        if text[at..].starts_with("/*") {
            depth += 1;
        } else {
            depth -= 1;
        }
        at += 2;
        if depth == 0 {
            return Some(at);
        }
    }
    None
}

/// The first construct in Dafny `source` that makes the verifier take a claim
/// on trust: `assume`, `expect` (checked only when the program runs) or an
/// `{:axiom}` attribute. Dafny 4.11 proves `ensures false` with any of them,
/// prints "0 errors" and exits 0, and the axiom tracker has no Dafny rules.
fn dafny_assumption(source: &str) -> Option<&'static str> {
    let code = without_comments(source);
    let words: Vec<&str> = code
        .split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '\'' | '?')))
        .filter(|w| !w.is_empty())
        .collect();
    let attribute = code.split(':').skip(1).any(|rest| {
        rest.trim_start()
            .strip_prefix("axiom")
            .is_some_and(|r| !r.starts_with(|c: char| c.is_alphanumeric() || c == '_'))
    });
    if attribute {
        return Some("{:axiom}");
    }
    ["assume", "expect"].into_iter().find(|k| words.contains(k))
}

#[async_trait]
impl ProverBackend for DafnyBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Dafny
    }
    async fn version(&self) -> Result<String> {
        let o = Command::new(&self.config.executable)
            .arg("--version")
            .output()
            .await?;
        Ok(String::from_utf8_lossy(&o.stdout)
            .lines()
            .next()
            .unwrap_or("unknown")
            .to_string())
    }
    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path).await?;
        let mut state = self.parse_string(&content).await?;
        state.metadata.insert(
            "source_path".to_string(),
            serde_json::Value::String(path.to_string_lossy().into_owned()),
        );
        Ok(state)
    }
    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut state = ProofState::default();
        state.metadata.insert(
            "dafny_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );

        // Extract ensures clauses first
        let ensures_goals = self.extract_ensures_goals(content);
        if !ensures_goals.is_empty() {
            state.goals = ensures_goals;
            return Ok(state);
        }

        // If no ensures clauses, try to extract method/lemma/function/predicate declarations
        let decls = self.extract_declarations(content);
        if !decls.is_empty() {
            for decl in decls {
                state.goals.push(Goal {
                    id: format!("goal_{}", decl),
                    target: Term::Const("true".to_string()),
                    hypotheses: vec![],
                });
            }
            return Ok(state);
        }

        // Fallback: ensure at least one goal
        state.goals.push(Goal {
            id: "goal_0".to_string(),
            target: Term::Const("true".to_string()),
            hypotheses: vec![],
        });

        Ok(state)
    }
    async fn apply_tactic(&self, _: &ProofState, _: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!(
            "Dafny: auto-active, no interactive tactics"
        ))
    }
    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        if state.metadata.contains_key("dafny_source") {
            let source = verdict::required_source("Dafny", state, "dafny_source")?;
            if let Some(construct) = dafny_assumption(source) {
                tracing::warn!(construct, "Dafny source assumes a claim; not a proof");
                return Ok(false);
            }
        }
        if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
            return self.run_file(std::path::Path::new(path)).await;
        }
        if state.metadata.contains_key("dafny_source") {
            let source = verdict::required_source("Dafny", state, "dafny_source")?;
            return self.run_source(source).await;
        }
        for goal in verdict::single_goal_states("Dafny", state)? {
            if !self.run_source(&self.to_input_format(&goal)?).await? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_input_format(state)
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        let mut suggestions = Vec::new();

        if state.goals.is_empty() {
            return Ok(suggestions);
        }

        let goal = &state.goals[0];

        // Add general tactics
        suggestions.push(Tactic::Simplify);

        // Dafny-specific custom tactics
        suggestions.push(Tactic::Custom {
            prover: "dafny".to_string(),
            command: "assert".to_string(),
            args: vec![],
        });

        suggestions.push(Tactic::Custom {
            prover: "dafny".to_string(),
            command: "calc".to_string(),
            args: vec![],
        });

        suggestions.push(Tactic::Custom {
            prover: "dafny".to_string(),
            command: "lemma".to_string(),
            args: vec![],
        });

        suggestions.push(Tactic::Custom {
            prover: "dafny".to_string(),
            command: "decreases".to_string(),
            args: vec![],
        });

        // Heuristic: if goal contains quantifiers, suggest intro tactics
        match &goal.target {
            Term::Pi { .. } => {
                suggestions.push(Tactic::Custom {
                    prover: "dafny".to_string(),
                    command: "forall".to_string(),
                    args: vec![],
                });
            },
            Term::Const(s) if s.contains("forall") || s.contains("exists") => {
                suggestions.push(Tactic::Custom {
                    prover: "dafny".to_string(),
                    command: "forall".to_string(),
                    args: vec![],
                });
            },
            _ => {},
        }

        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "dafny", suggestions, limit)
                .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // Dafny doesn't have a standard theorem search command.
        // Return empty for now; could be enhanced with file parsing.
        Ok(Vec::new())
    }
    fn config(&self) -> &ProverConfig {
        &self.config
    }
    fn set_config(&mut self, config: ProverConfig) {
        self.config = config;
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[tokio::test]
    async fn test_dafny_export() {
        let b = DafnyBackend::new(ProverConfig {
            executable: PathBuf::from("dafny"),
            timeout: 10,
            ..Default::default()
        });
        let mut s = ProofState::default();
        s.goals.push(Goal {
            id: "g".to_string(),
            target: Term::Const("true".to_string()),
            hypotheses: vec![],
        });
        assert!(b.to_input_format(&s).unwrap().contains("Goal"));
    }
    #[tokio::test]
    async fn test_dafny_parse() {
        let b = DafnyBackend::new(ProverConfig {
            executable: PathBuf::from("dafny"),
            timeout: 10,
            ..Default::default()
        });
        let s = b.parse_string("method M() {}").await.unwrap();
        assert!(!s.goals.is_empty());
    }
    #[test]
    fn test_dafny_result() {
        let b = DafnyBackend::new(ProverConfig {
            executable: PathBuf::from("dafny"),
            timeout: 10,
            ..Default::default()
        });
        assert!(b
            .parse_result("Dafny program verifier finished with 1 verified, 0 errors")
            .unwrap());
    }

    /// Summary lines from real runs of Dafny 4.11.0 and 2.3.0.
    #[test]
    fn verdict_reads_the_summary_line() {
        let b = DafnyBackend::new(ProverConfig::default());
        let line = |s: &str| format!("\nDafny program verifier finished with {s}\n");
        for (out, want) in [
            (line("1 verified, 0 errors"), Some(true)),
            (line("1 verified, 1 error"), Some(false)),
            (line("0 verified, 10 errors"), Some(false)),
            (line("3 verified, 0 errors, 1 time out"), Some(false)),
            // A file with no proof obligation, or an empty one.
            (line("0 verified, 0 errors"), None),
            // The quoted source line of a failed run.
            ("1 | method verified() { }\n".to_string(), None),
            (
                "Dafny program verifier did not attempt verification".into(),
                None,
            ),
            (String::new(), None),
        ] {
            assert_eq!(b.parse_result(&out).ok(), want, "{out}");
        }
    }

    #[test]
    fn verdict_untranslatable_goal_is_an_error() {
        let b = DafnyBackend::new(ProverConfig::default());
        let mut s = ProofState::default();
        s.goals.push(Goal {
            id: "g".to_string(),
            target: Term::Hole("h".to_string()),
            hypotheses: vec![],
        });
        assert!(b.to_input_format(&s).is_err());
    }

    /// A fake Dafny that proves any file without `false` in an `assert`, and
    /// exits 2 after a clean summary when it meets `warn`, as Dafny 4 does.
    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_covers_every_goal_and_the_exit_status() {
        let dir = tempfile::tempdir().unwrap();
        let exe = dir.path().join("dafny");
        super::super::test_fixture::write_executable(
            &exe,
            "#!/bin/sh\n[ \"$1\" = verify ] || exit 1\n\
             if grep -q 'assert false' \"$2\"; then\n\
             echo 'Dafny program verifier finished with 0 verified, 1 error'; exit 4; fi\n\
             echo 'Dafny program verifier finished with 1 verified, 0 errors'\n\
             if grep -q warn \"$2\"; then exit 2; fi\n",
        );
        let b = DafnyBackend::new(ProverConfig {
            executable: exe,
            timeout: 10,
            ..Default::default()
        });
        let state = |goals: &[&str]| {
            let mut s = ProofState::default();
            for g in goals {
                s.goals.push(Goal {
                    id: g.to_string(),
                    target: Term::Const(g.to_string()),
                    hypotheses: vec![],
                });
            }
            s
        };
        assert!(b.verify_proof(&state(&["true", "1 == 1"])).await.unwrap());
        assert!(!b.verify_proof(&state(&["true", "false"])).await.unwrap());
        assert!(b.verify_proof(&state(&["warn"])).await.is_err());
        assert!(b.verify_proof(&state(&[])).await.is_err());
        assert!(b
            .verify_proof(&b.parse_string(" ").await.unwrap())
            .await
            .is_err());
    }

    /// Against the real tool, when one with the `verify` command (Dafny 4)
    /// is installed.
    #[tokio::test]
    async fn verdict_matches_a_real_dafny() {
        let b = DafnyBackend::new(ProverConfig {
            executable: PathBuf::from("dafny"),
            timeout: 60,
            ..Default::default()
        });
        let help = Command::new("dafny").args(["verify", "--help"]).output();
        if !help.await.is_ok_and(|o| o.status.success()) {
            eprintln!("SKIP: no Dafny 4 binary");
            return;
        }
        let state = |axioms: &[&str], goals: &[&str]| {
            let mut s = ProofState::default();
            s.context.axioms = axioms.iter().map(|a| a.to_string()).collect();
            for g in goals {
                s.goals.push(Goal {
                    id: g.to_string(),
                    target: Term::Const(g.to_string()),
                    hypotheses: vec![],
                });
            }
            s
        };
        assert!(b.verify_proof(&state(&[], &["1 + 1 == 2"])).await.unwrap());
        assert!(!b
            .verify_proof(&state(&[], &["1 + 1 == 2", "1 + 1 == 3"]))
            .await
            .unwrap());
        let axiom = "forall x: int :: x * x >= 0";
        assert!(b
            .verify_proof(&state(&[axiom], &["3 * 3 >= 0"]))
            .await
            .unwrap());
        let nothing = b.parse_string("datatype T = A").await.unwrap();
        assert!(b.verify_proof(&nothing).await.is_err());
    }

    /// Dafny 4.11.0 answers "1 verified, 0 errors" and exits 0 for each of the
    /// refused files; the fake prover here says the same for all of them.
    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_an_assumed_claim_is_not_proved() {
        let dir = tempfile::tempdir().unwrap();
        let executable = dir.path().join("dafny");
        crate::provers::test_fixture::write_executable(
            &executable,
            "#!/bin/sh\necho 'Dafny program verifier finished with 1 verified, 0 errors'\n",
        );
        let b = DafnyBackend::new(ProverConfig {
            executable,
            timeout: 10,
            ..Default::default()
        });
        for (source, proved) in [
            ("lemma L() ensures false { assume {:axiom} false; }", false),
            ("lemma {:axiom} L() ensures false", false),
            ("lemma { : axiom} L() ensures false", false),
            ("method M() ensures false { expect false; }", false),
            ("const s := \"// \"; method M() { assume false; }", false),
            (
                "const s := \"/*\"; method M() { assume false; } // */",
                false,
            ),
            ("/* \" */ method M() { assume false; }", false),
            (
                "// assume, expect\n/* a /* b */ {:axiom} */ lemma assumed() {}",
                true,
            ),
        ] {
            let state = b.parse_string(source).await.unwrap();
            assert_eq!(b.verify_proof(&state).await.unwrap(), proved, "{source}");
        }
        let comments = b
            .parse_string("// lemma L() ensures false\n")
            .await
            .unwrap();
        assert!(b.verify_proof(&comments).await.is_err());
    }
}
