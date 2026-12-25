// SPDX-FileCopyrightText: 2025 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

#![allow(dead_code)]

//! Isabelle/HOL backend for ECHIDNA
//!
//! Tier 1 Prover: Isabelle is a generic proof assistant with powerful automation
//! through tactics like auto, blast, and sledgehammer.
//!
//! This implementation provides:
//! - Theory file parsing (.thy format)
//! - PIDE (Protocol IDE) integration
//! - Sledgehammer automated theorem proving
//! - Support for apply-style and Isar proofs
//! - Term conversion between HOL and universal representation

use super::process::{version_limit, OutputWithin};
use crate::core::{Context, Goal, Hypothesis, ProofState, Tactic, TacticResult, Term, Theorem};
use crate::provers::{verdict, ProverBackend, ProverConfig, ProverKind};
use anyhow::{anyhow, Context as AnyhowContext, Result};
use async_trait::async_trait;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::path::PathBuf;
use std::process::Stdio;
use std::sync::Arc;
use tokio::io::{AsyncBufReadExt, BufReader};
use tokio::process::{Child as TokioChild, Command as TokioCommand};
use tokio::sync::Mutex;

// ---------------------------------------------------------------------------
// Theory-file header parsing
// ---------------------------------------------------------------------------
//
// These helpers do not attempt to parse Isabelle term syntax — that is left
// to Isabelle itself.  They only locate the theory declaration and the top-
// level `theorem|lemma|corollary NAME:` introductions so that ProofState can
// be populated with meaningful goals (bypassing `verify_proof`'s short-circuit
// on trivial-True goals) and so downstream inspection tools see real lemma
// names in `Context.theorems`.

/// Strip Isabelle's `(* ... *)` block comments and `\<comment> ...` line
/// comments from `src`, so lemma-header scanning is not fooled by names that
/// appear only inside commentary.  Block comments nest; line comments end at
/// the next newline.
fn strip_isabelle_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    let mut depth: usize = 0;
    while i < bytes.len() {
        if depth == 0 && i + 1 < bytes.len() && bytes[i] == b'(' && bytes[i + 1] == b'*' {
            depth = 1;
            i += 2;
            continue;
        }
        if depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'(' && bytes[i + 1] == b'*' {
                depth += 1;
                i += 2;
                continue;
            }
            if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b')' {
                depth -= 1;
                i += 2;
                continue;
            }
            i += 1;
            continue;
        }
        out.push(bytes[i] as char);
        i += 1;
    }
    out
}

/// Isabelle options that let a theory skip proof checking.
///
/// `isabelle build` refuses `sorry` only while `quick_and_dirty` is off, and
/// a theory can switch it on for itself (`declare [[quick_and_dirty]]`);
/// `skip_proofs` likewise skips proofs. A submitted theory that names
/// either is refused. The match is on the raw text, comments and strings
/// included, so no lexing can hide it; a theory that only mentions one in
/// a comment is refused too, which fails closed.
const ISABELLE_CHEAT_OPTIONS: [&str; 2] = ["quick_and_dirty", "skip_proofs"];

/// The first proof-skipping option `source` names, if any.
fn isabelle_cheat_option(source: &str) -> Option<&'static str> {
    ISABELLE_CHEAT_OPTIONS
        .into_iter()
        .find(|option| source.contains(option))
}

/// The words of a theory outside comments, terms and text blocks.
fn isabelle_words(source: &str) -> Vec<String> {
    let mut code = String::new();
    let mut in_string = false;
    let mut cartouche = 0usize;
    let cleaned = strip_isabelle_comments(source)
        .replace("\\<open>", "‹")
        .replace("\\<close>", "›");
    for c in cleaned.chars() {
        match c {
            '"' if cartouche == 0 => in_string = !in_string,
            '‹' if !in_string => cartouche += 1,
            '›' if !in_string => cartouche = cartouche.saturating_sub(1),
            _ if in_string || cartouche > 0 => continue,
            _ => {
                code.push(c);
                continue;
            },
        }
        code.push(' ');
    }
    code.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\''))
        .filter(|word| !word.is_empty())
        .map(str::to_string)
        .collect()
}

/// Whether a theory proves anything. `isabelle build` also succeeds on a
/// theory that states nothing.
fn isabelle_states_proofs(source: &str) -> bool {
    isabelle_words(source).iter().any(|word| {
        matches!(
            word.as_str(),
            "lemma"
                | "theorem"
                | "corollary"
                | "proposition"
                | "schematic_goal"
                | "by"
                | "qed"
                | "done"
        )
    })
}

/// Return the first `theory NAME` identifier in `content`, if present.
/// Isabelle requires a theory header before any other declarations, so the
/// first occurrence is authoritative.
fn extract_theory_name(content: &str) -> Option<String> {
    let cleaned = strip_isabelle_comments(content);
    for line in cleaned.lines() {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("theory") {
            // Require whitespace immediately after `theory` so we do not
            // match identifiers like `theoryless`.
            if let Some(first) = rest.chars().next() {
                if !first.is_whitespace() {
                    continue;
                }
            } else {
                continue;
            }
            let name = rest.split_whitespace().next().map(|s| s.to_string());
            if name.is_some() {
                return name;
            }
        }
    }
    None
}

/// Return the names introduced by every top-level `theorem|lemma|corollary`
/// declaration in the theory.  A declaration is recognised as one of the
/// keywords appearing at the start of a (trimmed) line and followed by an
/// identifier and a `:`.  Anonymous `lemma "..."` forms (no name) are skipped.
fn extract_lemma_names(content: &str) -> Vec<String> {
    const KWS: &[&str] = &["theorem", "lemma", "corollary"];
    let cleaned = strip_isabelle_comments(content);
    let mut out = Vec::new();
    for line in cleaned.lines() {
        let trimmed = line.trim_start();
        for kw in KWS {
            if let Some(rest) = trimmed.strip_prefix(kw) {
                // The keyword must be followed by whitespace to avoid
                // matching prefixes (e.g. `lemmas`).
                match rest.chars().next() {
                    Some(c) if c.is_whitespace() => {},
                    _ => continue,
                }
                // First token after the keyword is the candidate name.
                let after_kw = rest.trim_start();
                // Ignore anonymous forms like `lemma "P x"` and attribute-
                // bracket forms like `lemma [simp]:` — these do not introduce
                // a name we can cite downstream.
                if after_kw.starts_with('"') || after_kw.starts_with('[') {
                    continue;
                }
                // Name = leading identifier chars (alphanumeric, `_`, `'`).
                let name: String = after_kw
                    .chars()
                    .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '\'')
                    .collect();
                if name.is_empty() {
                    continue;
                }
                // Require a `:` after the name (optionally with whitespace
                // and/or attribute brackets) to confirm this is a declaration.
                let tail = &after_kw[name.len()..];
                let tail = tail.trim_start();
                let tail = if let Some(rest) = tail.strip_prefix('[') {
                    // Skip the attribute bracket contents.
                    match rest.find(']') {
                        Some(close) => rest[close + 1..].trim_start(),
                        None => continue,
                    }
                } else {
                    tail
                };
                if tail.starts_with(':') {
                    out.push(name);
                }
                break;
            }
        }
    }
    out
}

/// Return a unique temp directory path for a single Isabelle invocation.
/// Uses pid + nanosecond timestamp so concurrent calls do not collide.
fn build_isabelle_temp_dir(tag: &str) -> Result<std::path::PathBuf> {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or_else(|_| 0);
    Ok(std::env::temp_dir().join(format!(
        "echidna_isabelle_{}_{}_{}",
        tag,
        std::process::id(),
        nanos
    )))
}

/// EI-1 helper: find a parent session for a probe theory by reading the
/// project's ROOT file.
///
/// Isabelle ROOT files declare sessions like:
///
/// ```text
/// session Tropical_Semirings in "." = "HOL-Library" +
///   theories
///     Tropical_v2
///     Tropical_Kleene
///     ...
/// ```
///
/// When a probe theory is going to do `imports Tropical_v2`, the temp
/// probe session needs to inherit from the session that owns
/// `Tropical_v2`, OR a parent of it. We pick the first session in the
/// project's ROOT that declares `theory_name` in its theories list.
/// Falls back to the first session declaration found, or to "HOL".
///
/// This is intentionally permissive — we want to surface the existence
/// of richer ROOT-parsing requirements as we hit them, not pre-build a
/// full Isabelle ROOT parser. For Tropical_Semirings this matches the
/// only declared session, which is what we want.
fn detect_parent_session(root_text: &str, theory_name: &str) -> String {
    let mut current_session: Option<String> = None;
    let mut first_session: Option<String> = None;
    let mut in_theories_block = false;

    for raw_line in root_text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('(') {
            continue;
        }

        // session FOO ... or session "FOO" ...
        if let Some(rest) = line.strip_prefix("session ") {
            let name: String = rest
                .trim_start_matches('"')
                .chars()
                .take_while(|c| !c.is_whitespace() && *c != '"')
                .collect();
            if !name.is_empty() {
                current_session = Some(name.clone());
                first_session.get_or_insert(name);
            }
            in_theories_block = false;
            continue;
        }

        if line.starts_with("theories") {
            in_theories_block = true;
            // Tail of the same line may already list theories
            // ("theories Foo Bar"), so check both.
            for tok in line.split_whitespace().skip(1) {
                if tok.trim_matches('"') == theory_name {
                    if let Some(s) = &current_session {
                        return s.clone();
                    }
                }
            }
            continue;
        }

        // Sections that close a theories block.
        if line.starts_with("document_files")
            || line.starts_with("export_files")
            || line.starts_with("description")
            || line.starts_with("sessions")
            || line.starts_with("global_theories")
            || line.starts_with("ML_files")
        {
            in_theories_block = false;
            continue;
        }

        if in_theories_block {
            for tok in line.split_whitespace() {
                if tok.trim_matches('"') == theory_name {
                    if let Some(s) = &current_session {
                        return s.clone();
                    }
                }
            }
        }
    }

    first_session.unwrap_or_else(|| "HOL".to_string())
}

// Isabelle-specific term representation
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum IsabelleTerm {
    Var(String),
    Const(String),
    App {
        func: Box<IsabelleTerm>,
        arg: Box<IsabelleTerm>,
    },
    Lambda {
        param: String,
        ty: Option<Box<IsabelleTerm>>,
        body: Box<IsabelleTerm>,
    },
    Infix {
        op: String,
        left: Box<IsabelleTerm>,
        right: Box<IsabelleTerm>,
    },
    List(Vec<IsabelleTerm>),
    Num(i64),
}

// PIDE server for interactive proof development
#[derive(Debug)]
pub struct PideServer {
    process: Option<TokioChild>,
    port: u16,
}

impl Default for PideServer {
    fn default() -> Self {
        Self::new()
    }
}

impl PideServer {
    pub fn new() -> Self {
        PideServer {
            process: None,
            port: 0,
        }
    }

    pub async fn start(&mut self, executable: &PathBuf) -> Result<()> {
        let mut cmd = TokioCommand::new(executable);
        cmd.arg("server")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut child = cmd
            .kill_on_drop(true)
            .spawn()
            .context("Failed to start Isabelle server")?;
        if let Some(stdout) = child.stdout.take() {
            let mut reader = BufReader::new(stdout);
            let mut line = String::new();
            reader
                .read_line(&mut line)
                .await
                .context("Failed to read server port")?;
            if let Some(port_str) = line.split_whitespace().last() {
                self.port = port_str.parse().context("Failed to parse server port")?;
            }
        }
        self.process = Some(child);
        Ok(())
    }

    pub async fn stop(&mut self) -> Result<()> {
        if let Some(mut process) = self.process.take() {
            process.kill().await.context("Failed to kill server")?;
        }
        Ok(())
    }
}

pub struct IsabelleBackend {
    config: ProverConfig,
    server: Arc<Mutex<PideServer>>,
    context: Context,
}

impl IsabelleBackend {
    pub fn new(config: ProverConfig) -> Self {
        IsabelleBackend {
            config,
            server: Arc::new(Mutex::new(PideServer::new())),
            context: Context::default(),
        }
    }

    fn isabelle_to_universal(&self, term: &IsabelleTerm) -> Term {
        match term {
            IsabelleTerm::Var(n) => Term::Var(n.clone()),
            IsabelleTerm::Const(n) => Term::Const(n.clone()),
            IsabelleTerm::App { func, arg } => Term::App {
                func: Box::new(self.isabelle_to_universal(func)),
                args: vec![self.isabelle_to_universal(arg)],
            },
            IsabelleTerm::Lambda { param, ty, body } => Term::Lambda {
                param: param.clone(),
                param_type: ty.as_ref().map(|t| Box::new(self.isabelle_to_universal(t))),
                body: Box::new(self.isabelle_to_universal(body)),
            },
            IsabelleTerm::Infix { op, left, right } => Term::App {
                func: Box::new(Term::Const(op.clone())),
                args: vec![
                    self.isabelle_to_universal(left),
                    self.isabelle_to_universal(right),
                ],
            },
            IsabelleTerm::List(terms) => {
                terms
                    .iter()
                    .rev()
                    .fold(Term::Const("Nil".to_string()), |acc, t| Term::App {
                        func: Box::new(Term::Const("Cons".to_string())),
                        args: vec![self.isabelle_to_universal(t), acc],
                    })
            },
            IsabelleTerm::Num(n) => Term::Const(n.to_string()),
        }
    }

    fn export_theory(&self, state: &ProofState) -> Result<String> {
        // All exported lemma bodies are stubbed with `sorry` so the theory
        // file parses. The marker comment labels these stubs as generated;
        // it exempts nothing. The axiom tracker flags them, and a default
        // `isabelle build` (quick_and_dirty off) refuses a `sorry`.
        let mut output = String::new();
        output.push_str("theory GeneratedProof\n  imports Main\nbegin\n\n");
        for theorem in &state.context.theorems {
            output.push_str(&format!("lemma {}:\n  \"", theorem.name));
            output.push_str(&format!("{}", theorem.statement));
            output.push_str("\"\n  sorry (* ECHIDNA_SCAFFOLD_SORRY *)\n\n");
        }
        output.push_str("end\n");
        Ok(output)
    }

    async fn execute_tactic(&self, state: &ProofState) -> Result<TacticResult> {
        if state.goals.is_empty() {
            return Ok(TacticResult::Error(
                "No goal to apply a tactic to".to_string(),
            ));
        }
        // A tactic has no Isabelle session to run in, so nothing can say that
        // it closed a goal.
        Ok(TacticResult::Error(
            "Isabelle does not run single tactics; verify a theory that contains the proof"
                .to_string(),
        ))
    }
}

#[async_trait]
impl ProverBackend for IsabelleBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Isabelle
    }

    async fn version(&self) -> Result<String> {
        let output = tokio::process::Command::new(&self.config.executable)
            .arg("version")
            .output_within(version_limit(self.config.timeout))
            .await
            .context("Failed to get Isabelle version")?;
        Ok(String::from_utf8_lossy(&output.stdout).trim().to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .context("Failed to read theory file")?;
        let mut state = self.parse_string(&content).await?;
        state.metadata.insert(
            "source_path".to_string(),
            serde_json::Value::String(path.to_string_lossy().into_owned()),
        );
        Ok(state)
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        // Lightweight structural parse: identify the theory name and the
        // top-level `theorem|lemma|corollary NAME:` declarations.  We do not
        // attempt to parse HOL term bodies — that is delegated to Isabelle
        // itself when `verify_proof` writes the raw content back out and runs
        // `isabelle process`.
        let theory_name = extract_theory_name(content).unwrap_or_else(|| "UserThy".to_string());
        let lemma_names = extract_lemma_names(content);

        let theorems: Vec<Theorem> = lemma_names
            .iter()
            .map(|name| Theorem {
                name: name.clone(),
                // The statement body is not re-parsed into the universal
                // Term representation — a placeholder keeps the Theorem
                // well-formed while downstream code relies on the raw .thy
                // content stashed in metadata.
                statement: Term::Const(format!("<isabelle:{}>", name)),
                proof: None,
                aspects: vec![],
            })
            .collect();

        // One goal per lemma keeps `verify_proof`'s short-circuits from
        // firing; if no lemmas were found we still emit a single marker goal
        // so the real verification path runs.
        let goals: Vec<Goal> = if lemma_names.is_empty() {
            vec![Goal {
                id: format!("check_theory:{}", theory_name),
                target: Term::Const(format!("<check:{}>", theory_name)),
                hypotheses: vec![],
            }]
        } else {
            lemma_names
                .iter()
                .map(|name| Goal {
                    id: format!("lemma:{}", name),
                    target: Term::Const(format!("<isabelle:{}>", name)),
                    hypotheses: vec![],
                })
                .collect()
        };

        let mut metadata: HashMap<String, serde_json::Value> = HashMap::new();
        metadata.insert(
            "raw_thy_content".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        metadata.insert(
            "isabelle_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        metadata.insert(
            "theory_name".to_string(),
            serde_json::Value::String(theory_name),
        );

        Ok(ProofState {
            goals,
            context: Context {
                theorems,
                ..Context::default()
            },
            proof_script: vec![],
            metadata,
        })
    }

    async fn apply_tactic(&self, state: &ProofState, tactic: &Tactic) -> Result<TacticResult> {
        match tactic {
            Tactic::Simplify | Tactic::Assumption => self.execute_tactic(state).await,
            Tactic::Induction(_term) => {
                if let Some(goal) = state.goals.first() {
                    let base_case = Goal {
                        id: format!("{}_base", goal.id),
                        target: goal.target.clone(),
                        hypotheses: goal.hypotheses.clone(),
                    };
                    let ind_case = Goal {
                        id: format!("{}_ind", goal.id),
                        target: goal.target.clone(),
                        hypotheses: {
                            let mut hyps = goal.hypotheses.clone();
                            hyps.push(Hypothesis {
                                name: "IH".to_string(),
                                ty: goal.target.clone(),
                                body: None,
                                type_info: None,
                            });
                            hyps
                        },
                    };
                    let mut new_state = state.clone();
                    new_state.goals = vec![base_case, ind_case];
                    Ok(TacticResult::Success(new_state))
                } else {
                    Ok(TacticResult::Error(
                        "No goal to apply a tactic to".to_string(),
                    ))
                }
            },
            Tactic::Custom {
                prover, command, ..
            } if prover == "isabelle" && command == "sledgehammer" => {
                self.execute_tactic(state).await
            },
            _ => Ok(TacticResult::Error(format!(
                "Tactic {:?} not supported",
                tactic
            ))),
        }
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // A submitted theory that switches proof checking off is refused
        // before anything else, Isabelle included, runs.
        for key in ["raw_thy_content", "isabelle_source"] {
            if let Some(source) = state.metadata.get(key).and_then(|v| v.as_str()) {
                if let Some(option) = isabelle_cheat_option(source) {
                    tracing::warn!(
                        option,
                        "Isabelle theory names a proof-skipping option; not a proof"
                    );
                    return Ok(false);
                }
            }
        }
        // A state without its theory has no proof: the exporter gives every
        // lemma the proof `sorry` and leaves the goals out.
        let theory = verdict::required_source("Isabelle", state, "raw_thy_content")?;
        if !isabelle_states_proofs(theory) {
            return Err(anyhow!("Isabelle: the theory has no proof to check"));
        }
        // `oops` abandons a lemma, and `isabelle build` still succeeds.
        // Matched in the raw text, like the options above.
        if theory
            .split(|c: char| !c.is_alphanumeric())
            .any(|word| word == "oops")
        {
            tracing::warn!("Isabelle theory abandons a proof with `oops`; not a proof");
            return Ok(false);
        }

        // Preferred path: `parse_string` stashed the user's raw theory content
        // in metadata.  Write it to a unique temp directory under the correct
        // filename (Isabelle requires filename == theory name), write a ROOT
        // session file declaring it, and ask the `isabelle` binary to check
        // via `isabelle build -D <dir>`.
        let raw = theory;
        let theory_name = state
            .metadata
            .get("theory_name")
            .and_then(|v| v.as_str())
            .unwrap_or("UserThy")
            .to_string();

        let temp_dir = build_isabelle_temp_dir("usr")?;
        tokio::fs::create_dir_all(&temp_dir)
            .await
            .context("Failed to create Isabelle temp dir")?;

        tokio::fs::write(temp_dir.join(format!("{}.thy", theory_name)), raw)
            .await
            .context("Failed to write raw theory file")?;

        // EI-1: when a project root is supplied, parse its ROOT to find a
        // parent session, declare the probe session as `= ParentSession +`,
        // and add `-d <project_root>` to the build invocation. This is
        // what makes goals importing project-specific theories
        // (Tropical_v2, walks_def, ...) parse instead of failing.
        let (root_text, parent_session, project_root_arg) = if let Some(pr) =
            self.config.project_root.as_ref()
        {
            let project_root_path = pr.clone();
            let project_root_file = project_root_path.join("ROOT");
            let parent = match tokio::fs::read_to_string(&project_root_file).await {
                Ok(text) => detect_parent_session(&text, &theory_name),
                Err(e) => {
                    tracing::warn!(
                        project_root = %project_root_path.display(),
                        err = %e,
                        "EI-1: project_root supplied but ROOT not readable; falling back to HOL"
                    );
                    "HOL".to_string()
                },
            };
            (
                format!("session UserSession = \"{parent}\" +\n  theories\n    {theory_name}\n"),
                parent,
                Some(project_root_path),
            )
        } else {
            (
                format!("session UserSession = HOL +\n  theories\n    {theory_name}\n"),
                "HOL".to_string(),
                None,
            )
        };

        tokio::fs::write(temp_dir.join("ROOT"), &root_text)
            .await
            .context("Failed to write ROOT file")?;

        let mut cmd = tokio::process::Command::new(&self.config.executable);
        cmd.arg("build");
        if let Some(pr) = project_root_arg.as_ref() {
            cmd.arg("-d").arg(pr);
            tracing::info!(
                project_root = %pr.display(),
                parent_session = %parent_session,
                "EI-1: project-aware probe (parent session detected from ROOT)"
            );
        }
        cmd.arg("-D")
            .arg(&temp_dir)
            .arg("-o")
            .arg("document=false")
            .arg("-o")
            .arg("browser_info=false");
        let output = cmd
            .output_within(self.config.timeout)
            .await
            .context("Failed to run Isabelle build")?;

        let success = output.status.success();
        if !success {
            // Log stdout+stderr tails so runtime failures are debuggable
            // without attaching to the container.  Isabelle prints failure
            // diagnostics to stdout; stderr carries JVM warnings.
            let stdout = String::from_utf8_lossy(&output.stdout);
            let stderr = String::from_utf8_lossy(&output.stderr);
            tracing::warn!(
                exit = ?output.status.code(),
                stdout = %stdout.lines().rev().take(10).collect::<Vec<_>>().into_iter().rev().collect::<Vec<_>>().join(" | "),
                stderr = %stderr.lines().rev().take(5).collect::<Vec<_>>().into_iter().rev().collect::<Vec<_>>().join(" | "),
                "Isabelle build reported non-success"
            );
        }

        // Best-effort cleanup; leaving stale temp dirs is not a safety issue.
        let _ = tokio::fs::remove_dir_all(&temp_dir).await;

        Ok(success)
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        self.export_theory(state)
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        let mut suggestions = Vec::new();
        if state.goals.is_empty() {
            return Ok(suggestions);
        }
        suggestions.push(Tactic::Simplify);
        suggestions.push(Tactic::Assumption);
        suggestions.push(Tactic::Custom {
            prover: "isabelle".to_string(),
            command: "sledgehammer".to_string(),
            args: vec![],
        });
        suggestions.push(Tactic::Custom {
            prover: "isabelle".to_string(),
            command: "auto".to_string(),
            args: vec![],
        });
        Ok(
            crate::provers::gnn_augment_tactics(
                &self.config,
                state,
                "isabelle",
                suggestions,
                limit,
            )
            .await,
        )
    }

    async fn search_theorems(&self, pattern: &str) -> Result<Vec<String>> {
        let theorems: Vec<String> = self
            .context
            .theorems
            .iter()
            .filter(|t| t.name.contains(pattern))
            .map(|t| t.name.clone())
            .collect();
        Ok(theorems)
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

    /// `isabelle build` exits 0 on each of these (Isabelle/Isar Reference
    /// Manual: `oops` "discards the current proof attempt" and is legal in a
    /// finished theory). The fake stands in for that clean exit.
    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_a_clean_build_is_not_always_a_proof() {
        let dir = tempfile::tempdir().unwrap();
        let exe = dir.path().join("isabelle");
        super::super::test_fixture::write_executable(&exe, "#!/bin/sh\nexit 0\n");
        let backend = IsabelleBackend::new(ProverConfig {
            executable: exe,
            ..ProverConfig::default()
        });
        let theory = |body: &str| format!("theory T imports Main begin\n{body}\nend\n");
        for (body, proved) in [
            ("lemma t: \"True\" by simp", Some(true)),
            ("lemma t: \"False\"\n  oops", Some(false)),
            (
                "lemma a: \"True\" by simp\nlemma t: \"False\" oops",
                Some(false),
            ),
            ("", None),
            ("definition \"x = (1::nat)\"", None),
            ("(* lemma t: \"True\" by simp *)", None),
        ] {
            let state = backend.parse_string(&theory(body)).await.unwrap();
            assert_eq!(backend.verify_proof(&state).await.ok(), proved, "{body}");
        }

        // No theory, no proof: whatever the goals are.
        for goals in [vec![], vec!["True"], vec!["False"]] {
            let mut state = ProofState::default();
            for goal in goals {
                state
                    .goals
                    .extend(ProofState::new(Term::Const(goal.to_string())).goals);
            }
            assert!(backend.verify_proof(&state).await.is_err());
        }
    }

    /// `simp` used to clear every goal without running Isabelle.
    #[tokio::test]
    async fn verdict_a_tactic_that_never_ran_closes_nothing() {
        let backend = IsabelleBackend::new(ProverConfig::default());
        let state = ProofState::new(Term::Const("False".to_string()));
        for tactic in [Tactic::Simplify, Tactic::Assumption] {
            let result = backend.apply_tactic(&state, &tactic).await.unwrap();
            assert!(matches!(result, TacticResult::Error(_)), "{tactic:?}");
        }
    }

    #[tokio::test]
    async fn test_backend_creation() {
        let config = ProverConfig {
            executable: PathBuf::from("isabelle"),
            ..Default::default()
        };
        let backend = IsabelleBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::Isabelle);
    }

    #[test]
    fn test_term_conversion() {
        let config = ProverConfig::default();
        let backend = IsabelleBackend::new(config);
        let isabelle_term = IsabelleTerm::Infix {
            op: "=".to_string(),
            left: Box::new(IsabelleTerm::Num(1)),
            right: Box::new(IsabelleTerm::Num(1)),
        };
        let universal = backend.isabelle_to_universal(&isabelle_term);
        match universal {
            Term::App { func, args } => {
                assert_eq!(*func, Term::Const("=".to_string()));
                assert_eq!(args.len(), 2);
            },
            _ => panic!("Expected App term"),
        }
    }

    #[test]
    fn test_strip_comments_block_and_nested() {
        let src = "theory Foo (* outer (* nested *) still outer *) imports Main";
        let out = strip_isabelle_comments(src);
        assert!(!out.contains("outer"));
        assert!(!out.contains("nested"));
        assert!(out.contains("theory Foo"));
        assert!(out.contains("imports Main"));
    }

    #[test]
    fn test_extract_theory_name_basic() {
        let src = "theory Tropical\n  imports Main\nbegin\nend\n";
        assert_eq!(extract_theory_name(src).as_deref(), Some("Tropical"));
    }

    #[test]
    fn test_extract_theory_name_ignores_comment() {
        let src = "(* theory NotThis imports X *)\ntheory Real imports Main\nbegin\nend\n";
        assert_eq!(extract_theory_name(src).as_deref(), Some("Real"));
    }

    #[test]
    fn test_extract_theory_name_absent() {
        assert_eq!(extract_theory_name("imports Main\nbegin\nend\n"), None);
    }

    #[test]
    fn test_extract_theory_name_not_prefix_match() {
        // `theoryless` must not be accepted as a theory name.
        let src = "theoryless: foo\ntheory Actual imports Main\nbegin\nend\n";
        assert_eq!(extract_theory_name(src).as_deref(), Some("Actual"));
    }

    #[test]
    fn test_extract_lemma_names_basic() {
        let src = r#"
            theory T imports Main begin
            lemma foo: "P"
              by auto
            theorem bar: "Q"
              by simp
            corollary baz: "R"
              by blast
            lemmas collected = foo bar
            end
        "#;
        let names = extract_lemma_names(src);
        assert_eq!(names, vec!["foo", "bar", "baz"]);
    }

    #[test]
    fn test_extract_lemma_names_with_attributes() {
        // Isabelle attributes follow the name: `lemma NAME [attr]:`.
        // An anonymous attributed form `lemma [simp]: "..."` has no name to
        // collect and must be skipped.
        let src = r#"
            lemma simp_rule [simp]: "x = x" by simp
            theorem intro_rule [intro, simp]: "True" by auto
            lemma [simp]: "True" by simp
        "#;
        let names = extract_lemma_names(src);
        assert_eq!(names, vec!["simp_rule", "intro_rule"]);
    }

    #[test]
    fn test_extract_lemma_names_skips_anonymous() {
        // Anonymous `lemma "P"` forms have no name to collect.
        let src = r#"
            lemma "True" by simp
            lemma named: "True" by simp
        "#;
        let names = extract_lemma_names(src);
        assert_eq!(names, vec!["named"]);
    }

    #[test]
    fn test_extract_lemma_names_ignores_commented_out() {
        let src = r#"
            (* lemma hidden: "P" *)
            lemma visible: "True" by simp
        "#;
        let names = extract_lemma_names(src);
        assert_eq!(names, vec!["visible"]);
    }

    /// Regression (2026-12-24): a submitted theory could switch on
    /// `quick_and_dirty`, after which `isabelle build` accepts `sorry` and
    /// exits 0. The stand-in `isabelle` exits 0 and records whether it ran.
    #[cfg(unix)]
    #[tokio::test]
    async fn verify_proof_refuses_a_theory_that_switches_checking_off() -> anyhow::Result<()> {
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir()?;
        let ran = dir.path().join("ran");
        let exe = dir.path().join("isabelle");
        std::fs::write(
            &exe,
            format!("#!/bin/sh\necho ran >> '{}'\nexit 0\n", ran.display()),
        )?;
        std::fs::set_permissions(&exe, std::fs::Permissions::from_mode(0o755))?;
        let backend = IsabelleBackend::new(ProverConfig {
            executable: exe,
            ..ProverConfig::default()
        });

        for theory in [
            "theory Poc imports Main begin\ndeclare [[quick_and_dirty]]\nlemma poc_false: \"False\"\n  sorry\nend\n",
            "theory Poc imports Main begin\ndeclare [[quick_and_dirty = true]]\nlemma poc_false: \"False\" sorry\nend\n",
            "theory Poc imports Main begin\ndeclare [[skip_proofs]]\nlemma poc_false: \"False\" by simp\nend\n",
            // The option inside a comment is refused too (fail closed).
            "theory Poc imports Main begin\n(* quick_and_dirty *)\nlemma t: \"True\" by simp\nend\n",
        ] {
            let state = backend.parse_string(theory).await?;
            assert!(!backend.verify_proof(&state).await?, "{theory}");
        }
        assert!(!ran.exists(), "isabelle ran on a refused theory");

        // Control: a theory without the option goes to Isabelle.
        let state = backend
            .parse_string("theory Ok imports Main begin\nlemma t: \"True\" by simp\nend\n")
            .await?;
        assert!(backend.verify_proof(&state).await?);
        assert!(ran.exists());
        Ok(())
    }

    #[tokio::test]
    async fn test_parse_string_populates_metadata_and_goals() {
        let config = ProverConfig::default();
        let backend = IsabelleBackend::new(config);
        let src = "theory Demo\n  imports Main\nbegin\nlemma one: \"True\" by simp\nend\n";
        let state = backend.parse_string(src).await.expect("parse");
        // One non-trivial goal per lemma, so verify_proof's short-circuits don't fire.
        assert_eq!(state.goals.len(), 1);
        assert!(matches!(&state.goals[0].target, Term::Const(c) if !c.is_empty() && c != "True"));
        // Raw content + theory name were stashed.
        assert_eq!(
            state.metadata.get("theory_name").and_then(|v| v.as_str()),
            Some("Demo")
        );
        assert_eq!(
            state
                .metadata
                .get("raw_thy_content")
                .and_then(|v| v.as_str()),
            Some(src)
        );
        // The single lemma is reflected in context.theorems.
        assert_eq!(state.context.theorems.len(), 1);
        assert_eq!(state.context.theorems[0].name, "one");
    }

    #[tokio::test]
    async fn test_parse_string_empty_theory_still_produces_marker_goal() {
        let config = ProverConfig::default();
        let backend = IsabelleBackend::new(config);
        let src = "theory Empty\n  imports Main\nbegin\nend\n";
        let state = backend.parse_string(src).await.expect("parse");
        // No lemmas, but a marker goal is still present so verify_proof takes
        // the real-verification branch rather than short-circuiting.
        assert_eq!(state.goals.len(), 1);
        assert!(matches!(&state.goals[0].target, Term::Const(c) if c.starts_with("<check:")));
        assert_eq!(state.context.theorems.len(), 0);
    }

    // --- EI-1: project-aware probe (parent-session detection) -------------

    #[test]
    fn test_detect_parent_session_finds_owning_session() {
        // Mirrors the live tropical-resource-typing/ROOT structure.
        let root = r#"
session Tropical_Semirings in "." = "HOL-Library" +
  description "tropical algebra"
  sessions
    "HOL-Combinatorics"
  theories
    Tropical_v2
    Tropical_Matrices_Full
    Tropical_Kleene
"#;
        assert_eq!(
            detect_parent_session(root, "Tropical_v2"),
            "Tropical_Semirings"
        );
        assert_eq!(
            detect_parent_session(root, "Tropical_Kleene"),
            "Tropical_Semirings"
        );
    }

    #[test]
    fn test_detect_parent_session_falls_back_to_first_session() {
        let root = r#"
session OnlyOne = HOL +
  theories
    SomethingElse
"#;
        // theory_name not declared → first session wins.
        assert_eq!(detect_parent_session(root, "Missing_Theory"), "OnlyOne");
    }

    #[test]
    fn test_detect_parent_session_falls_back_to_hol_when_root_empty() {
        assert_eq!(detect_parent_session("", "Anything"), "HOL");
    }

    #[test]
    fn test_detect_parent_session_handles_inline_theories_list() {
        let root = "session Inline = HOL +\n  theories Foo Bar Baz\n";
        assert_eq!(detect_parent_session(root, "Bar"), "Inline");
    }
}
