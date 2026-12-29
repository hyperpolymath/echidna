// SPDX-FileCopyrightText: 2025 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

#![allow(dead_code)]

//! Lean 4 theorem prover backend implementation
//!
//! Integrates with Lean 4 via command-line interface and Lake build system.
//! Supports parsing .lean files, executing tactics, and proof verification.
//!
//! Lean 4 Features:
//! - Dependent type theory with universe polymorphism
//! - Powerful tactic framework with metaprogramming
//! - Lake build system for project management
//! - Native code generation for performance

use anyhow::{anyhow, Context as AnyhowContext, Result};
use async_trait::async_trait;
use nom::{
    branch::alt,
    bytes::complete::{tag, take_while},
    character::complete::{alpha1, multispace0, space1},
    combinator::opt,
    sequence::{preceded, terminated},
    IResult, Parser,
};
use std::collections::HashMap;
use std::path::PathBuf;
use std::process::Stdio;
use std::sync::Mutex;
use tokio::process::Command;

use super::process::run_without_input;

use crate::core::{
    Context as ProofContext, Definition, Goal, Hypothesis, ProofState, Tactic, TacticResult, Term,
    Theorem,
};
use crate::nesting::nested;
use crate::provers::{ProverBackend, ProverConfig, ProverKind};

/// One run of the `lean` binary: exit status and both output streams.
struct LeanRun {
    success: bool,
    status: String,
    stdout: String,
    stderr: String,
}

/// True when Lean's output reports a declaration that depends on `sorry`.
///
/// Lean 4 prints `<file>:<line>:<col>: warning: declaration uses 'sorry'`
/// (to stdout) for every declaration whose value contains `sorryAx`,
/// whether written as `sorry`, `admit` or `sorryAx` directly, and still
/// exits 0. Both streams are searched so the check does not depend on
/// which one a given Lean release uses.
fn lean_output_reports_sorry(stdout: &str, stderr: &str) -> bool {
    stdout
        .lines()
        .chain(stderr.lines())
        .any(|line| line.contains("declaration uses") && line.contains("sorry"))
}

/// A Lean option in `source` that hides a `sorry` or skips the kernel. With
/// `set_option warn.sorry false`, Lean 4.24 accepts a `sorry` and exits 0
/// without the warning that [`lean_output_reports_sorry`] looks for.
fn lean_silencing_option(source: &str) -> Option<&'static str> {
    let plain: String = source.chars().filter(|c| !matches!(c, '«' | '»')).collect();
    ["warn.sorry", "debug.skipKernelTC"]
        .into_iter()
        .find(|option| plain.contains(option))
}

/// The goals a tactic leaves, from Lean's `error: unsolved goals` report, or
/// `None` when the run failed for any other reason. Goals are separated by a
/// blank line; each lists its hypotheses as `name : type` and its target after
/// `⊢`. The text is kept verbatim so that it goes back to Lean unchanged.
fn lean_unsolved_goals(report: &str) -> Option<Vec<Goal>> {
    if report.matches("error:").count() != 1 {
        return None;
    }
    let (_, listing) = report.split_once("error: unsolved goals\n")?;
    let mut goals = Vec::new();
    for block in listing.trim().split("\n\n") {
        let (context, target) = block.split_once('⊢')?;
        let mut hypotheses = Vec::new();
        for line in context.lines().filter(|l| !l.starts_with("case ")) {
            let (names, ty) = line.split_once(" : ")?;
            for name in names.split_whitespace() {
                hypotheses.push(Hypothesis {
                    name: name.to_string(),
                    ty: Term::Const(ty.trim().to_string()),
                    body: None,
                    type_info: None,
                });
            }
        }
        goals.push(Goal {
            id: format!("goal_{}", goals.len()),
            target: Term::Const(target.trim().to_string()),
            hypotheses,
        });
    }
    Some(goals)
}

/// Whether one `lean` check of a submitted file is evidence of a proof.
///
/// The exit status alone is not: Lean exits 0 on a `sorry`. A run is
/// accepted only when Lean exits 0 *and* reports no declaration that uses
/// `sorry`. No text inside the checked file can change this, so a proof
/// cannot exempt itself (the `ECHIDNA_SCAFFOLD_SORRY` hole).
fn lean_check_accepts(success: bool, stdout: &str, stderr: &str) -> bool {
    success && !lean_output_reports_sorry(stdout, stderr)
}

/// Lean 4 theorem prover backend
pub struct LeanBackend {
    /// Configuration for the Lean prover
    config: ProverConfig,
    /// Counter for generating fresh meta-variables
    meta_counter: Mutex<usize>,
    /// Cached library paths for Lake
    library_cache: Mutex<HashMap<String, PathBuf>>,
}

/// Lean 4 expression types
#[derive(Debug, Clone, PartialEq)]
pub enum LeanExpr {
    /// Variable reference
    Var(String),
    /// Constant (declared name)
    Const(String, Vec<LeanLevel>),
    /// Function application
    App(Box<LeanExpr>, Box<LeanExpr>),
    /// Lambda abstraction
    Lambda(String, Box<LeanExpr>, Box<LeanExpr>),
    /// Pi/forall type
    Pi(String, Box<LeanExpr>, Box<LeanExpr>),
    /// Let binding
    Let(String, Box<LeanExpr>, Box<LeanExpr>, Box<LeanExpr>),
    /// Sort/Type universe
    Sort(LeanLevel),
    /// Literal value
    Lit(LeanLit),
    /// Metavariable (hole)
    MVar(String),
    /// Free variable (bound)
    FVar(String),
    /// Projection from structure
    Proj(String, usize, Box<LeanExpr>),
}

/// Lean universe levels
#[derive(Debug, Clone, PartialEq)]
pub enum LeanLevel {
    Zero,
    Succ(Box<LeanLevel>),
    Max(Box<LeanLevel>, Box<LeanLevel>),
    IMax(Box<LeanLevel>, Box<LeanLevel>),
    Param(String),
    MVar(String),
}

/// Lean literal values
#[derive(Debug, Clone, PartialEq)]
pub enum LeanLit {
    Nat(u64),
    Str(String),
}

/// Lean tactic state
#[derive(Debug, Clone)]
pub struct LeanTacticState {
    /// Current goals
    goals: Vec<LeanGoal>,
    /// Proof term being constructed
    proof_term: Option<LeanExpr>,
    /// Tactic history
    history: Vec<String>,
}

/// A single goal in Lean
#[derive(Debug, Clone)]
pub struct LeanGoal {
    /// Goal identifier (metavariable name)
    id: String,
    /// Local context (hypotheses)
    context: Vec<LeanHypothesis>,
    /// Target type to prove
    target: LeanExpr,
}

/// A hypothesis in the local context
#[derive(Debug, Clone)]
pub struct LeanHypothesis {
    /// Name of the hypothesis
    name: String,
    /// Type of the hypothesis
    ty: LeanExpr,
    /// Value (for let bindings)
    value: Option<LeanExpr>,
}

impl LeanBackend {
    /// Create a new Lean 4 backend with the given configuration
    pub fn new(config: ProverConfig) -> Self {
        LeanBackend {
            config,
            meta_counter: Mutex::new(0),
            library_cache: Mutex::new(HashMap::new()),
        }
    }

    /// Get the path to the Lean executable
    fn lean_executable(&self) -> PathBuf {
        if self.config.executable.as_os_str().is_empty() {
            PathBuf::from("lean")
        } else {
            self.config.executable.clone()
        }
    }

    /// Get the path to the Lake executable
    fn lake_executable(&self) -> PathBuf {
        // Lake is typically in the same directory as Lean
        let lean_path = self.lean_executable();
        if let Some(parent) = lean_path.parent() {
            parent.join("lake")
        } else {
            PathBuf::from("lake")
        }
    }

    /// Generate a fresh metavariable name
    fn fresh_meta(&self) -> Result<String> {
        let mut counter = self
            .meta_counter
            .lock()
            .map_err(|_| anyhow!("Lean metavariable counter is poisoned"))?;
        let next = counter
            .checked_add(1)
            .ok_or_else(|| anyhow!("Lean metavariable counter exhausted"))?;
        let name = format!("?m{}", *counter);
        *counter = next;
        Ok(name)
    }

    /// Run Lean on a file and capture output
    async fn run_lean(&self, args: &[&str]) -> Result<String> {
        let run = self.run_lean_raw(args).await?;

        if !run.success {
            if !run.stderr.is_empty() {
                return Err(anyhow!("Lean error: {}", run.stderr));
            }
            if !run.stdout.is_empty() {
                return Err(anyhow!("Lean error: {}", run.stdout));
            }
            return Err(anyhow!("Lean failed with status {}", run.status));
        }

        Ok(run.stdout)
    }

    /// Run Lean and return its exit status and both output streams,
    /// whatever the status. `verify_proof` needs the streams on success
    /// too: Lean 4 exits 0 on a `sorry` and reports it only as a warning.
    async fn run_lean_raw(&self, args: &[&str]) -> Result<LeanRun> {
        let mut cmd = Command::new(self.lean_executable());
        cmd.args(&self.config.args)
            .args(args)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());

        // Lean 4 has no `-I` flag: it finds imported `.olean` files on
        // LEAN_PATH. Library paths go in front of any inherited value.
        if !self.config.library_paths.is_empty() {
            let mut paths: Vec<PathBuf> = self.config.library_paths.clone();
            if let Some(existing) = std::env::var_os("LEAN_PATH") {
                paths.extend(std::env::split_paths(&existing));
            }
            let joined = std::env::join_paths(paths)
                .context("A Lean library path cannot be joined into LEAN_PATH")?;
            cmd.env("LEAN_PATH", joined);
        }

        let output = run_without_input("Lean", &mut cmd, self.config.timeout).await?;

        Ok(LeanRun {
            success: output.status.success(),
            status: output.status.to_string(),
            stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        })
    }

    /// Check a Lean file and decide whether it is a proof: Lean must exit
    /// 0 and report no `sorry` (see [`lean_check_accepts`]).
    async fn check_lean_file(&self, path: &str) -> bool {
        match self.run_lean_raw(&[path]).await {
            Ok(run) => {
                let accepted = lean_check_accepts(run.success, &run.stdout, &run.stderr);
                if run.success && !accepted {
                    tracing::warn!(
                        file = %path,
                        "Lean exited 0 but reported a declaration that uses 'sorry'; not a proof"
                    );
                }
                accepted
            },
            Err(_) => false,
        }
    }

    /// Run Lake command
    async fn run_lake(&self, args: &[&str], cwd: Option<&PathBuf>) -> Result<String> {
        let mut cmd = Command::new(self.lake_executable());
        cmd.args(args).stdout(Stdio::piped()).stderr(Stdio::piped());

        if let Some(dir) = cwd {
            cmd.current_dir(dir);
        }

        let output = run_without_input("Lake", &mut cmd, self.config.timeout * 2).await?;

        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);

        if !output.status.success() {
            if !stderr.is_empty() {
                return Err(anyhow!("Lake error: {}", stderr));
            }
            return Err(anyhow!("Lake failed with status {}", output.status));
        }

        Ok(format!("{}{}", stdout, stderr))
    }

    /// Parse a Lean file and extract definitions
    fn parse_lean_content(&self, content: &str) -> Result<Vec<LeanDeclaration>> {
        let mut declarations = Vec::new();
        let mut remaining = content;

        while !remaining.trim().is_empty() {
            // Skip comments and whitespace
            remaining = skip_whitespace_and_comments(remaining);

            if remaining.is_empty() {
                break;
            }

            // Try to parse a declaration
            match parse_declaration(remaining) {
                Ok((rest, decl)) => {
                    declarations.push(decl);
                    remaining = rest;
                },
                Err(_) => {
                    // Skip to next line on parse error
                    if let Some(idx) = remaining.find('\n') {
                        remaining = &remaining[idx + 1..];
                    } else {
                        break;
                    }
                },
            }
        }

        Ok(declarations)
    }

    /// Convert a Lean expression to ECHIDNA Term
    fn lean_expr_to_term(&self, expr: &LeanExpr) -> Term {
        match expr {
            LeanExpr::Var(name) => Term::Var(name.clone()),
            LeanExpr::Const(name, _) => Term::Const(name.clone()),
            LeanExpr::App(f, arg) => Term::App {
                func: Box::new(self.lean_expr_to_term(f)),
                args: vec![self.lean_expr_to_term(arg)],
            },
            LeanExpr::Lambda(param, ty, body) => Term::Lambda {
                param: param.clone(),
                param_type: Some(Box::new(self.lean_expr_to_term(ty))),
                body: Box::new(self.lean_expr_to_term(body)),
            },
            LeanExpr::Pi(param, ty, body) => Term::Pi {
                param: param.clone(),
                param_type: Box::new(self.lean_expr_to_term(ty)),
                body: Box::new(self.lean_expr_to_term(body)),
            },
            LeanExpr::Let(name, ty, val, body) => Term::Let {
                name: name.clone(),
                ty: Some(Box::new(self.lean_expr_to_term(ty))),
                value: Box::new(self.lean_expr_to_term(val)),
                body: Box::new(self.lean_expr_to_term(body)),
            },
            LeanExpr::Sort(level) => match level {
                LeanLevel::Zero => Term::Type(0),
                LeanLevel::Succ(l) => {
                    if let Term::Type(n) = self.lean_level_to_term(l) {
                        Term::Type(n + 1)
                    } else {
                        Term::Sort(self.lean_level_to_usize(level))
                    }
                },
                _ => Term::Sort(self.lean_level_to_usize(level)),
            },
            LeanExpr::Lit(lit) => match lit {
                LeanLit::Nat(n) => Term::Const(n.to_string()),
                LeanLit::Str(s) => Term::Const(format!("\"{}\"", s)),
            },
            LeanExpr::MVar(name) => Term::Hole(name.clone()),
            LeanExpr::FVar(name) => Term::Var(name.clone()),
            LeanExpr::Proj(struct_name, idx, expr) => Term::App {
                func: Box::new(Term::Const(format!("{}.{}", struct_name, idx))),
                args: vec![self.lean_expr_to_term(expr)],
            },
        }
    }

    /// Convert a Lean level to a term representation
    fn lean_level_to_term(&self, level: &LeanLevel) -> Term {
        match level {
            LeanLevel::Zero => Term::Type(0),
            LeanLevel::Succ(l) => {
                if let Term::Type(n) = self.lean_level_to_term(l) {
                    Term::Type(n + 1)
                } else {
                    Term::Sort(self.lean_level_to_usize(level))
                }
            },
            _ => Term::Sort(self.lean_level_to_usize(level)),
        }
    }

    /// Convert a Lean level to usize representation
    fn lean_level_to_usize(&self, level: &LeanLevel) -> usize {
        match level {
            LeanLevel::Zero => 0,
            LeanLevel::Succ(l) => self.lean_level_to_usize(l) + 1,
            _ => 0, // Default for complex levels
        }
    }

    /// Convert an ECHIDNA Term to Lean syntax
    fn term_to_lean(&self, term: &Term) -> String {
        match term {
            Term::Var(name) => name.clone(),
            Term::Const(name) => name.clone(),
            Term::App { func, args } => {
                let args_str: Vec<String> = args.iter().map(|a| self.term_to_lean(a)).collect();
                format!("({} {})", self.term_to_lean(func), args_str.join(" "))
            },
            Term::Lambda {
                param,
                param_type,
                body,
            } => {
                if let Some(ty) = param_type {
                    format!(
                        "(fun ({} : {}) => {})",
                        param,
                        self.term_to_lean(ty),
                        self.term_to_lean(body)
                    )
                } else {
                    format!("(fun {} => {})", param, self.term_to_lean(body))
                }
            },
            Term::Pi {
                param,
                param_type,
                body,
            } => {
                format!(
                    "(∀ ({} : {}), {})",
                    param,
                    self.term_to_lean(param_type),
                    self.term_to_lean(body)
                )
            },
            Term::Sigma {
                param,
                param_type,
                body,
            } => {
                format!(
                    "(({} : {}) × {})",
                    param,
                    self.term_to_lean(param_type),
                    self.term_to_lean(body)
                )
            },
            Term::Let {
                name,
                ty,
                value,
                body,
            } => {
                if let Some(t) = ty {
                    format!(
                        "(let {} : {} := {}; {})",
                        name,
                        self.term_to_lean(t),
                        self.term_to_lean(value),
                        self.term_to_lean(body)
                    )
                } else {
                    format!(
                        "(let {} := {}; {})",
                        name,
                        self.term_to_lean(value),
                        self.term_to_lean(body)
                    )
                }
            },
            Term::Type(level) => {
                if *level == 0 {
                    "Prop".to_string()
                } else {
                    format!("Type {}", level - 1)
                }
            },
            Term::Sort(level) => format!("Sort {}", level),
            Term::Universe(level) => format!("Type {}", level),
            Term::Match {
                scrutinee,
                branches,
                ..
            } => {
                let arms_str: Vec<String> = branches
                    .iter()
                    .map(|(pat, body)| {
                        format!(
                            "| {} => {}",
                            self.pattern_to_lean(pat),
                            self.term_to_lean(body)
                        )
                    })
                    .collect();
                format!(
                    "(match {} with {})",
                    self.term_to_lean(scrutinee),
                    arms_str.join(" ")
                )
            },
            Term::Fix { name, ty, body } => {
                // Lean uses `partial def` or `termination_by` for fixpoints
                if let Some(t) = ty {
                    format!(
                        "(partial def {} : {} := {})",
                        name,
                        self.term_to_lean(t),
                        self.term_to_lean(body)
                    )
                } else {
                    format!("(partial def {} := {})", name, self.term_to_lean(body))
                }
            },
            Term::Hole(name) => {
                if name.is_empty() {
                    "_".to_string()
                } else {
                    format!("?{}", name)
                }
            },
            Term::Meta(id) => format!("?m{}", id),
            Term::ProverSpecific { data, .. } => data.to_string(),
        }
    }

    /// Convert a pattern to Lean syntax
    fn pattern_to_lean(&self, pattern: &crate::core::Pattern) -> String {
        match pattern {
            crate::core::Pattern::Wildcard => "_".to_string(),
            crate::core::Pattern::Var(name) => name.clone(),
            crate::core::Pattern::Constructor { name, args } => {
                if args.is_empty() {
                    name.clone()
                } else {
                    let args_str: Vec<String> =
                        args.iter().map(|a| self.pattern_to_lean(a)).collect();
                    format!("({} {})", name, args_str.join(" "))
                }
            },
        }
    }

    /// Convert an ECHIDNA Tactic to Lean 4 tactic syntax
    fn tactic_to_lean(&self, tactic: &Tactic) -> String {
        match tactic {
            Tactic::Apply(name) => format!("apply {}", name),
            Tactic::Intro(name) => {
                if let Some(n) = name {
                    format!("intro {}", n)
                } else {
                    "intro".to_string()
                }
            },
            Tactic::Cases(term) => format!("cases {}", self.term_to_lean(term)),
            Tactic::Induction(term) => format!("induction {}", self.term_to_lean(term)),
            Tactic::Rewrite(rule) => format!("rw [{}]", rule),
            Tactic::Simplify => "simp".to_string(),
            Tactic::Reflexivity => "rfl".to_string(),
            Tactic::Assumption => "assumption".to_string(),
            Tactic::Exact(term) => format!("exact {}", self.term_to_lean(term)),
            Tactic::Custom {
                prover,
                command,
                args,
            } => {
                if prover == "lean" || prover.is_empty() {
                    if args.is_empty() {
                        command.clone()
                    } else {
                        format!("{} {}", command, args.join(" "))
                    }
                } else {
                    format!("-- prover-specific: {} {}", command, args.join(" "))
                }
            },
        }
    }

    /// Parse tactic state from Lean output
    fn parse_tactic_state(&self, output: &str) -> Result<LeanTacticState> {
        let mut goals = Vec::new();
        let mut current_goal: Option<LeanGoal> = None;
        let mut in_goals = false;

        for line in output.lines() {
            let line = line.trim();

            if line.starts_with("⊢") || line.starts_with("|-") {
                // This is a goal target
                let target_str = line.trim_start_matches(&['⊢', '|', '-'][..]).trim();
                if let Some(goal) = current_goal.as_mut() {
                    goal.target = self.parse_lean_expr_simple(target_str)?;
                }
                in_goals = true;
            } else if line.contains(':') && in_goals && !line.starts_with("--") {
                // This might be a hypothesis
                let parts: Vec<&str> = line.splitn(2, ':').collect();
                if parts.len() == 2 {
                    let name = parts[0].trim().to_string();
                    let ty_str = parts[1].trim();
                    let ty = self.parse_lean_expr_simple(ty_str)?;
                    if let Some(goal) = current_goal.as_mut() {
                        goal.context.push(LeanHypothesis {
                            name,
                            ty,
                            value: None,
                        });
                    }
                }
            } else if line.starts_with("case ") || line.starts_with("goal ") {
                // Start of a new goal
                if let Some(goal) = current_goal.take() {
                    goals.push(goal);
                }
                let id = self.fresh_meta()?;
                current_goal = Some(LeanGoal {
                    id,
                    context: Vec::new(),
                    target: LeanExpr::MVar("unknown".to_string()),
                });
            }
        }

        // Add the last goal
        if let Some(goal) = current_goal {
            goals.push(goal);
        }

        // If no goals were found but output suggests completion
        if goals.is_empty()
            && (output.contains("no goals") || output.contains("Goals accomplished"))
        {
            return Ok(LeanTacticState {
                goals: Vec::new(),
                proof_term: None,
                history: Vec::new(),
            });
        }

        Ok(LeanTacticState {
            goals,
            proof_term: None,
            history: Vec::new(),
        })
    }

    /// Simple expression parser for tactic state output
    fn parse_lean_expr_simple(&self, input: &str) -> Result<LeanExpr> {
        nested(|| self.parse_lean_expr_simple_step(input))
    }

    fn parse_lean_expr_simple_step(&self, input: &str) -> Result<LeanExpr> {
        let input = input.trim();

        // Handle basic cases
        if input.is_empty() {
            return Ok(LeanExpr::MVar(self.fresh_meta()?));
        }

        // Check for function types
        if input.contains("→") || input.contains("->") {
            let parts: Vec<&str> = input.splitn(2, &['→', '-'][..]).collect();
            if parts.len() == 2 {
                let domain = self.parse_lean_expr_simple(parts[0])?;
                let codomain = self.parse_lean_expr_simple(parts[1].trim_start_matches('>'))?;
                return Ok(LeanExpr::Pi(
                    "_".to_string(),
                    Box::new(domain),
                    Box::new(codomain),
                ));
            }
        }

        // Check for forall
        if input.starts_with("∀") || input.starts_with("forall") {
            // Simplified: just treat as a term
            return Ok(LeanExpr::Const(input.to_string(), vec![]));
        }

        // Check for applications (multiple words)
        let parts: Vec<&str> = input.split_whitespace().collect();
        if parts.len() > 1 {
            let first = self.parse_lean_expr_simple(parts[0])?;
            let rest = self.parse_lean_expr_simple(&parts[1..].join(" "))?;
            return Ok(LeanExpr::App(Box::new(first), Box::new(rest)));
        }

        // Otherwise treat as a constant or variable
        if let Some(rest) = input.strip_prefix('?') {
            Ok(LeanExpr::MVar(rest.to_string()))
        } else if input
            .chars()
            .next()
            .map(|c| c.is_uppercase())
            .unwrap_or(false)
        {
            Ok(LeanExpr::Const(input.to_string(), vec![]))
        } else {
            Ok(LeanExpr::Var(input.to_string()))
        }
    }

    /// Build the proof state from parsed declarations and goals
    fn build_proof_state(
        &self,
        declarations: &[LeanDeclaration],
        tactic_state: &LeanTacticState,
    ) -> ProofState {
        let mut context = ProofContext::default();
        let mut theorems = Vec::new();
        let mut definitions = Vec::new();

        for decl in declarations {
            match decl {
                LeanDeclaration::Theorem {
                    name, ty, value, ..
                } => {
                    let statement = self.lean_expr_to_term(ty);
                    let _proof = value.as_ref().map(|v| self.lean_expr_to_term(v));
                    theorems.push(Theorem {
                        name: name.clone(),
                        statement,
                        proof: None, // Tactics not extracted yet
                        aspects: vec![],
                    });
                },
                LeanDeclaration::Definition {
                    name, ty, value, ..
                } => {
                    let term_ty = self.lean_expr_to_term(ty);
                    let term_val = self.lean_expr_to_term(value);
                    definitions.push(Definition {
                        name: name.clone(),
                        ty: term_ty,
                        body: term_val,
                        type_info: None,
                    });
                },
                LeanDeclaration::Axiom { name, ty, .. } => {
                    // Axioms become theorems without proofs
                    theorems.push(Theorem {
                        name: name.clone(),
                        statement: self.lean_expr_to_term(ty),
                        proof: None,
                        aspects: vec![],
                    });
                },
                LeanDeclaration::Inductive { .. } => {
                    // Handle inductive types as definitions
                },
                LeanDeclaration::Structure { .. } => {
                    // Handle structures as definitions
                },
                LeanDeclaration::Instance { .. } => {
                    // Handle instances
                },
            }
        }

        // Convert goals
        let goals: Vec<Goal> = tactic_state
            .goals
            .iter()
            .map(|g| {
                let hypotheses: Vec<Hypothesis> = g
                    .context
                    .iter()
                    .map(|h| Hypothesis {
                        name: h.name.clone(),
                        ty: self.lean_expr_to_term(&h.ty),
                        body: h.value.as_ref().map(|v| self.lean_expr_to_term(v)),
                        type_info: None,
                    })
                    .collect();

                Goal {
                    id: g.id.clone(),
                    target: self.lean_expr_to_term(&g.target),
                    hypotheses,
                }
            })
            .collect();

        context.definitions = definitions;
        context.theorems = theorems;

        ProofState {
            goals,
            context,
            proof_script: Vec::new(),
            metadata: HashMap::new(),
        }
    }
}

/// Lean declaration types
#[derive(Debug, Clone)]
pub enum LeanDeclaration {
    Theorem {
        name: String,
        ty: LeanExpr,
        value: Option<LeanExpr>,
        params: Vec<(String, LeanExpr)>,
    },
    Definition {
        name: String,
        ty: LeanExpr,
        value: LeanExpr,
        params: Vec<(String, LeanExpr)>,
    },
    Axiom {
        name: String,
        ty: LeanExpr,
        params: Vec<(String, LeanExpr)>,
    },
    Inductive {
        name: String,
        params: Vec<(String, LeanExpr)>,
        constructors: Vec<(String, LeanExpr)>,
    },
    Structure {
        name: String,
        params: Vec<(String, LeanExpr)>,
        fields: Vec<(String, LeanExpr)>,
    },
    Instance {
        name: Option<String>,
        ty: LeanExpr,
        value: LeanExpr,
    },
}

// =============================================================================
// Parser Combinators for Lean 4 Syntax
// =============================================================================

/// Skip whitespace and comments
fn skip_whitespace_and_comments(input: &str) -> &str {
    let mut remaining = input;

    loop {
        // Skip whitespace
        remaining = remaining.trim_start();

        // Skip line comments
        if remaining.starts_with("--") {
            if let Some(idx) = remaining.find('\n') {
                remaining = &remaining[idx + 1..];
                continue;
            } else {
                return "";
            }
        }

        // Skip block comments
        if remaining.starts_with("/-") {
            let mut depth = 1;
            let mut chars = remaining[2..].char_indices();
            while depth > 0 {
                match chars.next() {
                    Some((i, '/')) => {
                        if remaining
                            .get(2 + i + 1..)
                            .is_some_and(|s| s.starts_with('-'))
                        {
                            depth += 1;
                            chars.next();
                        }
                    },
                    Some((i, '-')) => {
                        if remaining
                            .get(2 + i + 1..)
                            .is_some_and(|s| s.starts_with('/'))
                        {
                            depth -= 1;
                            chars.next();
                        }
                    },
                    Some(_) => {},
                    None => return "",
                }
            }
            if let Some((i, _)) = chars.next() {
                remaining = &remaining[2 + i..];
                continue;
            } else {
                return "";
            }
        }

        break;
    }

    remaining
}

/// Parse an identifier
fn parse_identifier(input: &str) -> IResult<&str, String> {
    let (input, _) = multispace0(input)?;
    let (input, first) = alt((alpha1, tag("_"))).parse(input)?;
    let (input, rest) = take_while(|c: char| c.is_alphanumeric() || c == '_' || c == '\'')(input)?;
    Ok((input, format!("{}{}", first, rest)))
}

/// Parse a simple type expression (for declaration parsing)
fn parse_type_expr(input: &str) -> IResult<&str, LeanExpr> {
    let (input, _) = multispace0(input)?;

    // Try to find the end of the type expression
    // This is simplified and looks for := or where or end of line
    let end_markers = [":=", "where", "\n"];
    let mut end_pos = input.len();

    for marker in &end_markers {
        if let Some(pos) = input.find(marker) {
            if pos < end_pos {
                end_pos = pos;
            }
        }
    }

    let type_str = input[..end_pos].trim();
    let remaining = &input[end_pos..];

    // Parse the type string into an expression
    let expr = if type_str.is_empty() {
        LeanExpr::MVar("_".to_string())
    } else {
        // Simplified: just treat as a constant
        LeanExpr::Const(type_str.to_string(), vec![])
    };

    Ok((remaining, expr))
}

/// Parse a declaration
fn parse_declaration(input: &str) -> IResult<&str, LeanDeclaration> {
    let input = skip_whitespace_and_comments(input);

    // Try different declaration types
    alt((
        parse_theorem_decl,
        parse_def_decl,
        parse_axiom_decl,
        parse_inductive_decl,
        parse_structure_decl,
        parse_instance_decl,
    ))
    .parse(input)
}

/// Parse a theorem declaration
fn parse_theorem_decl(input: &str) -> IResult<&str, LeanDeclaration> {
    let (input, _) = multispace0(input)?;
    let (input, _) = tag("theorem")(input)?;
    let (input, _) = space1(input)?;
    let (input, name) = parse_identifier(input)?;
    let (input, _) = multispace0(input)?;

    // Parse optional parameters
    let (input, params) = parse_parameters(input)?;

    let (input, _) = multispace0(input)?;
    let (input, _) = tag(":")(input)?;
    let (input, ty) = parse_type_expr(input)?;

    // Parse optional proof
    let (input, value) = opt(preceded(
        (multispace0, tag(":="), multispace0),
        parse_proof_body,
    ))
    .parse(input)?;

    Ok((
        input,
        LeanDeclaration::Theorem {
            name,
            ty,
            value,
            params,
        },
    ))
}

/// Parse a definition
fn parse_def_decl(input: &str) -> IResult<&str, LeanDeclaration> {
    let (input, _) = multispace0(input)?;
    let (input, _) = tag("def")(input)?;
    let (input, _) = space1(input)?;
    let (input, name) = parse_identifier(input)?;
    let (input, _) = multispace0(input)?;

    let (input, params) = parse_parameters(input)?;

    let (input, _) = multispace0(input)?;
    let (input, _) = tag(":")(input)?;
    let (input, ty) = parse_type_expr(input)?;

    let (input, _) = multispace0(input)?;
    let (input, _) = tag(":=")(input)?;
    let (input, _) = multispace0(input)?;
    let (input, value) = parse_proof_body(input)?;

    Ok((
        input,
        LeanDeclaration::Definition {
            name,
            ty,
            value,
            params,
        },
    ))
}

/// Parse an axiom declaration
fn parse_axiom_decl(input: &str) -> IResult<&str, LeanDeclaration> {
    let (input, _) = multispace0(input)?;
    let (input, _) = tag("axiom")(input)?;
    let (input, _) = space1(input)?;
    let (input, name) = parse_identifier(input)?;
    let (input, _) = multispace0(input)?;

    let (input, params) = parse_parameters(input)?;

    let (input, _) = multispace0(input)?;
    let (input, _) = tag(":")(input)?;
    let (input, ty) = parse_type_expr(input)?;

    Ok((input, LeanDeclaration::Axiom { name, ty, params }))
}

/// Parse an inductive type declaration
fn parse_inductive_decl(input: &str) -> IResult<&str, LeanDeclaration> {
    let (input, _) = multispace0(input)?;
    let (input, _) = tag("inductive")(input)?;
    let (input, _) = space1(input)?;
    let (input, name) = parse_identifier(input)?;
    let (input, _) = multispace0(input)?;

    let (input, params) = parse_parameters(input)?;

    // Skip to the end of the inductive (simplified)
    let end_pos = input
        .find("\n\n")
        .or_else(|| input.find("\ninductive"))
        .or_else(|| input.find("\ndef"))
        .or_else(|| input.find("\ntheorem"))
        .unwrap_or(input.len());

    let remaining = &input[end_pos..];

    Ok((
        remaining,
        LeanDeclaration::Inductive {
            name,
            params,
            constructors: vec![],
        },
    ))
}

/// Parse a structure declaration
fn parse_structure_decl(input: &str) -> IResult<&str, LeanDeclaration> {
    let (input, _) = multispace0(input)?;
    let (input, _) = tag("structure")(input)?;
    let (input, _) = space1(input)?;
    let (input, name) = parse_identifier(input)?;
    let (input, _) = multispace0(input)?;

    let (input, params) = parse_parameters(input)?;

    // Skip to end of structure (simplified)
    let end_pos = input
        .find("\n\n")
        .or_else(|| input.find("\nstructure"))
        .or_else(|| input.find("\ndef"))
        .or_else(|| input.find("\ntheorem"))
        .unwrap_or(input.len());

    let remaining = &input[end_pos..];

    Ok((
        remaining,
        LeanDeclaration::Structure {
            name,
            params,
            fields: vec![],
        },
    ))
}

/// Parse an instance declaration
fn parse_instance_decl(input: &str) -> IResult<&str, LeanDeclaration> {
    let (input, _) = multispace0(input)?;
    let (input, _) = tag("instance")(input)?;
    let (input, _) = multispace0(input)?;

    // Optional name
    let (input, name) = opt(terminated(parse_identifier, multispace0)).parse(input)?;

    let (input, _) = tag(":")(input)?;
    let (input, ty) = parse_type_expr(input)?;

    let (input, _) = multispace0(input)?;
    let (input, _) = tag(":=")(input)?;
    let (input, _) = multispace0(input)?;
    let (input, value) = parse_proof_body(input)?;

    Ok((input, LeanDeclaration::Instance { name, ty, value }))
}

/// Parse parameters (simplified)
fn parse_parameters(input: &str) -> IResult<&str, Vec<(String, LeanExpr)>> {
    let mut params = Vec::new();
    let mut remaining = input;

    loop {
        let trimmed = remaining.trim_start();

        // Check for parameter groups
        if trimmed.starts_with('(') || trimmed.starts_with('{') || trimmed.starts_with('[') {
            // Find matching close
            let mut depth = 1;
            let mut end_idx = 0;
            for (i, c) in trimmed[1..].char_indices() {
                if c == '(' || c == '{' || c == '[' {
                    depth += 1;
                } else if c == ')' || c == '}' || c == ']' {
                    depth -= 1;
                    if depth == 0 {
                        end_idx = i + 1;
                        break;
                    }
                }
            }

            if end_idx == 0 {
                break; // never closed
            }

            // Parse the parameter content (simplified)
            let param_content = &trimmed[1..end_idx];
            if let Some(colon_pos) = param_content.find(':') {
                let name = param_content[..colon_pos].trim().to_string();
                let ty_str = param_content[colon_pos + 1..].trim();
                params.push((name, LeanExpr::Const(ty_str.to_string(), vec![])));
            }

            remaining = &trimmed[end_idx + 1..];
        } else {
            break;
        }
    }

    Ok((remaining, params))
}

/// Parse a proof body (simplified - just captures until next declaration or end)
fn parse_proof_body(input: &str) -> IResult<&str, LeanExpr> {
    let input = input.trim_start();

    // Check for tactic proof
    if input.starts_with("by") {
        // Find end of tactic block
        let end_pos = find_proof_end(input);
        let proof_content = &input[..end_pos];
        let remaining = &input[end_pos..];
        return Ok((
            remaining,
            LeanExpr::Const(proof_content.to_string(), vec![]),
        ));
    }

    // Term-mode proof
    let end_pos = find_proof_end(input);
    let proof_content = input[..end_pos].trim();
    let remaining = &input[end_pos..];

    Ok((
        remaining,
        LeanExpr::Const(proof_content.to_string(), vec![]),
    ))
}

/// Find the end of a proof body
fn find_proof_end(input: &str) -> usize {
    // Look for next top-level declaration or double newline
    let markers = [
        "\ntheorem",
        "\ndef",
        "\naxiom",
        "\ninductive",
        "\nstructure",
        "\ninstance",
        "\n\n",
    ];

    let mut min_pos = input.len();
    for marker in &markers {
        if let Some(pos) = input.find(marker) {
            if pos < min_pos {
                min_pos = pos;
            }
        }
    }

    min_pos
}

// =============================================================================
// ProverBackend Implementation
// =============================================================================

#[async_trait]
impl ProverBackend for LeanBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Lean
    }

    async fn version(&self) -> Result<String> {
        let output = self.run_lean(&["--version"]).await?;
        Ok(output.trim().to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        // First, try to check the file with Lean
        let path_str = path.to_string_lossy();
        let output = self.run_lean(&["--run", &path_str]).await;

        // Read the file content for parsing
        let content = super::bounded_read_proof_file(&path)
            .await
            .context("Failed to read Lean file")?;

        // Parse declarations
        let declarations = self.parse_lean_content(&content)?;

        // Extract tactic state from output if available
        let tactic_state = match output {
            Ok(out) => self
                .parse_tactic_state(&out)
                .unwrap_or_else(|_| LeanTacticState {
                    goals: Vec::new(),
                    proof_term: None,
                    history: Vec::new(),
                }),
            Err(_) => LeanTacticState {
                goals: Vec::new(),
                proof_term: None,
                history: Vec::new(),
            },
        };

        let mut state = self.build_proof_state(&declarations, &tactic_state);
        state.metadata.insert(
            "lean_source".to_string(),
            serde_json::Value::String(content.clone()),
        );
        state.metadata.insert(
            "source_path".to_string(),
            serde_json::Value::String(path.to_string_lossy().into_owned()),
        );

        Ok(state)
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        // Parse declarations from the content
        let declarations = self.parse_lean_content(content)?;

        // Create a temporary file and check it with Lean
        let temp_dir = std::env::temp_dir();
        let temp_file = temp_dir.join(format!("echidna_lean_{}.lean", crate::ids::temp_token()));

        tokio::fs::write(&temp_file, content)
            .await
            .context("Failed to write temporary file")?;

        let output = self
            .run_lean(&["--run", &temp_file.to_string_lossy()])
            .await;

        // Clean up
        let _ = tokio::fs::remove_file(&temp_file).await;

        let tactic_state = match output {
            Ok(out) => self
                .parse_tactic_state(&out)
                .unwrap_or_else(|_| LeanTacticState {
                    goals: Vec::new(),
                    proof_term: None,
                    history: Vec::new(),
                }),
            Err(_) => LeanTacticState {
                goals: Vec::new(),
                proof_term: None,
                history: Vec::new(),
            },
        };

        let mut state = self.build_proof_state(&declarations, &tactic_state);
        state.metadata.insert(
            "lean_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        Ok(state)
    }

    async fn apply_tactic(&self, state: &ProofState, tactic: &Tactic) -> Result<TacticResult> {
        if state.goals.is_empty() {
            return Ok(TacticResult::Error("No goals to prove".to_string()));
        }

        // Generate Lean code that applies the tactic
        let lean_tactic = self.tactic_to_lean(tactic);
        let goal = &state.goals[0];

        // Build a Lean file that uses the tactic
        let mut lean_code = String::new();
        lean_code.push_str("-- Generated by ECHIDNA\n\n");

        // Add hypotheses as variables
        for hyp in &goal.hypotheses {
            lean_code.push_str(&format!(
                "variable ({} : {})\n",
                hyp.name,
                self.term_to_lean(&hyp.ty)
            ));
        }

        // State the goal as a theorem closed by the tactic alone. Lean accepts
        // the file only if the tactic proves the goal, and otherwise lists the
        // goals the tactic leaves.
        lean_code.push_str(&format!(
            "\ntheorem _echidna_goal : {} := by\n  {}\n",
            self.term_to_lean(&goal.target),
            lean_tactic
        ));

        if let Some(option) = lean_silencing_option(&lean_code) {
            return Ok(TacticResult::Error(format!(
                "Tactic turns a check off: {option}"
            )));
        }

        // Write to temp file and check
        let temp_dir = std::env::temp_dir();
        let temp_file = temp_dir.join(format!("echidna_tactic_{}.lean", crate::ids::temp_token()));

        tokio::fs::write(&temp_file, &lean_code)
            .await
            .context("Failed to write temporary file")?;

        let result = self.run_lean_raw(&[&temp_file.to_string_lossy()]).await;

        // Clean up
        let _ = tokio::fs::remove_file(&temp_file).await;

        let run = match result {
            Ok(run) => run,
            Err(e) => return Ok(TacticResult::Error(format!("Tactic failed: {}", e))),
        };
        let mut new_state = state.clone();
        new_state.goals.remove(0);
        new_state.proof_script.push(tactic.clone());

        if lean_check_accepts(run.success, &run.stdout, &run.stderr) {
            if new_state.goals.is_empty() {
                return Ok(TacticResult::QED);
            }
            return Ok(TacticResult::Success(new_state));
        }
        let report = format!("{}\n{}", run.stdout, run.stderr);
        match lean_unsolved_goals(&report) {
            Some(left) => {
                new_state.goals.splice(0..0, left);
                Ok(TacticResult::Success(new_state))
            },
            None => Ok(TacticResult::Error(format!(
                "Tactic failed: {}",
                super::verdict::excerpt(&report)
            ))),
        }
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // Prefer the original .lean file — the Term IR round-trip loses
        // tactic structure that Lean's elaborator depends on.
        // Either way the verdict is `check_lean_file`: exit 0 with no
        // "declaration uses 'sorry'" report.
        if state.metadata.contains_key("lean_source") {
            let source = super::verdict::required_source("Lean", state, "lean_source")?;
            if let Some(option) = lean_silencing_option(source) {
                tracing::warn!(option, "Lean source turns a check off; not a proof");
                return Ok(false);
            }
        }
        if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
            return Ok(self.check_lean_file(path).await);
        }
        if let Some(source) = state.metadata.get("lean_source").and_then(|v| v.as_str()) {
            let temp_file = std::env::temp_dir().join(format!(
                "echidna_lean_verify_{}.lean",
                crate::ids::temp_token()
            ));
            tokio::fs::write(&temp_file, source)
                .await
                .context("Failed to write temporary file")?;
            let accepted = self.check_lean_file(&temp_file.to_string_lossy()).await;
            let _ = tokio::fs::remove_file(&temp_file).await;
            return Ok(accepted);
        }

        // No tactic leaves a state without goals (closing the last one is
        // `TacticResult::QED`), so this state never stated anything.
        if state.goals.is_empty() {
            return Err(anyhow!("Lean: no Lean source and no goal to check"));
        }

        // Without Lean source, the remaining goals can only be exported as
        // comments next to sorry-stubbed theorems. Lean would accept that
        // file without checking any goal, so it is not evidence: report
        // the state as unverified.
        Ok(false)
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        let mut output = String::new();

        // Header
        output.push_str("-- Generated by ECHIDNA\n");
        output.push_str("-- Lean 4 Proof Export\n\n");

        // Export definitions
        for def in &state.context.definitions {
            output.push_str(&format!(
                "def {} : {} := {}\n\n",
                def.name,
                self.term_to_lean(&def.ty),
                self.term_to_lean(&def.body)
            ));
        }

        // Export theorems. Exported theorems with no Lean rendering get a
        // sorry-stubbed body so the file type-checks. The marker labels
        // the stub as generated; it is still a hole, and a file carrying
        // it is refused by the axiom tracker and by `verify_proof`.
        for thm in &state.context.theorems {
            if thm.proof.is_some() {
                output.push_str(&format!(
                    "theorem {} : {} := by\n  sorry -- ECHIDNA_SCAFFOLD_SORRY\n\n",
                    thm.name,
                    self.term_to_lean(&thm.statement),
                ));
            } else {
                output.push_str(&format!(
                    "axiom {} : {}\n\n",
                    thm.name,
                    self.term_to_lean(&thm.statement)
                ));
            }
        }

        // Export remaining goals as sorrys
        for goal in &state.goals {
            output.push_str(&format!(
                "-- Goal {}: {}\n",
                goal.id,
                self.term_to_lean(&goal.target)
            ));
            output.push_str("-- Hypotheses:\n");
            for hyp in &goal.hypotheses {
                output.push_str(&format!(
                    "--   {} : {}\n",
                    hyp.name,
                    self.term_to_lean(&hyp.ty)
                ));
            }
            output.push('\n');
        }

        Ok(output)
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        if state.goals.is_empty() {
            return Ok(Vec::new());
        }

        let goal = &state.goals[0];
        let mut suggestions = Vec::new();

        // Analyze the goal to suggest appropriate tactics
        let target = &goal.target;

        // Check for function types (suggest intro)
        if matches!(target, Term::Pi { .. } | Term::Lambda { .. }) {
            suggestions.push(Tactic::Intro(None));
        }

        // Check for equality (suggest rfl or simp)
        if let Term::App { func, .. } = target {
            if let Term::Const(name) = func.as_ref() {
                if name == "Eq" || name == "=" {
                    suggestions.push(Tactic::Reflexivity);
                    suggestions.push(Tactic::Simplify);
                }
            }
        }

        // Check for conjunction (suggest constructor via Custom)
        if let Term::App { func, .. } = target {
            if let Term::Const(name) = func.as_ref() {
                if name == "And" || name == "∧" {
                    suggestions.push(Tactic::Custom {
                        prover: "lean".to_string(),
                        command: "constructor".to_string(),
                        args: vec![],
                    });
                }
            }
        }

        // Check for disjunction (suggest left or right)
        if let Term::App { func, .. } = target {
            if let Term::Const(name) = func.as_ref() {
                if name == "Or" || name == "∨" {
                    suggestions.push(Tactic::Custom {
                        prover: "lean".to_string(),
                        command: "left".to_string(),
                        args: vec![],
                    });
                    suggestions.push(Tactic::Custom {
                        prover: "lean".to_string(),
                        command: "right".to_string(),
                        args: vec![],
                    });
                }
            }
        }

        // Check hypotheses for applicable terms
        for hyp in &goal.hypotheses {
            // Suggest apply for function hypotheses that might help
            if matches!(&hyp.ty, Term::Pi { .. }) {
                suggestions.push(Tactic::Apply(hyp.name.clone()));
            }

            // Suggest cases for inductive hypotheses
            if let Term::App { func, .. } = &hyp.ty {
                if let Term::Const(name) = func.as_ref() {
                    if name == "Or" || name == "∨" || name == "Sum" || name == "Bool" {
                        suggestions.push(Tactic::Cases(Term::Var(hyp.name.clone())));
                    }
                }
            }

            // Suggest exact if hypothesis matches goal
            if hyp.ty == *target {
                suggestions.push(Tactic::Exact(Term::Var(hyp.name.clone())));
            }
        }

        // Always include some common tactics
        suggestions.push(Tactic::Assumption);
        suggestions.push(Tactic::Simplify);
        suggestions.push(Tactic::Custom {
            prover: "lean".to_string(),
            command: "decide".to_string(),
            args: vec![],
        });
        suggestions.push(Tactic::Custom {
            prover: "lean".to_string(),
            command: "ring".to_string(),
            args: vec![],
        });
        suggestions.push(Tactic::Custom {
            prover: "lean".to_string(),
            command: "omega".to_string(),
            args: vec![],
        });

        // Deduplicate before handing off to GNN augmentation
        suggestions.dedup();

        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "lean", suggestions, limit)
                .await,
        )
    }

    async fn search_theorems(&self, pattern: &str) -> Result<Vec<String>> {
        // Use Lean's #check command to search for matching theorems
        let search_code = format!("#check @{}\n", pattern.replace('*', "_"));

        let temp_dir = std::env::temp_dir();
        let temp_file = temp_dir.join(format!("echidna_search_{}.lean", crate::ids::temp_token()));

        tokio::fs::write(&temp_file, &search_code)
            .await
            .context("Failed to write temporary file")?;

        let result = self
            .run_lean(&["--run", &temp_file.to_string_lossy()])
            .await;

        let _ = tokio::fs::remove_file(&temp_file).await;

        match result {
            Ok(output) => {
                let matches: Vec<String> = output
                    .lines()
                    .filter(|line| !line.trim().is_empty() && !line.starts_with("--"))
                    .map(|s| s.to_string())
                    .collect();
                Ok(matches)
            },
            Err(_) => Ok(Vec::new()),
        }
    }

    fn config(&self) -> &ProverConfig {
        &self.config
    }

    fn set_config(&mut self, config: ProverConfig) {
        self.config = config;
    }
}

// =============================================================================
// Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deep_goals_are_refused() {
        let backend = LeanBackend::new(ProverConfig::default());
        for text in ["x -> ".repeat(20_000) + "x", "x ".repeat(20_000)] {
            let error = backend
                .parse_lean_expr_simple(&text)
                .unwrap_err()
                .to_string();
            assert!(error.contains("levels deep"), "{error}");
        }
        assert!(backend.parse_lean_expr_simple("Nat -> Nat").is_ok());
    }

    /// The audit's proof of `False` (2026-12-24, F1).
    const POC_SCAFFOLD_FALSE: &str =
        "theorem echidna_poc_false : False := by\n  sorry -- ECHIDNA_SCAFFOLD_SORRY\n";

    /// What Lean 4.13.0 printed for that file: one line on stdout, nothing
    /// on stderr, exit status 0.
    const LEAN_4_13_SORRY_STDOUT: &str = "scaffold.lean:1:8: warning: declaration uses 'sorry'\n";

    /// Regression: Lean exits 0 on a `sorry`, so exit 0 alone must not be
    /// read as a proof.
    #[test]
    fn exit_zero_with_a_sorry_warning_is_not_a_proof() {
        assert!(lean_output_reports_sorry(LEAN_4_13_SORRY_STDOUT, ""));
        assert!(!lean_check_accepts(true, LEAN_4_13_SORRY_STDOUT, ""));
        // The same report on stderr counts as well.
        assert!(!lean_check_accepts(true, "", LEAN_4_13_SORRY_STDOUT));
        // Among other messages, too.
        let mixed = format!("a.lean:3:0: warning: unused variable `h`\n{LEAN_4_13_SORRY_STDOUT}");
        assert!(!lean_check_accepts(true, &mixed, ""));
    }

    #[test]
    fn clean_exit_zero_is_accepted_and_failure_is_not() {
        assert!(lean_check_accepts(true, "", ""));
        assert!(lean_check_accepts(
            true,
            "a.lean:3:0: warning: unused variable `h`\n",
            ""
        ));
        assert!(!lean_check_accepts(false, "", ""));
        assert!(!lean_check_accepts(
            false,
            "a.lean:1:0: error: unknown identifier\n",
            ""
        ));
    }

    /// The backend's own verdict, through `verify_proof`, with a stand-in
    /// `lean` that prints the captured Lean 4.13.0 output and exits 0. No
    /// Lean binary is needed.
    #[cfg(unix)]
    #[tokio::test]
    async fn verify_proof_refuses_a_marked_sorry_when_lean_exits_zero() -> Result<()> {
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir()?;
        // Each stand-in prints the contents of a file to stdout, then exits 0.
        let fake = |name: &str, stdout: &str| -> Result<PathBuf> {
            let text = dir.path().join(format!("{name}.out"));
            std::fs::write(&text, stdout)?;
            let exe = dir.path().join(name);
            std::fs::write(
                &exe,
                format!("#!/bin/sh\ncat '{}'\nexit 0\n", text.display()),
            )?;
            std::fs::set_permissions(&exe, std::fs::Permissions::from_mode(0o755))?;
            Ok(exe)
        };
        let warns = fake("lean-warns", LEAN_4_13_SORRY_STDOUT)?;
        let silent = fake("lean-silent", "")?;

        let backend_with = |exe: PathBuf| {
            LeanBackend::new(ProverConfig {
                executable: exe,
                ..ProverConfig::default()
            })
        };

        let backend = backend_with(warns);
        let state = backend.parse_string(POC_SCAFFOLD_FALSE).await?;
        assert!(
            !backend.verify_proof(&state).await?,
            "a proof Lean reports as using 'sorry' was accepted"
        );
        assert!(!backend.check(&state).await?.is_proved());

        // Control: the same file, with a Lean that reports nothing, is
        // accepted, so the refusal above comes from the sorry report.
        let backend = backend_with(silent);
        let state = backend.parse_string(POC_SCAFFOLD_FALSE).await?;
        assert!(backend.verify_proof(&state).await?);
        Ok(())
    }

    #[test]
    fn test_lean_backend_creation() {
        let config = ProverConfig::default();
        let backend = LeanBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::Lean);
    }

    #[test]
    fn test_tactic_to_lean() {
        let config = ProverConfig::default();
        let backend = LeanBackend::new(config);

        assert_eq!(backend.tactic_to_lean(&Tactic::Reflexivity), "rfl");
        assert_eq!(backend.tactic_to_lean(&Tactic::Simplify), "simp");
        assert_eq!(backend.tactic_to_lean(&Tactic::Assumption), "assumption");
        assert_eq!(
            backend.tactic_to_lean(&Tactic::Intro(Some("x".to_string()))),
            "intro x"
        );
        assert_eq!(
            backend.tactic_to_lean(&Tactic::Apply("foo".to_string())),
            "apply foo"
        );
        assert_eq!(
            backend.tactic_to_lean(&Tactic::Rewrite("lemma".to_string())),
            "rw [lemma]"
        );
    }

    #[test]
    fn test_term_to_lean() {
        let config = ProverConfig::default();
        let backend = LeanBackend::new(config);

        // Variable
        let var = Term::Var("x".to_string());
        assert_eq!(backend.term_to_lean(&var), "x");

        // Constant
        let constant = Term::Const("Nat".to_string());
        assert_eq!(backend.term_to_lean(&constant), "Nat");

        // Application
        let app = Term::App {
            func: Box::new(Term::Const("f".to_string())),
            args: vec![Term::Var("x".to_string())],
        };
        assert_eq!(backend.term_to_lean(&app), "(f x)");

        // Type
        let ty = Term::Type(0);
        assert_eq!(backend.term_to_lean(&ty), "Prop");

        let ty1 = Term::Type(1);
        assert_eq!(backend.term_to_lean(&ty1), "Type 0");
    }

    #[test]
    fn test_parse_lean_content() {
        let config = ProverConfig::default();
        let backend = LeanBackend::new(config);

        let content = r#"
        -- A simple theorem
        theorem add_comm (n m : Nat) : n + m = m + n := by
          induction n with
          | zero => simp
          | succ n ih => simp [ih]
        "#;

        let declarations = backend.parse_lean_content(content).unwrap();
        assert!(!declarations.is_empty());
    }

    #[test]
    fn test_fresh_meta() {
        let config = ProverConfig::default();
        let backend = LeanBackend::new(config);

        let m1 = backend.fresh_meta().unwrap();
        let m2 = backend.fresh_meta().unwrap();
        let m3 = backend.fresh_meta().unwrap();

        assert_eq!(m1, "?m0");
        assert_eq!(m2, "?m1");
        assert_eq!(m3, "?m2");
    }

    #[test]
    fn test_fresh_meta_rejects_poison_and_exhaustion() {
        let poisoned = LeanBackend::new(ProverConfig::default());
        let outcome = std::panic::catch_unwind(|| {
            let _guard = poisoned
                .meta_counter
                .lock()
                .expect("initially healthy lock");
            panic!("deliberate poison regression fixture");
        });
        assert!(outcome.is_err());
        assert!(poisoned.fresh_meta().is_err());

        let exhausted = LeanBackend::new(ProverConfig::default());
        *exhausted.meta_counter.lock().unwrap() = usize::MAX;
        assert!(exhausted.fresh_meta().is_err());
        assert_eq!(*exhausted.meta_counter.lock().unwrap(), usize::MAX);
    }

    #[test]
    fn test_lean_expr_to_term() {
        let config = ProverConfig::default();
        let backend = LeanBackend::new(config);

        // Variable
        let var = LeanExpr::Var("x".to_string());
        assert!(matches!(backend.lean_expr_to_term(&var), Term::Var(_)));

        // Constant
        let constant = LeanExpr::Const("Nat".to_string(), vec![]);
        assert!(matches!(
            backend.lean_expr_to_term(&constant),
            Term::Const(_)
        ));

        // Metavariable
        let mvar = LeanExpr::MVar("m0".to_string());
        assert!(matches!(backend.lean_expr_to_term(&mvar), Term::Hole(_)));

        // Sort
        let sort = LeanExpr::Sort(LeanLevel::Zero);
        assert!(matches!(backend.lean_expr_to_term(&sort), Term::Type(0)));
    }

    #[test]
    fn test_skip_whitespace_and_comments() {
        let input = "  -- comment\n  theorem";
        let result = skip_whitespace_and_comments(input);
        assert!(result.starts_with("theorem"));

        let input2 = "  /- block -/ def";
        let result2 = skip_whitespace_and_comments(input2);
        assert!(result2.starts_with("def"));
    }

    /// `(source, proved)`. Real Lean 4.24.0 exits 0, silently, on every row.
    const VERDICT_SOURCES: &[(&str, bool)] = &[
        ("theorem t : 1 = 1 := rfl\n", true),
        (
            "set_option warn.sorry false\ntheorem t : 1 = 2 := by sorry\n",
            false,
        ),
        (
            "set_option «warn».sorry false in\ntheorem t : 1 = 2 := by sorry\n",
            false,
        ),
        ("", false),
    ];

    /// Run `verify_proof` on each row with a stand-in prover that exits 0.
    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_exit_zero_is_not_enough() {
        let dir = tempfile::tempdir().unwrap();
        let exe = dir.path().join("prover");
        super::super::test_fixture::write_executable(&exe, "#!/bin/sh\nexit 0\n");
        let backend = LeanBackend::new(ProverConfig {
            executable: exe,
            timeout: 10,
            ..ProverConfig::default()
        });
        for (source, want) in VERDICT_SOURCES {
            let state = backend.parse_string(source).await.unwrap();
            let got = backend.verify_proof(&state).await.unwrap_or(false);
            assert_eq!(got, *want, "from a string: {source:?}");
            let file = dir.path().join("Check.lean");
            std::fs::write(&file, source).unwrap();
            let state = backend.parse_file(file).await.unwrap();
            let got = backend.verify_proof(&state).await.unwrap_or(false);
            assert_eq!(got, *want, "from a file: {source:?}");
        }
        // States without source: nothing stated, and one or two open goals.
        let goal = |name: &str| Goal {
            id: name.to_string(),
            target: Term::Const(name.to_string()),
            hypotheses: vec![],
        };
        for goals in [vec![], vec![goal("a")], vec![goal("a"), goal("b")]] {
            let state = ProofState {
                goals,
                ..ProofState::default()
            };
            assert!(!backend.verify_proof(&state).await.unwrap_or(false));
        }
    }

    /// Reports copied from real Lean 4.15.0 runs.
    #[test]
    fn verdict_unsolved_goals_stay_open() {
        let two = "a.lean:1:42: error: unsolved goals\ncase left\n⊢ 1 = 1\n\ncase right\nx y : Nat\n⊢ ∀ (n : Nat), n = n\n";
        let goals = lean_unsolved_goals(two).unwrap();
        assert_eq!(goals.len(), 2);
        assert_eq!(goals[0].target, Term::Const("1 = 1".to_string()));
        assert_eq!(goals[1].hypotheses.len(), 2);
        let failed = "a.lean:2:2: error: tactic 'rfl' failed, the left-hand side\n  1\n⊢ 1 = 2\n";
        assert!(lean_unsolved_goals(failed).is_none());
        assert!(lean_unsolved_goals("").is_none());
    }

    /// The old code ran the tactic with `sorry` after it and answered QED
    /// whenever Lean printed no goals, which was always. Each script below
    /// answers as Lean 4.15.0 does.
    #[cfg(unix)]
    #[tokio::test]
    async fn verdict_a_tactic_proves_only_what_lean_accepts() {
        async fn run(script: &str, goals: usize) -> TacticResult {
            let dir = tempfile::tempdir().unwrap();
            let executable = dir.path().join("lean");
            crate::provers::test_fixture::write_executable(
                &executable,
                &format!("#!/bin/sh\ngrep -q sorry \"$1\" && exit 0\n{script}\n"),
            );
            let backend = LeanBackend::new(ProverConfig {
                executable,
                timeout: 10,
                ..Default::default()
            });
            let mut state = ProofState::default();
            for i in 0..goals {
                state.goals.push(Goal {
                    id: format!("g{i}"),
                    target: Term::Const("1 = 2".to_string()),
                    hypotheses: vec![],
                });
            }
            backend
                .apply_tactic(&state, &Tactic::Reflexivity)
                .await
                .unwrap()
        }
        let fails = "echo \"a.lean:2:2: error: tactic 'rfl' failed\"; exit 1";
        assert!(matches!(run(fails, 1).await, TacticResult::Error(_)));
        assert!(matches!(run("exit 0", 1).await, TacticResult::QED));
        let TacticResult::Success(rest) = run("exit 0", 2).await else {
            panic!("one of two goals is still open");
        };
        assert_eq!(rest.goals.len(), 1);
        let open = "printf 'a.lean:2:2: error: unsolved goals\\n\\342\\212\\242 1 = 1\\n'; exit 1";
        let TacticResult::Success(rest) = run(open, 2).await else {
            panic!("the tactic left a goal");
        };
        assert_eq!(rest.goals.len(), 2);
    }
}
