// SPDX-FileCopyrightText: 2025 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

#![allow(dead_code)]

//! Mizar theorem prover backend implementation
//!
//! Mizar is a Tier 2 prover (complexity 3/5) with natural-language-like syntax.
//! It features the Mizar Mathematical Library (MML), one of the largest collections
//! of formalized mathematics.
//!
//! Key features:
//! - Natural language proof style (let, assume, thus, per cases)
//! - Environ sections for article dependencies
//! - MML (Mizar Mathematical Library) integration
//! - Multi-phase verification (accommodation, analyzer)
//! - Extensive library of formalized mathematics

use super::process::{version_limit, OutputWithin};
use super::sandbox::Scratch;
use anyhow::{anyhow, Context, Result};
use async_trait::async_trait;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::time::Duration;
use tokio::fs;

use crate::core::{
    Context as ProofContext, Definition, Goal, Hypothesis, ProofState, Tactic, TacticResult, Term,
    Theorem,
};
use crate::nesting::nested;
use crate::provers::{verdict, ProverBackend, ProverConfig, ProverKind};

/// Mizar prover backend
pub struct MizarBackend {
    config: ProverConfig,
    mml_path: PathBuf,
}

impl MizarBackend {
    /// Create a new Mizar backend
    pub fn new(config: ProverConfig) -> Self {
        let mml_path = std::env::var("MIZFILES")
            .map(PathBuf::from)
            .unwrap_or_else(|_| PathBuf::from("/usr/local/share/mizar"));

        MizarBackend { config, mml_path }
    }

    /// Set the MML (Mizar Mathematical Library) path
    pub fn with_mml_path(mut self, path: PathBuf) -> Self {
        self.mml_path = path;
        self
    }

    /// Parse a Mizar article from string content
    fn parse_article(&self, content: &str) -> Result<MizarArticle> {
        let mut parser = MizarParser::new(content);
        parser.parse()
    }

    /// Run Mizar verifier on a file
    async fn verify_file(&self, path: &Path) -> Result<MizarVerificationResult> {
        // Mizar verification is a two-phase process:
        // 1. Accommodation (mizf) - processes environ directives
        // 2. Analyzer (verifier) - type checks and verifies proofs

        // Phase 1: Accommodation
        let mizf_output = self.run_mizf(path).await?;
        if !mizf_output.success {
            return Ok(MizarVerificationResult {
                success: false,
                errors: mizf_output.errors,
                warnings: mizf_output.warnings,
            });
        }

        // Phase 2: Verification
        let verifier_output = self.run_verifier(path).await?;

        Ok(MizarVerificationResult {
            success: verifier_output.success,
            errors: verifier_output.errors,
            warnings: verifier_output.warnings,
        })
    }

    /// Run mizf (accommodation phase)
    async fn run_mizf(&self, path: &Path) -> Result<MizarPhaseOutput> {
        let mizf_path = self
            .config
            .executable
            .parent()
            .unwrap_or_else(|| Path::new("/usr/local/bin"))
            .join("mizf");

        let output = self
            .config
            .command(&mizf_path)
            .arg(path)
            .env("MIZFILES", &self.mml_path)
            .output_within(self.config.timeout)
            .await
            .context("Failed to run mizf")?;

        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);

        let (errors, warnings) = self.parse_mizar_messages(&stdout, &stderr);

        Ok(MizarPhaseOutput {
            success: output.status.success() && errors.is_empty(),
            errors,
            warnings,
        })
    }

    /// Run verifier (verification phase)
    async fn run_verifier(&self, path: &Path) -> Result<MizarPhaseOutput> {
        let verifier_path = self
            .config
            .executable
            .parent()
            .unwrap_or_else(|| Path::new("/usr/local/bin"))
            .join("verifier");

        // An error file left by an earlier run must not speak for this one.
        let error_path = path.with_extension("err");
        match fs::remove_file(&error_path).await {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                return Err(e).context("Failed to remove the old Mizar error file");
            },
            _ => {},
        }

        let output = self
            .config
            .command(&verifier_path)
            .arg(path)
            .env("MIZFILES", &self.mml_path)
            .output_within(self.config.timeout)
            .await
            .context("Failed to run verifier")?;

        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);

        let (errors, warnings) = self.parse_mizar_messages(&stdout, &stderr);
        let error_file = fs::read_to_string(&error_path).await.ok();
        let accepted = verifier_accepted(&stdout, error_file.as_deref());

        Ok(MizarPhaseOutput {
            success: output.status.success() && accepted && errors.is_empty(),
            errors,
            warnings,
        })
    }

    /// Parse Mizar error and warning messages
    fn parse_mizar_messages(&self, stdout: &str, stderr: &str) -> (Vec<MizarError>, Vec<String>) {
        let mut errors = Vec::new();
        let mut warnings = Vec::new();

        for line in stdout.lines().chain(stderr.lines()) {
            if line.contains("error") || line.starts_with('*') {
                if let Some(error) = self.parse_error_line(line) {
                    errors.push(error);
                }
            } else if line.contains("warning") {
                warnings.push(line.to_string());
            }
        }

        (errors, warnings)
    }

    /// Parse a single error line
    fn parse_error_line(&self, line: &str) -> Option<MizarError> {
        if line.starts_with('*') {
            let parts: Vec<&str> = line.split_whitespace().collect();
            if parts.len() >= 4 {
                return Some(MizarError {
                    line: parts[1].parse().ok()?,
                    column: parts[2].parse().ok()?,
                    code: parts[3].to_string(),
                    message: parts[4..].join(" "),
                });
            }
        }

        let parts: Vec<&str> = line.splitn(4, ':').collect();
        if parts.len() == 4 {
            return Some(MizarError {
                line: parts[1].trim().parse().ok()?,
                column: parts[2].trim().parse().ok()?,
                code: String::new(),
                message: parts[3].trim().to_string(),
            });
        }

        None
    }

    /// Convert Mizar term to universal Term
    fn mizar_to_term(&self, mizar_term: &MizarTerm) -> Result<Term> {
        match mizar_term {
            MizarTerm::Variable(name) => Ok(Term::Var(name.clone())),
            MizarTerm::Constant(name) => Ok(Term::Const(name.clone())),
            MizarTerm::Application { func, args } => {
                let func_term = Box::new(self.mizar_to_term(func)?);
                let arg_terms: Result<Vec<Term>> =
                    args.iter().map(|a| self.mizar_to_term(a)).collect();
                Ok(Term::App {
                    func: func_term,
                    args: arg_terms?,
                })
            },
            MizarTerm::Quantifier {
                kind,
                var,
                var_type,
                body,
            } => {
                let var_type_term = self.mizar_to_term(var_type)?;
                let body_term = self.mizar_to_term(body)?;

                match kind {
                    QuantifierKind::ForAll => Ok(Term::Pi {
                        param: var.clone(),
                        param_type: Box::new(var_type_term),
                        body: Box::new(body_term),
                    }),
                    QuantifierKind::Exists => Ok(Term::App {
                        func: Box::new(Term::Const("Exists".to_string())),
                        args: vec![Term::Lambda {
                            param: var.clone(),
                            param_type: Some(Box::new(var_type_term)),
                            body: Box::new(body_term),
                        }],
                    }),
                }
            },
            MizarTerm::BinaryOp { op, left, right } => {
                let left_term = self.mizar_to_term(left)?;
                let right_term = self.mizar_to_term(right)?;
                Ok(Term::App {
                    func: Box::new(Term::Const(op.to_string())),
                    args: vec![left_term, right_term],
                })
            },
            MizarTerm::UnaryOp { op, operand } => {
                let operand_term = self.mizar_to_term(operand)?;
                Ok(Term::App {
                    func: Box::new(Term::Const(op.to_string())),
                    args: vec![operand_term],
                })
            },
        }
    }

    /// Convert universal Term to Mizar syntax
    fn term_to_mizar(&self, term: &Term) -> String {
        match term {
            Term::Var(name) => name.clone(),
            Term::Const(name) => name.clone(),
            Term::App { func, args } => {
                let func_str = self.term_to_mizar(func);
                let args_str = args
                    .iter()
                    .map(|a| self.term_to_mizar(a))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{}({})", func_str, args_str)
            },
            Term::Lambda {
                param,
                param_type,
                body,
            } => {
                let type_str = param_type
                    .as_ref()
                    .map(|t| format!(" being {}", self.term_to_mizar(t)))
                    .unwrap_or_default();
                format!("λ {}{} . {}", param, type_str, self.term_to_mizar(body))
            },
            Term::Pi {
                param,
                param_type,
                body,
            } => {
                format!(
                    "for {} being {} holds {}",
                    param,
                    self.term_to_mizar(param_type),
                    self.term_to_mizar(body)
                )
            },
            Term::Sigma {
                param,
                param_type,
                body,
            } => {
                format!(
                    "ex {} being {} st {}",
                    param,
                    self.term_to_mizar(param_type),
                    self.term_to_mizar(body)
                )
            },
            Term::Universe(level) | Term::Type(level) => format!("Type{}", level),
            Term::Sort(level) => format!("Sort{}", level),
            Term::Let {
                name, value, body, ..
            } => {
                format!(
                    "let {} = {} in {}",
                    name,
                    self.term_to_mizar(value),
                    self.term_to_mizar(body)
                )
            },
            Term::Match { scrutinee, .. } => {
                format!("(match {} with ...)", self.term_to_mizar(scrutinee))
            },
            Term::Fix { name, body, .. } => {
                format!("(fix {} = {})", name, self.term_to_mizar(body))
            },
            Term::Hole(name) => format!("?{}", name),
            Term::Meta(id) => format!("?{}", id),
            Term::ProverSpecific { .. } => "<term>".to_string(),
        }
    }

    /// Export proof state to Mizar article format
    fn export_to_mizar(&self, state: &ProofState) -> Result<String> {
        let mut output = String::new();

        output.push_str(":: Generated by ECHIDNA\n");
        output.push_str(":: Mizar article\n\n");

        output.push_str("environ\n\n");
        output.push_str(" vocabularies SUBSET_1, XBOOLE_0, TARSKI;\n");
        output.push_str(" notations TARSKI, XBOOLE_0;\n");
        output.push_str(" constructors TARSKI, XBOOLE_0;\n");
        output.push_str(" registrations XBOOLE_0;\n\n");
        output.push_str("begin\n\n");

        for theorem in &state.context.theorems {
            output.push_str(&format!("theorem {}:\n", theorem.name));
            output.push_str(&format!("  {}\n", self.term_to_mizar(&theorem.statement)));
            output.push_str("proof\n");
            output.push_str("  thus thesis;\n");
            output.push_str("end;\n\n");
        }

        for (i, goal) in state.goals.iter().enumerate() {
            output.push_str(&format!(":: Goal {}\n", i + 1));
            output.push_str(&format!("theorem Goal{}:\n", i + 1));
            output.push_str(&format!("  {}\n", self.term_to_mizar(&goal.target)));
            output.push_str("proof\n");
            output.push_str("  :: Proof to be completed\n");
            output.push_str("  thus thesis;\n");
            output.push_str("end;\n\n");
        }

        Ok(output)
    }
}

/// Refuse an article that states nothing. The verifier accepts an empty text
/// proper.
fn check_article_text(article: &str) -> Result<()> {
    let states_something = article
        .lines()
        .map(|line| line.split("::").next().unwrap_or(""))
        .flat_map(|line| line.split(|c: char| !c.is_alphanumeric() && c != '_'))
        .skip_while(|word| *word != "begin")
        .skip(1)
        .any(|word| !word.is_empty());
    if states_something {
        Ok(())
    } else {
        Err(anyhow!("Mizar: the article has no text to verify"))
    }
}

/// Whether a finished `verifier` run accepted the article.
///
/// The verifier writes one `line column code` entry per error to the `.err`
/// file beside the article, shows the running error count as `*N` in its
/// progress lines, and ends with "Time of mizaring". All three must agree:
/// the error file present and empty, no count, and the run finished.
fn verifier_accepted(stdout: &str, error_file: Option<&str>) -> bool {
    let finished = stdout
        .lines()
        .any(|line| line.starts_with("Time of mizaring:"));
    // "Checker  [  11 *1]"
    let counted = stdout.lines().any(|line| {
        ["Parser", "MSM", "Analyzer", "Checker"]
            .iter()
            .any(|pass| line.starts_with(pass))
            && line.contains(" *")
    });
    finished && !counted && error_file.is_some_and(|errors| errors.trim().is_empty())
}

#[async_trait]
impl ProverBackend for MizarBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Mizar
    }

    async fn version(&self) -> Result<String> {
        let output = self
            .config
            .command(&self.config.executable)
            .arg("--version")
            .output_within(version_limit(self.config.timeout))
            .await
            .context("Failed to get Mizar version")?;

        Ok(String::from_utf8_lossy(&output.stdout).trim().to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = fs::read_to_string(&path)
            .await
            .context("Failed to read Mizar file")?;

        let mut state = self.parse_string(&content).await?;
        state.metadata.insert(
            "source_path".to_string(),
            serde_json::Value::String(path.to_string_lossy().to_string()),
        );
        Ok(state)
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let article = self.parse_article(content)?;

        let mut goals = Vec::new();
        let mut context = ProofContext::default();

        for theorem in &article.theorems {
            let statement = self.mizar_to_term(&theorem.formula)?;

            if theorem.proof.is_none() || !theorem.is_proved {
                goals.push(Goal {
                    id: theorem.name.clone(),
                    target: statement.clone(),
                    hypotheses: vec![],
                });
            }

            context.theorems.push(Theorem {
                name: theorem.name.clone(),
                statement,
                proof: None,
                aspects: vec![],
            });
        }

        for def in &article.definitions {
            let def_type = self.mizar_to_term(&def.def_type)?;
            let def_body = self.mizar_to_term(&def.body)?;

            context.definitions.push(Definition {
                name: def.name.clone(),
                ty: def_type,
                body: def_body,
                type_info: None,
            });
        }

        let mut metadata = HashMap::new();
        metadata.insert(
            "mizar_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        Ok(ProofState {
            goals,
            context,
            proof_script: vec![],
            metadata,
        })
    }

    async fn apply_tactic(&self, state: &ProofState, tactic: &Tactic) -> Result<TacticResult> {
        let mut new_state = state.clone();

        match tactic {
            Tactic::Apply(_theorem_name) => {
                if new_state.goals.is_empty() {
                    return Ok(TacticResult::Error(
                        "No goal to apply a tactic to".to_string(),
                    ));
                }
                new_state.proof_script.push(tactic.clone());
                Ok(TacticResult::Success(new_state))
            },
            Tactic::Intro(name) => {
                if new_state.goals.is_empty() {
                    return Ok(TacticResult::Error(
                        "No goal to apply a tactic to".to_string(),
                    ));
                }

                let goal = &mut new_state.goals[0];
                let hypothesis_name = name
                    .clone()
                    .unwrap_or_else(|| format!("H{}", goal.hypotheses.len()));

                if let Term::Pi {
                    param: _,
                    param_type,
                    body,
                } = &goal.target
                {
                    goal.hypotheses.push(Hypothesis {
                        name: hypothesis_name,
                        ty: *param_type.clone(),
                        body: None,
                        type_info: None,
                    });
                    goal.target = *body.clone();
                    new_state.proof_script.push(tactic.clone());
                    Ok(TacticResult::Success(new_state))
                } else {
                    Err(anyhow!("Cannot introduce: goal is not a Pi type"))
                }
            },
            Tactic::Cases(_term) => {
                if new_state.goals.is_empty() {
                    return Ok(TacticResult::Error(
                        "No goal to apply a tactic to".to_string(),
                    ));
                }
                new_state.proof_script.push(tactic.clone());
                Ok(TacticResult::Success(new_state))
            },
            Tactic::Assumption => {
                if new_state.goals.is_empty() {
                    return Ok(TacticResult::Error(
                        "No goal to apply a tactic to".to_string(),
                    ));
                }

                let goal = &new_state.goals[0];
                let found = goal.hypotheses.iter().any(|h| h.ty == goal.target);

                if found {
                    new_state.goals.remove(0);
                    new_state.proof_script.push(tactic.clone());
                    if new_state.goals.is_empty() {
                        Ok(TacticResult::QED)
                    } else {
                        Ok(TacticResult::Success(new_state))
                    }
                } else {
                    Err(anyhow!("No matching hypothesis found"))
                }
            },
            Tactic::Exact(term) => {
                if new_state.goals.is_empty() {
                    return Ok(TacticResult::Error(
                        "No goal to apply a tactic to".to_string(),
                    ));
                }

                // `term` is the statement ("thus P"), not a proof of it. Only the
                // verifier can close the goal, so it stays open.
                if term == &new_state.goals[0].target {
                    new_state.proof_script.push(tactic.clone());
                    Ok(TacticResult::Success(new_state))
                } else {
                    Err(anyhow!("Exact term does not match goal"))
                }
            },
            Tactic::Custom {
                prover,
                command,
                args: _,
            } => {
                if prover != "mizar" {
                    return Err(anyhow!("Custom tactic not for Mizar"));
                }

                match command.as_str() {
                    "thus" | "hence" => {
                        new_state.proof_script.push(tactic.clone());
                        Ok(TacticResult::Success(new_state))
                    },
                    "per_cases" => {
                        new_state.proof_script.push(tactic.clone());
                        Ok(TacticResult::Success(new_state))
                    },
                    _ => Err(anyhow!("Unknown Mizar tactic: {}", command)),
                }
            },
            _ => {
                new_state.proof_script.push(tactic.clone());
                Ok(TacticResult::Success(new_state))
            },
        }
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // Mizar's own checker is the authority, and it needs the article: the
        // exporter gives every theorem the proof `thus thesis`, so a state
        // without its source has no proof to check.
        if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
            let path = std::path::absolute(path)?;
            check_article_text(&super::bounded_read_proof_file(&path).await?)?;
            // The verifier reads what `mizf` writes beside the article, and echidna the
            // error file.
            let (Some(dir), Some(name)) = (path.parent(), path.file_name()) else {
                return Err(anyhow!("Mizar: {} is not a file", path.display()));
            };
            let limit = Duration::from_secs(self.config.timeout);
            let copy = Scratch::copy_of(dir, limit).context("Failed to copy the article")?;
            let article = copy
                .as_ref()
                .map_or(path.clone(), |copy| copy.path().join(name));
            return Ok(self.verify_file(&article).await?.success);
        }

        let source = verdict::required_source("Mizar", state, "mizar_source")?;
        check_article_text(source)?;
        // Mizar takes article names of at most eight characters, so the
        // directory carries the unique part.
        let dir = Scratch::new().context("Failed to create Mizar temp dir")?;
        let article = dir.path().join("article.miz");
        fs::write(&article, source)
            .await
            .context("Failed to write Mizar article")?;
        Ok(self.verify_file(&article).await?.success)
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        self.export_to_mizar(state)
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        if state.goals.is_empty() {
            return Ok(vec![]);
        }

        let goal = &state.goals[0];
        let mut suggestions = Vec::new();

        match &goal.target {
            Term::Pi { .. } => {
                suggestions.push(Tactic::Intro(None));
            },
            Term::App { .. } => {
                for theorem in &state.context.theorems {
                    suggestions.push(Tactic::Apply(theorem.name.clone()));
                    if suggestions.len() >= limit {
                        break;
                    }
                }
            },
            _ => {
                suggestions.push(Tactic::Assumption);
            },
        }

        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "mizar", suggestions, limit)
                .await,
        )
    }

    async fn search_theorems(&self, pattern: &str) -> Result<Vec<String>> {
        let mml_dict = self.mml_path.join("mml.lar");
        if !mml_dict.exists() {
            return Ok(vec![]);
        }

        let content = fs::read_to_string(&mml_dict).await?;
        let mut results = Vec::new();

        for line in content.lines() {
            if line.to_lowercase().contains(&pattern.to_lowercase()) {
                results.push(line.to_string());
                if results.len() >= 100 {
                    break;
                }
            }
        }

        Ok(results)
    }

    fn config(&self) -> &ProverConfig {
        &self.config
    }

    fn set_config(&mut self, config: ProverConfig) {
        self.config = config;
    }
}

// ============================================================================
// Parser Implementation
// ============================================================================

#[derive(Debug, Clone)]
struct MizarArticle {
    environ: MizarEnviron,
    theorems: Vec<MizarTheorem>,
    definitions: Vec<MizarDefinition>,
    schemes: Vec<MizarScheme>,
}

#[derive(Debug, Clone, Default)]
struct MizarEnviron {
    vocabularies: Vec<String>,
    notations: Vec<String>,
    constructors: Vec<String>,
    registrations: Vec<String>,
    theorems: Vec<String>,
    requirements: Vec<String>,
}

#[derive(Debug, Clone)]
struct MizarTheorem {
    name: String,
    formula: MizarTerm,
    proof: Option<MizarProof>,
    is_proved: bool,
}

#[derive(Debug, Clone)]
struct MizarDefinition {
    name: String,
    def_type: MizarTerm,
    body: MizarTerm,
}

#[derive(Debug, Clone)]
struct MizarScheme {
    name: String,
    parameters: Vec<String>,
    formula: MizarTerm,
}

#[derive(Debug, Clone)]
struct MizarProof {
    steps: Vec<MizarProofStep>,
}

#[derive(Debug, Clone)]
enum MizarProofStep {
    Let {
        vars: Vec<String>,
        var_type: String,
    },
    Assume {
        label: Option<String>,
        formula: MizarTerm,
    },
    Thus {
        formula: MizarTerm,
        justification: Option<String>,
    },
    Hence {
        formula: MizarTerm,
        justification: Option<String>,
    },
    PerCases {
        cases: Vec<MizarProof>,
    },
    Take {
        term: MizarTerm,
    },
    Consider {
        vars: Vec<String>,
        formula: MizarTerm,
        justification: Option<String>,
    },
}

#[derive(Debug, Clone, PartialEq)]
enum MizarTerm {
    Variable(String),
    Constant(String),
    Application {
        func: Box<MizarTerm>,
        args: Vec<MizarTerm>,
    },
    Quantifier {
        kind: QuantifierKind,
        var: String,
        var_type: Box<MizarTerm>,
        body: Box<MizarTerm>,
    },
    BinaryOp {
        op: String,
        left: Box<MizarTerm>,
        right: Box<MizarTerm>,
    },
    UnaryOp {
        op: String,
        operand: Box<MizarTerm>,
    },
}

#[derive(Debug, Clone, PartialEq)]
enum QuantifierKind {
    ForAll,
    Exists,
}

struct MizarParser {
    input: String,
    pos: usize,
}

impl MizarParser {
    fn new(input: &str) -> Self {
        MizarParser {
            input: input.to_string(),
            pos: 0,
        }
    }

    fn parse(&mut self) -> Result<MizarArticle> {
        self.skip_whitespace_and_comments();

        let environ = self.parse_environ()?;

        self.expect_keyword("begin")?;

        let mut theorems = Vec::new();
        let mut definitions = Vec::new();
        let mut schemes = Vec::new();

        while self.pos < self.input.len() {
            self.skip_whitespace_and_comments();
            if self.pos >= self.input.len() {
                break;
            }

            let keyword = self.peek_keyword();
            match keyword.as_deref() {
                Some("theorem") => {
                    theorems.push(self.parse_theorem()?);
                },
                Some("definition") => {
                    definitions.push(self.parse_definition()?);
                },
                Some("scheme") => {
                    schemes.push(self.parse_scheme()?);
                },
                _ => break,
            }
        }

        Ok(MizarArticle {
            environ,
            theorems,
            definitions,
            schemes,
        })
    }

    fn parse_environ(&mut self) -> Result<MizarEnviron> {
        self.expect_keyword("environ")?;

        let mut environ = MizarEnviron::default();

        while !self.check_keyword("begin") {
            self.skip_whitespace_and_comments();

            let keyword = self.peek_keyword();
            match keyword.as_deref() {
                Some("vocabularies") => {
                    self.consume_keyword("vocabularies");
                    environ.vocabularies = self.parse_identifier_list()?;
                },
                Some("notations") => {
                    self.consume_keyword("notations");
                    environ.notations = self.parse_identifier_list()?;
                },
                Some("constructors") => {
                    self.consume_keyword("constructors");
                    environ.constructors = self.parse_identifier_list()?;
                },
                Some("registrations") => {
                    self.consume_keyword("registrations");
                    environ.registrations = self.parse_identifier_list()?;
                },
                Some("theorems") => {
                    self.consume_keyword("theorems");
                    environ.theorems = self.parse_identifier_list()?;
                },
                Some("requirements") => {
                    self.consume_keyword("requirements");
                    environ.requirements = self.parse_identifier_list()?;
                },
                _ => break,
            }
        }

        Ok(environ)
    }

    fn parse_identifier_list(&mut self) -> Result<Vec<String>> {
        let mut identifiers = Vec::new();

        loop {
            self.skip_whitespace_and_comments();

            if let Some(id) = self.parse_identifier() {
                identifiers.push(id);
                self.skip_whitespace_and_comments();
                if self.check_char(',') {
                    self.consume_char(',');
                } else {
                    break;
                }
            } else {
                break;
            }
        }

        self.expect_char(';')?;
        Ok(identifiers)
    }

    fn parse_theorem(&mut self) -> Result<MizarTheorem> {
        self.expect_keyword("theorem")?;

        // Mizar supports both named and unnamed theorems:
        // Named: "theorem TheoremName: formula;"
        // Unnamed: "theorem formula;"
        let saved_pos = self.pos;
        self.skip_whitespace_and_comments();

        let name = if let Some(ident) = self.parse_identifier() {
            self.skip_whitespace_and_comments();
            if self.check_char(':') {
                // Named theorem - consume the colon
                self.advance();
                ident
            } else {
                // Not a named theorem - restore position and use generated name
                self.pos = saved_pos;
                format!("Theorem{}", self.pos)
            }
        } else {
            format!("Theorem{}", self.pos)
        };

        let formula = self.parse_formula()?;

        let (proof, is_proved) = if self.check_keyword("proof") {
            (Some(self.parse_proof()?), true)
        } else {
            self.expect_char(';')?;
            (None, false)
        };

        Ok(MizarTheorem {
            name,
            formula,
            proof,
            is_proved,
        })
    }

    fn parse_definition(&mut self) -> Result<MizarDefinition> {
        self.expect_keyword("definition")?;

        let name = self
            .parse_identifier()
            .ok_or_else(|| anyhow!("Expected definition name"))?;

        let def_type = MizarTerm::Constant("Type".to_string());
        let body = MizarTerm::Constant("body".to_string());

        while !self.check_keyword("end") {
            self.advance();
            if self.pos >= self.input.len() {
                break;
            }
        }
        if self.check_keyword("end") {
            self.expect_keyword("end")?;
            self.expect_char(';')?;
        }

        Ok(MizarDefinition {
            name,
            def_type,
            body,
        })
    }

    fn parse_scheme(&mut self) -> Result<MizarScheme> {
        self.expect_keyword("scheme")?;

        let name = self
            .parse_identifier()
            .ok_or_else(|| anyhow!("Expected scheme name"))?;

        let parameters = vec![];
        let formula = MizarTerm::Constant("scheme".to_string());

        while !self.check_keyword("end") {
            self.advance();
            if self.pos >= self.input.len() {
                break;
            }
        }
        if self.check_keyword("end") {
            self.expect_keyword("end")?;
            self.expect_char(';')?;
        }

        Ok(MizarScheme {
            name,
            parameters,
            formula,
        })
    }

    fn parse_proof(&mut self) -> Result<MizarProof> {
        self.expect_keyword("proof")?;

        let mut steps = Vec::new();

        while !self.check_keyword("end") {
            self.skip_whitespace_and_comments();

            if self.pos >= self.input.len() || self.check_keyword("end") {
                break;
            }

            let keyword = self.peek_keyword();
            match keyword.as_deref() {
                Some("let") => {
                    steps.push(self.parse_let_step()?);
                },
                Some("assume") => {
                    steps.push(self.parse_assume_step()?);
                },
                Some("thus") => {
                    steps.push(self.parse_thus_step()?);
                },
                Some("hence") => {
                    steps.push(self.parse_hence_step()?);
                },
                Some("per") => {
                    steps.push(self.parse_per_cases()?);
                },
                Some("take") => {
                    steps.push(self.parse_take_step()?);
                },
                _ => {
                    self.advance();
                },
            }
        }

        self.expect_keyword("end")?;
        self.expect_char(';')?;

        Ok(MizarProof { steps })
    }

    fn parse_let_step(&mut self) -> Result<MizarProofStep> {
        self.expect_keyword("let")?;

        let mut vars = Vec::new();
        vars.push(
            self.parse_identifier()
                .ok_or_else(|| anyhow!("Expected variable name"))?,
        );

        while self.check_char(',') {
            self.consume_char(',');
            if let Some(var) = self.parse_identifier() {
                vars.push(var);
            }
        }

        self.expect_keyword("be")?;
        let var_type = self
            .parse_identifier()
            .ok_or_else(|| anyhow!("Expected type name"))?;

        self.expect_char(';')?;

        Ok(MizarProofStep::Let { vars, var_type })
    }

    fn parse_assume_step(&mut self) -> Result<MizarProofStep> {
        self.expect_keyword("assume")?;

        let label = if self.peek().is_some_and(|c| c.is_ascii_uppercase()) {
            let lbl = self.parse_identifier();
            if self.check_char(':') {
                self.consume_char(':');
                lbl
            } else {
                None
            }
        } else {
            None
        };

        let formula = self.parse_formula()?;
        self.expect_char(';')?;

        Ok(MizarProofStep::Assume { label, formula })
    }

    fn parse_thus_step(&mut self) -> Result<MizarProofStep> {
        self.expect_keyword("thus")?;

        let formula = self.parse_formula()?;

        let justification = if self.check_keyword("by") {
            self.consume_keyword("by");
            Some(self.parse_justification()?)
        } else {
            None
        };

        self.expect_char(';')?;

        Ok(MizarProofStep::Thus {
            formula,
            justification,
        })
    }

    fn parse_hence_step(&mut self) -> Result<MizarProofStep> {
        self.expect_keyword("hence")?;

        let formula = self.parse_formula()?;

        let justification = if self.check_keyword("by") {
            self.consume_keyword("by");
            Some(self.parse_justification()?)
        } else {
            None
        };

        self.expect_char(';')?;

        Ok(MizarProofStep::Hence {
            formula,
            justification,
        })
    }

    fn parse_per_cases(&mut self) -> Result<MizarProofStep> {
        self.expect_keyword("per")?;
        self.expect_keyword("cases")?;

        let mut cases = Vec::new();

        while self.check_keyword("suppose") {
            self.expect_keyword("suppose")?;

            while !self.check_keyword("end") && self.pos < self.input.len() {
                self.advance();
            }

            cases.push(MizarProof { steps: vec![] });
        }

        Ok(MizarProofStep::PerCases { cases })
    }

    fn parse_take_step(&mut self) -> Result<MizarProofStep> {
        self.expect_keyword("take")?;

        let term = self.parse_term()?;
        self.expect_char(';')?;

        Ok(MizarProofStep::Take { term })
    }

    fn parse_formula(&mut self) -> Result<MizarTerm> {
        nested(|| self.parse_formula_step())
    }

    fn parse_formula_step(&mut self) -> Result<MizarTerm> {
        self.skip_whitespace_and_comments();

        if self.check_keyword("for") {
            return self.parse_for_formula();
        }

        self.parse_term()
    }

    fn parse_for_formula(&mut self) -> Result<MizarTerm> {
        self.expect_keyword("for")?;

        let var = self
            .parse_identifier()
            .ok_or_else(|| anyhow!("Expected variable"))?;

        let mut var_type = MizarTerm::Constant("set".to_string());

        if self.check_keyword("being") {
            self.consume_keyword("being");
            let type_name = self
                .parse_identifier()
                .ok_or_else(|| anyhow!("Expected type name"))?;
            var_type = MizarTerm::Constant(type_name);
        }

        self.expect_keyword("holds")?;

        let body = self.parse_formula()?;

        Ok(MizarTerm::Quantifier {
            kind: QuantifierKind::ForAll,
            var,
            var_type: Box::new(var_type),
            body: Box::new(body),
        })
    }

    fn parse_term(&mut self) -> Result<MizarTerm> {
        nested(|| self.parse_term_step())
    }

    fn parse_term_step(&mut self) -> Result<MizarTerm> {
        self.skip_whitespace_and_comments();

        if let Some(id) = self.parse_identifier() {
            self.skip_whitespace_and_comments();

            if let Some(op) = self.parse_binary_op() {
                let right = self.parse_term()?;
                return Ok(MizarTerm::BinaryOp {
                    op,
                    left: Box::new(MizarTerm::Variable(id)),
                    right: Box::new(right),
                });
            }

            if self.check_char('(') {
                self.consume_char('(');
                let mut args = vec![];

                if !self.check_char(')') {
                    loop {
                        args.push(self.parse_term()?);
                        self.skip_whitespace_and_comments();
                        if self.check_char(',') {
                            self.consume_char(',');
                        } else {
                            break;
                        }
                    }
                }

                self.expect_char(')')?;

                return Ok(MizarTerm::Application {
                    func: Box::new(MizarTerm::Variable(id)),
                    args,
                });
            }

            if id.chars().next().unwrap().is_uppercase() {
                Ok(MizarTerm::Constant(id))
            } else {
                Ok(MizarTerm::Variable(id))
            }
        } else {
            Err(anyhow!("Expected term"))
        }
    }

    fn parse_binary_op(&mut self) -> Option<String> {
        self.skip_whitespace_and_comments();

        let ops = [
            ("=", "="),
            ("<>", "≠"),
            ("c=", "⊆"),
            ("\\/", "∪"),
            ("/\\", "∩"),
            ("\\", "\\"),
            ("&", "&"),
            ("or", "or"),
            ("implies", "⇒"),
            ("iff", "⇔"),
            ("+", "+"),
            ("-", "-"),
            ("*", "*"),
            ("/", "/"),
            ("<=", "≤"),
            (">=", "≥"),
            ("<", "<"),
            (">", ">"),
        ];

        for (pattern, op) in ops {
            if self.input[self.pos..].starts_with(pattern) {
                self.pos += pattern.len();
                return Some(op.to_string());
            }
        }

        None
    }

    fn parse_justification(&mut self) -> Result<String> {
        let mut justification = String::new();

        loop {
            self.skip_whitespace_and_comments();

            if self.check_char(';') {
                break;
            }

            if let Some(id) = self.parse_identifier() {
                justification.push_str(&id);
                justification.push(' ');
            } else if self.check_char(':') {
                self.consume_char(':');
                justification.push(':');
            } else if self.check_char(',') {
                self.consume_char(',');
                justification.push(',');
                justification.push(' ');
            } else {
                break;
            }
        }

        Ok(justification.trim().to_string())
    }

    fn parse_identifier(&mut self) -> Option<String> {
        self.skip_whitespace_and_comments();

        let start = self.pos;
        while let Some(ch) = self.peek() {
            if ch.is_alphanumeric() || ch == '_' {
                self.advance();
            } else {
                break;
            }
        }

        if self.pos > start {
            Some(self.input[start..self.pos].to_string())
        } else {
            None
        }
    }

    fn peek_keyword(&self) -> Option<String> {
        let rest = self.input[self.pos..].trim_ascii_start();
        let end = rest
            .find(|c: char| !c.is_alphanumeric() && c != '_')
            .unwrap_or(rest.len());
        (end > 0).then(|| rest[..end].to_string())
    }

    fn check_keyword(&self, keyword: &str) -> bool {
        self.peek_keyword().as_deref() == Some(keyword)
    }

    fn consume_keyword(&mut self, keyword: &str) {
        self.skip_whitespace_and_comments();
        if self.input[self.pos..].starts_with(keyword) {
            self.pos += keyword.len();
        }
    }

    fn expect_keyword(&mut self, keyword: &str) -> Result<()> {
        self.skip_whitespace_and_comments();
        if self.pos + keyword.len() > self.input.len()
            || !self.input[self.pos..].starts_with(keyword)
        {
            return Err(anyhow!(
                "Expected keyword '{}' at position {}",
                keyword,
                self.pos
            ));
        }
        self.pos += keyword.len();
        Ok(())
    }

    fn peek(&self) -> Option<char> {
        self.input[self.pos..].chars().next()
    }

    /// Step over one character.
    fn advance(&mut self) {
        self.pos += self.peek().map_or(0, char::len_utf8);
    }

    fn check_char(&self, ch: char) -> bool {
        self.peek() == Some(ch)
    }

    fn consume_char(&mut self, ch: char) {
        if self.peek() == Some(ch) {
            self.advance();
        }
    }

    fn expect_char(&mut self, ch: char) -> Result<()> {
        self.skip_whitespace_and_comments();
        if self.peek() != Some(ch) {
            return Err(anyhow!(
                "Expected '{}' at position {}, found {:?}",
                ch,
                self.pos,
                self.peek()
            ));
        }
        self.advance();
        Ok(())
    }

    fn skip_whitespace_and_comments(&mut self) {
        while let Some(ch) = self.peek() {
            if ch.is_whitespace() {
                self.advance();
            } else if self.input[self.pos..].starts_with("::") {
                while self.peek().is_some_and(|c| c != '\n') {
                    self.advance();
                }
            } else {
                break;
            }
        }
    }
}

#[derive(Debug, Clone)]
struct MizarVerificationResult {
    success: bool,
    errors: Vec<MizarError>,
    warnings: Vec<String>,
}

#[derive(Debug, Clone)]
struct MizarPhaseOutput {
    success: bool,
    errors: Vec<MizarError>,
    warnings: Vec<String>,
}

#[derive(Debug, Clone)]
struct MizarError {
    line: usize,
    column: usize,
    code: String,
    message: String,
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Progress output of a real Mizar 8.1.14 `verifier`, with the carriage
    /// returns it prints.
    fn verifier_output(errors: &str) -> String {
        format!(
            "Verifier based on More Strict Mizar Processor, Mizar Ver. 8.1.14 (Linux/FPC)\n\
             Processing: article.miz\n\n\
             Parser  \rParser   [  12]   0:00\nMSM     \rMSM      [  11]   0:00\n\
             Analyzer\rAnalyzer [  12]   0:00\n\
             Checker \rChecker  [   9]\rChecker  [  12{errors}]   0:00\n\
             Time of mizaring: 0:00\n"
        )
    }

    #[test]
    fn verdict_needs_an_empty_error_file_and_a_finished_run() {
        let clean = verifier_output("");
        assert!(verifier_accepted(&clean, Some("")));
        assert!(!verifier_accepted(
            &verifier_output(" *1"),
            Some("11 13 4\n")
        ));
        assert!(!verifier_accepted(&verifier_output(" *1"), Some("")));
        assert!(!verifier_accepted(&clean, Some("11 13 4\n")));
        assert!(!verifier_accepted(&clean, None));
        assert!(!verifier_accepted("Parser   [  12]   0:00\n", Some("")));
        assert!(!verifier_accepted("", Some("")));
    }

    #[test]
    fn verdict_an_empty_article_is_refused() {
        assert!(check_article_text("environ\nbegin\n:: theorem True\n").is_err());
        assert!(check_article_text("environ\n").is_err());
        assert!(check_article_text("environ\nbegin\ntheorem not contradiction;\n").is_ok());
    }

    #[tokio::test]
    async fn verdict_needs_a_source_and_a_checked_goal() {
        let backend = MizarBackend::new(ProverConfig::default());
        assert!(backend.verify_proof(&ProofState::default()).await.is_err());
        // Restating the goal is not a proof of it.
        let claim = Term::Const("contradiction".to_string());
        let result = backend
            .apply_tactic(&ProofState::new(claim.clone()), &Tactic::Exact(claim))
            .await
            .unwrap();
        assert!(matches!(result, TacticResult::Success(s) if s.goals.len() == 1));
    }

    /// Needs `mizf` and `verifier` on PATH and `MIZFILES` set.
    #[tokio::test]
    #[ignore = "requires the Mizar binaries"]
    async fn verdict_live_mizar() {
        let backend = MizarBackend::new(ProverConfig {
            executable: PathBuf::from("mizf"),
            ..Default::default()
        });
        for (claim, proved) in [("X c= X", true), ("X c= {}", false)] {
            let source = format!(
                "environ\n vocabularies TARSKI, XBOOLE_0;\n notations TARSKI, XBOOLE_0;\n \
                 constructors TARSKI, XBOOLE_0;\n registrations XBOOLE_0;\n theorems TARSKI;\n\
                 begin\ntheorem for X being set holds {claim}\nproof\n  let X be set;\n  \
                 thus thesis;\nend;\n"
            );
            let mut state = ProofState::default();
            state.metadata.insert("mizar_source".into(), source.into());
            assert_eq!(
                backend.verify_proof(&state).await.unwrap(),
                proved,
                "{claim}"
            );
        }
    }

    #[test]
    fn test_mizar_parser_basic() {
        let content = r#"
environ
 vocabularies SUBSET_1, XBOOLE_0;
 notations XBOOLE_0;
begin

theorem Th1:
  for P being set holds P = P
proof
  let P be set;
  thus P = P;
end;
"#;

        let mut parser = MizarParser::new(content);
        let article = parser.parse().unwrap();

        assert_eq!(article.theorems.len(), 1);
        assert_eq!(article.theorems[0].name, "Th1");
    }

    #[test]
    fn test_mizar_backend_creation() {
        let config = ProverConfig::default();
        let backend = MizarBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::Mizar);
    }
}
