// SPDX-FileCopyrightText: 2025 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

#![allow(dead_code)]

//! Agda backend implementation for ECHIDNA
//!
//! Agda is a Tier 1 prover in ECHIDNA with dependent type theory support.
//! This module provides full integration with Agda's dependently-typed proof system.

use super::process::{version_limit, OutputWithin};
use anyhow::{anyhow, Context, Result};
use async_trait::async_trait;
use nom::{
    branch::alt,
    bytes::complete::{tag, take_until, take_while},
    character::complete::{alpha1, multispace0, multispace1, space0, space1},
    multi::many0,
    IResult, Parser,
};
use std::collections::HashMap;
use std::path::PathBuf;
use tokio::process::Command;
use tokio::sync::Mutex;

use crate::core::{
    Context as ProofContext, Definition, Goal, Hypothesis, ProofState, Tactic, TacticResult, Term,
    Theorem,
};
use crate::provers::{ProverBackend, ProverConfig, ProverKind};

/// An option or pragma in Agda `source` that turns a check off. Agda then
/// accepts an unfinished or circular proof, of the empty type for one, and
/// exits 0. A `postulate` is an assumption, which the axiom tracker reports.
pub(super) fn agda_refusal(source: &str) -> Option<&'static str> {
    const UNCHECKED: [&str; 12] = [
        "--allow-unsolved-metas",
        "--allow-incomplete-matches",
        "--no-positivity-check",
        "--no-termination-check",
        "--type-in-type",
        "--omega-in-omega",
        "--injective-type-constructors",
        "TERMINATING",
        "NON_TERMINATING",
        "NO_TERMINATION_CHECK",
        "NO_POSITIVITY_CHECK",
        "NON_COVERING",
    ];
    // Only pragmas count: `{-# ... #-}`.
    source.split("{-#").skip(1).find_map(|rest| {
        let pragma = rest.split("#-}").next().unwrap_or("");
        pragma
            .split_whitespace()
            .find_map(|word| UNCHECKED.into_iter().find(|u| *u == word))
    })
}

/// The top-level module name, from the first `module <name> ... where`.
pub(super) fn module_name(source: &str) -> Option<&str> {
    source.lines().find_map(|line| {
        let name = line.strip_prefix("module ")?.split_whitespace().next()?;
        (name != "_" && !name.contains(['/', '\\', '(', '{'])).then_some(name)
    })
}

/// Agda backend implementation
pub struct AgdaBackend {
    config: ProverConfig,
    meta_counter: Mutex<usize>,
}

/// Parsed Agda declaration
#[derive(Debug, Clone)]
enum AgdaDecl {
    Module { name: String },
    Data { name: String, ty: String },
    TypeSig { name: String, ty: String },
    Postulate { name: String, ty: String },
    Import { module: String },
}

/// Agda term representation
#[derive(Debug, Clone)]
enum AgdaTerm {
    Var(String),
    Const(String),
    App(Box<AgdaTerm>, Vec<AgdaTerm>),
    Lambda(String, Option<Box<AgdaTerm>>, Box<AgdaTerm>),
    Pi(String, Box<AgdaTerm>, Box<AgdaTerm>),
    Set(usize),
    Hole(String),
}

impl AgdaBackend {
    /// Flags for a verify run: the configured `args`, then one `-i` per
    /// library path. Library paths are made absolute, because the process
    /// runs from the file's own directory.
    fn verify_flags(&self) -> Vec<std::ffi::OsString> {
        let mut flags: Vec<std::ffi::OsString> = self.config.args.iter().map(Into::into).collect();
        for lib in &self.config.library_paths {
            let abs = std::path::absolute(lib).unwrap_or_else(|_| lib.clone());
            flags.push("-i".into());
            flags.push(abs.into_os_string());
        }
        flags
    }

    pub fn new(config: ProverConfig) -> Self {
        AgdaBackend {
            config,
            meta_counter: Mutex::new(0),
        }
    }

    /// Parse Agda file content
    fn parse_agda(&self, content: &str) -> Result<Vec<AgdaDecl>> {
        let (_, decls) = parse_module(content).map_err(|e| anyhow!("Parse error: {:?}", e))?;
        Ok(decls)
    }

    /// Convert Agda term to universal Term
    fn agda_to_term(&self, agda_term: &AgdaTerm) -> Term {
        match agda_term {
            AgdaTerm::Var(name) => Term::Var(name.clone()),
            AgdaTerm::Const(name) => Term::Const(name.clone()),
            AgdaTerm::App(func, args) => Term::App {
                func: Box::new(self.agda_to_term(func)),
                args: args.iter().map(|a| self.agda_to_term(a)).collect(),
            },
            AgdaTerm::Lambda(param, param_type, body) => Term::Lambda {
                param: param.clone(),
                param_type: param_type.as_ref().map(|t| Box::new(self.agda_to_term(t))),
                body: Box::new(self.agda_to_term(body)),
            },
            AgdaTerm::Pi(param, param_type, body) => Term::Pi {
                param: param.clone(),
                param_type: Box::new(self.agda_to_term(param_type)),
                body: Box::new(self.agda_to_term(body)),
            },
            AgdaTerm::Set(level) => Term::Universe(*level),
            AgdaTerm::Hole(name) => Term::Meta(name.parse().unwrap_or(0)),
        }
    }

    /// Convert universal Term to Agda syntax
    fn term_to_agda(&self, term: &Term) -> String {
        match term {
            Term::Var(name) => name.clone(),
            Term::Const(name) => name.clone(),
            Term::App { func, args } => {
                let func_str = self.term_to_agda(func);
                let args_str = args
                    .iter()
                    .map(|a| self.term_to_agda(a))
                    .collect::<Vec<_>>()
                    .join(" ");
                if args.is_empty() {
                    func_str
                } else {
                    format!("({} {})", func_str, args_str)
                }
            },
            Term::Lambda {
                param,
                param_type,
                body,
            } => {
                let body_str = self.term_to_agda(body);
                if let Some(ty) = param_type {
                    let ty_str = self.term_to_agda(ty);
                    format!("λ ({} : {}) → {}", param, ty_str, body_str)
                } else {
                    format!("λ {} → {}", param, body_str)
                }
            },
            Term::Pi {
                param,
                param_type,
                body,
            } => {
                let param_ty_str = self.term_to_agda(param_type);
                let body_str = self.term_to_agda(body);
                format!("({} : {}) → {}", param, param_ty_str, body_str)
            },
            Term::Sigma {
                param,
                param_type,
                body,
            } => {
                let param_ty_str = self.term_to_agda(param_type);
                let body_str = self.term_to_agda(body);
                format!("Σ {} λ {} → {}", param_ty_str, param, body_str)
            },
            Term::Universe(level) | Term::Type(level) => {
                if *level == 0 {
                    "Set".to_string()
                } else {
                    format!("Set{}", level)
                }
            },
            Term::Sort(level) => format!("Sort{}", level),
            Term::Let {
                name, value, body, ..
            } => {
                format!(
                    "let {} = {} in {}",
                    name,
                    self.term_to_agda(value),
                    self.term_to_agda(body)
                )
            },
            Term::Match { scrutinee, .. } => {
                format!("(case {} of ...)", self.term_to_agda(scrutinee))
            },
            Term::Fix { name, body, .. } => {
                format!("(fix {} = {})", name, self.term_to_agda(body))
            },
            Term::Hole(name) => format!("{{! {} !}}", name),
            Term::Meta(id) => format!("?{}", id),
            Term::ProverSpecific { .. } => "{! !}".to_string(),
        }
    }

    /// Parse simple type expression
    fn parse_type_expr(&self, expr: &str) -> Term {
        let expr = expr.trim();

        if expr == "Set" || expr == "Set₀" {
            return Term::Universe(0);
        }

        if let Some(arrow_pos) = expr.find(" → ") {
            let left = &expr[..arrow_pos];
            let right = &expr[arrow_pos + 4..];
            return Term::Pi {
                param: "_".to_string(),
                param_type: Box::new(self.parse_type_expr(left)),
                body: Box::new(self.parse_type_expr(right)),
            };
        }

        if expr.starts_with('(') && expr.contains(") → ") {
            if let Some(close_paren) = expr.find(')') {
                let param_part = &expr[1..close_paren];
                let rest = &expr[close_paren + 1..].trim_start();

                if let Some(colon_pos) = param_part.find(" : ") {
                    let param_name = param_part[..colon_pos].trim();
                    let param_type = param_part[colon_pos + 3..].trim();

                    if rest.starts_with("→ ") {
                        let body = &rest[2..].trim();
                        return Term::Pi {
                            param: param_name.to_string(),
                            param_type: Box::new(self.parse_type_expr(param_type)),
                            body: Box::new(self.parse_type_expr(body)),
                        };
                    }
                }
            }
        }

        if let Some(space_pos) = expr.find(' ') {
            let func = &expr[..space_pos];
            let args = &expr[space_pos + 1..];
            return Term::App {
                func: Box::new(self.parse_type_expr(func)),
                args: vec![self.parse_type_expr(args)],
            };
        }

        if expr.chars().next().is_some_and(|c| c.is_uppercase()) {
            Term::Const(expr.to_string())
        } else {
            Term::Var(expr.to_string())
        }
    }

    async fn extract_goals(&self, _content: &str) -> Result<Vec<Goal>> {
        Ok(Vec::new())
    }
}

#[async_trait]
impl ProverBackend for AgdaBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::Agda
    }

    async fn version(&self) -> Result<String> {
        let output = Command::new(&self.config.executable)
            .arg("--version")
            .output_within(version_limit(self.config.timeout))
            .await
            .context("Failed to get Agda version")?;

        String::from_utf8(output.stdout)
            .context("Invalid UTF-8")
            .map(|s| s.trim().to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .context("Failed to read Agda file")?;
        let mut state = self.parse_string(&content).await?;
        state.metadata.insert(
            "source_path".to_string(),
            serde_json::Value::String(path.to_string_lossy().into_owned()),
        );
        Ok(state)
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let decls = self.parse_agda(content)?;

        let mut context = ProofContext::default();
        let mut theorems = Vec::new();

        for decl in decls {
            match decl {
                AgdaDecl::Data { name, ty } => {
                    let type_term = self.parse_type_expr(&ty);
                    context.definitions.push(Definition {
                        name: name.clone(),
                        ty: type_term.clone(),
                        body: type_term,
                        type_info: None,
                    });
                },
                AgdaDecl::TypeSig { name, ty } => {
                    let type_term = self.parse_type_expr(&ty);
                    theorems.push(Theorem {
                        name: name.clone(),
                        statement: type_term,
                        proof: None,
                        aspects: Vec::new(),
                    });
                },
                AgdaDecl::Postulate { name, ty } => {
                    theorems.push(Theorem {
                        name: name.clone(),
                        statement: self.parse_type_expr(&ty),
                        proof: None,
                        aspects: vec!["axiom".to_string()],
                    });
                },
                _ => {},
            }
        }

        context.theorems = theorems;
        let goals = self.extract_goals(content).await?;

        let mut metadata = HashMap::new();
        metadata.insert(
            "agda_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        Ok(ProofState {
            goals,
            context,
            proof_script: Vec::new(),
            metadata,
        })
    }

    async fn apply_tactic(&self, state: &ProofState, tactic: &Tactic) -> Result<TacticResult> {
        match tactic {
            // Agda never sees the term, so the goal stays open: closing it here
            // would report a proof nobody checked.
            Tactic::Exact(_) | Tactic::Reflexivity => Ok(TacticResult::Error(
                "Agda: a tactic cannot close a goal without a check; verify the file instead"
                    .to_string(),
            )),
            Tactic::Intro(name) => {
                let mut new_state = state.clone();
                if let Some(goal) = new_state.goals.first_mut() {
                    let param_name = name.clone().unwrap_or_else(|| "x".to_string());
                    goal.hypotheses.push(Hypothesis {
                        name: param_name,
                        ty: Term::Universe(0),
                        body: None,
                        type_info: None,
                    });
                }
                Ok(TacticResult::Success(new_state))
            },
            _ => Err(anyhow!("Tactic not supported in Agda")),
        }
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // Prefer the original .agda file when parse_file stashed its path.
        // The previous `state.goals.is_empty() → Ok(true)` shortcut produced
        // fake-success — Agda's parser doesn't populate goals the way the
        // generic pipeline expects, so genuine files hit it without the
        // solver ever running.
        //
        // Agda checks that the top-level module name matches the file path
        // *relative to its CWD*, so we spawn the process from the file's
        // parent directory — otherwise every non-trivial file trips
        // "module … does not match file name".
        if let Some(source) = state.metadata.get("agda_source").and_then(|v| v.as_str()) {
            super::verdict::required_source("Agda", state, "agda_source")?;
            if let Some(construct) = agda_refusal(source) {
                tracing::warn!(construct, "Agda source is not checked in full; not a proof");
                return Ok(false);
            }
        }
        if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
            let p = std::path::Path::new(path);
            let mut cmd = Command::new(&self.config.executable);
            // A bare file name has an empty parent; keep the current
            // directory then, since `current_dir("")` fails to spawn.
            if let Some(parent) = p.parent().filter(|d| !d.as_os_str().is_empty()) {
                cmd.current_dir(parent);
            }
            let output = cmd
                .args(self.verify_flags())
                .arg(p.file_name().map(std::path::Path::new).unwrap_or(p))
                .output_within(self.config.timeout)
                .await?;
            return Ok(output.status.success());
        }
        if let Some(source) = state.metadata.get("agda_source").and_then(|v| v.as_str()) {
            // Agda wants the file name to match the top-level module name.
            let dir = tempfile::Builder::new()
                .prefix("echidna-agda-")
                .tempdir()
                .context("Agda: tempdir")?;
            let module = module_name(source).unwrap_or("Check");
            let file = format!("{}.agda", module.replace('.', "/"));
            let input = dir.path().join(&file);
            if let Some(parent) = input.parent() {
                tokio::fs::create_dir_all(parent).await?;
            }
            tokio::fs::write(&input, source).await?;
            let output = Command::new(&self.config.executable)
                .current_dir(dir.path())
                .args(self.verify_flags())
                .arg(&file)
                .output_within(self.config.timeout)
                .await?;
            return Ok(output.status.success());
        }

        // `export` writes every theorem as a hole and leaves the goals out, so
        // Agda accepting its text says nothing about this state.
        Err(anyhow!("Agda: no Agda source to check"))
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        let mut output = String::new();
        output.push_str("module Generated where\n\n");
        output.push_str("open import Agda.Builtin.Equality\n");
        output.push_str("open import Agda.Builtin.Nat\n\n");

        for def in &state.context.definitions {
            output.push_str(&format!("{} : {}\n", def.name, self.term_to_agda(&def.ty)));
            output.push_str(&format!(
                "{} = {}\n\n",
                def.name,
                self.term_to_agda(&def.body)
            ));
        }

        for theorem in &state.context.theorems {
            output.push_str(&format!(
                "{} : {}\n",
                theorem.name,
                self.term_to_agda(&theorem.statement)
            ));
            output.push_str(&format!("{} = {{! !}}\n\n", theorem.name));
        }

        Ok(output)
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        let mut suggestions = Vec::new();

        if let Some(goal) = state.goals.first() {
            match &goal.target {
                Term::Pi { .. } => suggestions.push(Tactic::Intro(None)),
                Term::App { func, .. } => {
                    if let Term::Const(name) = func.as_ref() {
                        if name == "≡" || name == "_≡_" {
                            suggestions.push(Tactic::Reflexivity);
                        }
                    }
                },
                _ => {},
            }

            for theorem in &state.context.theorems {
                if suggestions.len() >= limit {
                    break;
                }
                suggestions.push(Tactic::Apply(theorem.name.clone()));
            }
        }

        Ok(
            crate::provers::gnn_augment_tactics(&self.config, state, "agda", suggestions, limit)
                .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        Ok(Vec::new())
    }

    fn config(&self) -> &ProverConfig {
        &self.config
    }

    fn set_config(&mut self, config: ProverConfig) {
        self.config = config;
    }
}

// Parser implementation
fn ws(input: &str) -> IResult<&str, ()> {
    let (input, _) = multispace0(input)?;
    Ok((input, ()))
}

fn identifier(input: &str) -> IResult<&str, String> {
    let (input, first) = alt((alpha1, tag("_"))).parse(input)?;
    let (input, rest) =
        take_while(|c: char| c.is_alphanumeric() || c == '_' || c == '-' || c == '\'')(input)?;
    Ok((input, format!("{}{}", first, rest)))
}

fn parse_module_decl(input: &str) -> IResult<&str, AgdaDecl> {
    let (input, _) = tag("module")(input)?;
    let (input, _) = space1(input)?;
    let (input, name) = identifier(input)?;
    let (input, _) = space0(input)?;
    let (input, _) = tag("where")(input)?;
    Ok((input, AgdaDecl::Module { name }))
}

fn parse_type_sig(input: &str) -> IResult<&str, AgdaDecl> {
    let (input, name) = identifier(input)?;
    let (input, _) = space0(input)?;
    let (input, _) = tag(":")(input)?;
    let (input, _) = space0(input)?;
    let (input, ty) = take_until("\n")(input)?;
    Ok((
        input,
        AgdaDecl::TypeSig {
            name,
            ty: ty.trim().to_string(),
        },
    ))
}

fn parse_postulate(input: &str) -> IResult<&str, AgdaDecl> {
    let (input, _) = tag("postulate")(input)?;
    let (input, _) = multispace1(input)?;
    let (input, name) = identifier(input)?;
    let (input, _) = space0(input)?;
    let (input, _) = tag(":")(input)?;
    let (input, _) = space0(input)?;
    let (input, ty) = take_until("\n")(input)?;
    Ok((
        input,
        AgdaDecl::Postulate {
            name,
            ty: ty.trim().to_string(),
        },
    ))
}

fn parse_import(input: &str) -> IResult<&str, AgdaDecl> {
    let (input, _) = alt((tag("import"), tag("open import"))).parse(input)?;
    let (input, _) = space1(input)?;
    let (input, module) = take_until("\n")(input)?;
    Ok((
        input,
        AgdaDecl::Import {
            module: module.trim().to_string(),
        },
    ))
}

fn parse_decl(input: &str) -> IResult<&str, AgdaDecl> {
    let (input, _) = ws(input)?;
    alt((
        parse_module_decl,
        parse_postulate,
        parse_import,
        parse_type_sig,
    ))
    .parse(input)
}

fn parse_module(input: &str) -> IResult<&str, Vec<AgdaDecl>> {
    many0(parse_decl).parse(input)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn test_agda_backend_creation() {
        let config = ProverConfig {
            executable: PathBuf::from("agda"),
            ..Default::default()
        };
        let backend = AgdaBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::Agda);
    }

    #[test]
    fn test_parse_module() {
        let input = "module Test where\n";
        let (_, decl) = parse_module_decl(input).unwrap();
        match decl {
            AgdaDecl::Module { name } => assert_eq!(name, "Test"),
            _ => panic!("Expected Module"),
        }
    }

    #[test]
    fn test_term_conversion() {
        let config = ProverConfig::default();
        let backend = AgdaBackend::new(config);

        let agda_term = AgdaTerm::Pi(
            "A".to_string(),
            Box::new(AgdaTerm::Set(0)),
            Box::new(AgdaTerm::Var("A".to_string())),
        );

        let term = backend.agda_to_term(&agda_term);
        match term {
            Term::Pi { param, .. } => assert_eq!(param, "A"),
            _ => panic!("Expected Pi type"),
        }
    }

    #[test]
    fn test_agda_to_term_var() {
        let config = ProverConfig::default();
        let backend = AgdaBackend::new(config);

        let term = backend.agda_to_term(&AgdaTerm::Var("x".to_string()));
        assert_eq!(term, Term::Var("x".to_string()));
    }

    #[test]
    fn test_agda_to_term_const() {
        let config = ProverConfig::default();
        let backend = AgdaBackend::new(config);

        let term = backend.agda_to_term(&AgdaTerm::Const("Nat".to_string()));
        assert_eq!(term, Term::Const("Nat".to_string()));
    }

    #[test]
    fn test_agda_to_term_set() {
        let config = ProverConfig::default();
        let backend = AgdaBackend::new(config);

        let term = backend.agda_to_term(&AgdaTerm::Set(0));
        assert_eq!(term, Term::Universe(0));

        let term = backend.agda_to_term(&AgdaTerm::Set(1));
        assert_eq!(term, Term::Universe(1));
    }

    #[test]
    fn test_agda_to_term_hole() {
        let config = ProverConfig::default();
        let backend = AgdaBackend::new(config);

        let term = backend.agda_to_term(&AgdaTerm::Hole("42".to_string()));
        assert_eq!(term, Term::Meta(42));
    }

    #[test]
    fn test_agda_to_term_lambda() {
        let config = ProverConfig::default();
        let backend = AgdaBackend::new(config);

        let agda_term = AgdaTerm::Lambda(
            "x".to_string(),
            Some(Box::new(AgdaTerm::Const("Nat".to_string()))),
            Box::new(AgdaTerm::Var("x".to_string())),
        );

        let term = backend.agda_to_term(&agda_term);
        match term {
            Term::Lambda { param, .. } => assert_eq!(param, "x"),
            _ => panic!("Expected Lambda"),
        }
    }

    #[test]
    fn test_agda_to_term_app() {
        let config = ProverConfig::default();
        let backend = AgdaBackend::new(config);

        let agda_term = AgdaTerm::App(
            Box::new(AgdaTerm::Const("suc".to_string())),
            vec![AgdaTerm::Var("n".to_string())],
        );

        let term = backend.agda_to_term(&agda_term);
        match term {
            Term::App { func, args } => {
                assert_eq!(*func, Term::Const("suc".to_string()));
                assert_eq!(args.len(), 1);
            },
            _ => panic!("Expected App"),
        }
    }

    #[test]
    fn test_term_to_agda_set() {
        let config = ProverConfig::default();
        let backend = AgdaBackend::new(config);

        assert_eq!(backend.term_to_agda(&Term::Universe(0)), "Set");
        assert_eq!(backend.term_to_agda(&Term::Universe(1)), "Set1");
    }

    #[test]
    fn test_term_to_agda_var() {
        let config = ProverConfig::default();
        let backend = AgdaBackend::new(config);

        assert_eq!(backend.term_to_agda(&Term::Var("x".to_string())), "x");
    }

    #[test]
    fn test_term_to_agda_meta() {
        let config = ProverConfig::default();
        let backend = AgdaBackend::new(config);

        assert_eq!(backend.term_to_agda(&Term::Meta(5)), "?5");
    }

    #[test]
    fn test_term_to_agda_hole() {
        let config = ProverConfig::default();
        let backend = AgdaBackend::new(config);

        let result = backend.term_to_agda(&Term::Hole("todo".to_string()));
        assert!(result.contains("todo"));
    }

    #[test]
    fn test_parse_type_expr_set() {
        let config = ProverConfig::default();
        let backend = AgdaBackend::new(config);

        let term = backend.parse_type_expr("Set");
        assert_eq!(term, Term::Universe(0));
    }

    #[test]
    fn test_parse_type_expr_const() {
        let config = ProverConfig::default();
        let backend = AgdaBackend::new(config);

        let term = backend.parse_type_expr("Nat");
        assert_eq!(term, Term::Const("Nat".to_string()));
    }

    /// `(source, proved)`. Real Agda 2.6.3 exits 0 on every row.
    const VERDICT_SOURCES: &[(&str, bool)] = &[
        ("module Check where\n\ndata B : Set where\n  t : B\n", true),
        (
            "{-# OPTIONS --allow-unsolved-metas #-}\nmodule Check where\ny : F\ny = ?\n",
            false,
        ),
        (
            "module Check where\n{-# TERMINATING #-}\ny : F\ny = y\n",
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
        let backend = AgdaBackend::new(ProverConfig {
            executable: exe,
            timeout: 10,
            ..ProverConfig::default()
        });
        for (source, want) in VERDICT_SOURCES {
            let state = backend.parse_string(source).await.unwrap();
            let got = backend.verify_proof(&state).await.unwrap_or(false);
            assert_eq!(got, *want, "from a string: {source:?}");
            let file = dir.path().join("Check.agda");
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

    #[test]
    fn verdict_only_pragmas_are_refused() {
        assert!(agda_refusal("-- TERMINATING, --type-in-type\nmodule A where").is_none());
        assert_eq!(module_name("-- x\nmodule A.B where\n"), Some("A.B"));
        assert_eq!(module_name("y : Set\n"), None);
    }

    /// No tactic is run here, so none may close a goal; the agent takes QED
    /// for a proof.
    #[tokio::test]
    async fn verdict_an_unchecked_tactic_closes_nothing() {
        let backend = AgdaBackend::new(ProverConfig::default());
        let mut state = ProofState::default();
        state.goals.push(Goal {
            id: "g".to_string(),
            target: Term::Const("Void".to_string()),
            hypotheses: vec![],
        });
        for tactic in [
            Tactic::Reflexivity,
            Tactic::Exact(Term::Const("nonsense".to_string())),
        ] {
            let result = backend.apply_tactic(&state, &tactic).await.unwrap();
            assert!(matches!(result, TacticResult::Error(_)), "{tactic:?}");
        }
    }
}
