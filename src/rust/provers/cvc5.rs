// SPDX-FileCopyrightText: 2025 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

#![allow(dead_code)]

//! CVC5 SMT solver backend for ECHIDNA
//!
//! CVC5 is a Tier 1 SMT solver, successor to CVC4, with strong support for:
//! - SMT-LIB 2.0 standard
//! - String and sequence theories
//! - Sets and relations
//! - Separation logic

use anyhow::{anyhow, Context as AnyhowContext, Result};
use async_trait::async_trait;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex};
use tokio::fs;

use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};
use crate::provers::outcome::{classify_anyhow_error, ProverOutcome};
use crate::provers::smt_verdict::{conjoin, script_verdict, ScriptVerdict};
use crate::provers::{ProverBackend, ProverConfig, ProverKind};

/// CVC5 backend configuration
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CVC5Config {
    #[serde(flatten)]
    pub base: ProverConfig,
    pub produce_proofs: bool,
    pub produce_models: bool,
    pub produce_unsat_cores: bool,
    pub incremental: bool,
    pub cvc5_options: HashMap<String, String>,
}

impl Default for CVC5Config {
    fn default() -> Self {
        let mut cvc5_options = HashMap::new();
        cvc5_options.insert("strings-exp".to_string(), "true".to_string());
        CVC5Config {
            base: ProverConfig::default(),
            produce_proofs: true,
            produce_models: true,
            produce_unsat_cores: false,
            incremental: true,
            cvc5_options,
        }
    }
}

/// CVC5 SMT solver backend
pub struct CVC5Backend {
    config: CVC5Config,
    process: Arc<Mutex<Option<CVC5Process>>>,
}

struct CVC5Process {
    child: Child,
    stdin: std::process::ChildStdin,
    stdout: BufReader<std::process::ChildStdout>,
    command_count: usize,
    stack_depth: usize,
}

impl CVC5Backend {
    /// Run the submitted script, or a query built from the state's goals when
    /// there is none, and read its verdict.
    async fn run_state(&self, state: &ProofState) -> Result<ScriptVerdict> {
        // Prefer the original SMT-LIB source when parse_file / parse_string
        // stashed it.  Skipping the Term IR round-trip is the only way to
        // keep non-trivial CVC5 inputs intact.
        let commands =
            if let Some(source) = state.metadata.get("cvc5_source").and_then(|v| v.as_str()) {
                source.to_string()
            } else {
                let mut s = String::new();
                s.push_str("(set-logic ALL)\n");
                for var in &state.context.variables {
                    let ty = self.term_to_smtlib(&var.ty)?;
                    s.push_str(&format!("(declare-const {} {})\n", var.name, ty));
                }
                let goals = state
                    .goals
                    .iter()
                    .map(|g| self.term_to_smtlib(&g.target))
                    .collect::<Result<Vec<_>>>()?;
                if let Some(goals) = conjoin(&goals) {
                    s.push_str(&format!("(assert (not {goals}))\n"));
                }
                s.push_str("(check-sat)\n");
                s
            };

        let temp_file = std::env::temp_dir().join(format!(
            "echidna_cvc5_verify_{}.smt2",
            crate::ids::temp_token()
        ));
        fs::write(&temp_file, &commands)
            .await
            .context("Failed to write CVC5 temp file")?;

        // Killed when dropped, so a run abandoned at the time limit does not
        // keep a core busy.
        let limit = self.config.base.timeout;
        let output = tokio::time::timeout(
            std::time::Duration::from_secs(limit),
            tokio::process::Command::new(&self.config.base.executable)
                .arg("--lang=smt2")
                .arg(&temp_file)
                .stdin(Stdio::null())
                .kill_on_drop(true)
                .output(),
        )
        .await;

        let _ = fs::remove_file(&temp_file).await;
        let output = output
            .map_err(|_| anyhow!("CVC5 execution timeout after {limit} seconds"))?
            .context("Failed to spawn CVC5")?;

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            let stdout = String::from_utf8_lossy(&output.stdout);
            let combined = format!("{}{}", stdout, stderr);
            return Err(anyhow!("CVC5 failed: {}", combined.trim()));
        }

        let stdout = String::from_utf8_lossy(&output.stdout);
        Ok(script_verdict(&commands, &stdout))
    }

    pub fn new(config: ProverConfig) -> Self {
        CVC5Backend {
            config: CVC5Config {
                base: config,
                ..Default::default()
            },
            process: Arc::new(Mutex::new(None)),
        }
    }

    pub fn with_config(config: CVC5Config) -> Self {
        CVC5Backend {
            config,
            process: Arc::new(Mutex::new(None)),
        }
    }

    fn start_process(&self) -> Result<CVC5Process> {
        let mut cmd = Command::new(&self.config.base.executable);
        cmd.arg("--interactive").arg("--lang=smt2");

        if self.config.produce_proofs {
            cmd.arg("--dump-proofs").arg("--proof-mode=full");
        }
        if self.config.produce_models {
            cmd.arg("--produce-models");
        }
        if self.config.produce_unsat_cores {
            cmd.arg("--produce-unsat-cores");
        }
        if self.config.incremental {
            cmd.arg("--incremental");
        }

        for (key, value) in &self.config.cvc5_options {
            cmd.arg(format!("--{}", key));
            if !value.is_empty() && value != "true" {
                cmd.arg(value);
            }
        }

        for arg in &self.config.base.args {
            cmd.arg(arg);
        }

        cmd.stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());

        let mut child = cmd.spawn().context("Failed to spawn CVC5 process")?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| anyhow!("Failed to open CVC5 stdin"))?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| anyhow!("Failed to open CVC5 stdout"))?;

        Ok(CVC5Process {
            child,
            stdin,
            stdout: BufReader::new(stdout),
            command_count: 0,
            stack_depth: 0,
        })
    }

    fn get_process(&self) -> Result<std::sync::MutexGuard<'_, Option<CVC5Process>>> {
        let mut guard = self
            .process
            .lock()
            .map_err(|e| anyhow!("Failed to lock process: {}", e))?;
        if guard.is_none() {
            *guard = Some(self.start_process()?);
        }
        Ok(guard)
    }

    fn send_command(&self, command: &str) -> Result<String> {
        let mut guard = self.get_process()?;
        let process = guard
            .as_mut()
            .ok_or_else(|| anyhow!("CVC5 process not initialized"))?;

        writeln!(process.stdin, "{}", command).context("Failed to write to CVC5 stdin")?;
        process
            .stdin
            .flush()
            .context("Failed to flush CVC5 stdin")?;
        process.command_count += 1;

        let mut response = String::new();
        let mut depth = 0;
        let mut in_string = false;
        let mut escape_next = false;

        loop {
            let mut line = String::new();
            let bytes_read = process
                .stdout
                .read_line(&mut line)
                .context("Failed to read from CVC5 stdout")?;
            if bytes_read == 0 {
                return Err(anyhow!("CVC5 process closed unexpectedly"));
            }

            response.push_str(&line);

            for ch in line.chars() {
                if escape_next {
                    escape_next = false;
                    continue;
                }
                match ch {
                    '\\' if in_string => escape_next = true,
                    '"' => in_string = !in_string,
                    '(' if !in_string => depth += 1,
                    ')' if !in_string => {
                        depth -= 1;
                        if depth == 0 && !response.trim().is_empty() {
                            return Ok(response.trim().to_string());
                        }
                    },
                    _ => {},
                }
            }

            if depth == 0 && !response.trim().is_empty() {
                let trimmed = response.trim();
                if matches!(
                    trimmed,
                    "sat" | "unsat" | "unknown" | "success" | "unsupported"
                ) {
                    return Ok(trimmed.to_string());
                }
                if trimmed.starts_with("(error") {
                    return Err(anyhow!("CVC5 error: {}", trimmed));
                }
            }
        }
    }

    fn push_context(&self) -> Result<()> {
        self.send_command("(push 1)")?;
        let mut guard = self.get_process()?;
        if let Some(process) = guard.as_mut() {
            process.stack_depth += 1;
        }
        Ok(())
    }

    fn pop_context(&self) -> Result<()> {
        let mut guard = self.get_process()?;
        if let Some(process) = guard.as_mut() {
            if process.stack_depth == 0 {
                return Err(anyhow!("Cannot pop: stack is empty"));
            }
            drop(guard);
            self.send_command("(pop 1)")?;
            guard = self.get_process()?;
            if let Some(process) = guard.as_mut() {
                process.stack_depth -= 1;
            }
        }
        Ok(())
    }

    fn check_sat(&self) -> Result<SmtResult> {
        let response = self.send_command("(check-sat)")?;
        match response.as_str() {
            "sat" => Ok(SmtResult::Sat),
            "unsat" => Ok(SmtResult::Unsat),
            "unknown" => Ok(SmtResult::Unknown),
            _ => Err(anyhow!("Unexpected check-sat response: {}", response)),
        }
    }

    fn get_model(&self) -> Result<String> {
        self.send_command("(get-model)")
    }

    fn get_proof(&self) -> Result<String> {
        self.send_command("(get-proof)")
    }

    fn get_unsat_core(&self) -> Result<Vec<String>> {
        let response = self.send_command("(get-unsat-core)")?;
        Self::parse_unsat_core(&response)
    }

    fn parse_unsat_core(response: &str) -> Result<Vec<String>> {
        let trimmed = response.trim();
        if !trimmed.starts_with('(') || !trimmed.ends_with(')') {
            return Err(anyhow!("Invalid unsat core format"));
        }
        let inner = &trimmed[1..trimmed.len() - 1];
        Ok(inner.split_whitespace().map(|s| s.to_string()).collect())
    }

    fn term_to_smtlib(&self, term: &Term) -> Result<String> {
        match term {
            Term::Var(name) => Ok(name.clone()),
            Term::Const(name) => Ok(name.clone()),
            Term::App { func, args } => {
                let func_str = self.term_to_smtlib(func)?;
                if args.is_empty() {
                    Ok(func_str)
                } else {
                    let args_str: Result<Vec<String>> =
                        args.iter().map(|arg| self.term_to_smtlib(arg)).collect();
                    Ok(format!("({} {})", func_str, args_str?.join(" ")))
                }
            },
            Term::Lambda {
                param,
                param_type,
                body,
            } => {
                let body_str = self.term_to_smtlib(body)?;
                if let Some(ty) = param_type {
                    let ty_str = self.term_to_smtlib(ty)?;
                    Ok(format!("(lambda (({} {})) {})", param, ty_str, body_str))
                } else {
                    Err(anyhow!("Lambda requires type annotation for SMT-LIB"))
                }
            },
            Term::ProverSpecific { prover, data } => {
                if prover == "cvc5" || prover == "smtlib" {
                    data.as_str()
                        .map(|s| s.to_string())
                        .ok_or_else(|| anyhow!("Invalid prover-specific term"))
                } else {
                    Err(anyhow!("Cannot convert {} term to SMT-LIB", prover))
                }
            },
            _ => Err(anyhow!("Unsupported term type for SMT-LIB: {:?}", term)),
        }
    }

    fn smtlib_to_term(&self, smtlib: &str) -> Result<Term> {
        let trimmed = smtlib.trim();
        if !trimmed.starts_with('(') {
            if trimmed
                .chars()
                .next()
                .map(|c| c.is_uppercase())
                .unwrap_or(false)
            {
                return Ok(Term::Const(trimmed.to_string()));
            } else {
                return Ok(Term::Var(trimmed.to_string()));
            }
        }

        let inner = &trimmed[1..trimmed.len() - 1];
        let parts = Self::parse_sexp_parts(inner)?;

        if parts.is_empty() {
            return Err(anyhow!("Empty S-expression"));
        }

        if parts[0] == "lambda" {
            if parts.len() < 3 {
                return Err(anyhow!("Invalid lambda expression"));
            }
            return Ok(Term::ProverSpecific {
                prover: "smtlib".to_string(),
                data: serde_json::Value::String(smtlib.to_string()),
            });
        }

        let func = Box::new(self.smtlib_to_term(&parts[0])?);
        let args: Result<Vec<Term>> = parts[1..].iter().map(|p| self.smtlib_to_term(p)).collect();

        Ok(Term::App { func, args: args? })
    }

    fn parse_sexp_parts(s: &str) -> Result<Vec<String>> {
        let mut parts = Vec::new();
        let mut current = String::new();
        let mut depth = 0;
        let mut in_string = false;
        let mut escape_next = false;

        for ch in s.chars() {
            if escape_next {
                current.push(ch);
                escape_next = false;
                continue;
            }
            match ch {
                '\\' if in_string => {
                    escape_next = true;
                    current.push(ch);
                },
                '"' => {
                    in_string = !in_string;
                    current.push(ch);
                },
                '(' if !in_string => {
                    depth += 1;
                    current.push(ch);
                },
                ')' if !in_string => {
                    depth -= 1;
                    current.push(ch);
                },
                ' ' | '\t' | '\n' if !in_string && depth == 0 => {
                    if !current.is_empty() {
                        parts.push(current.clone());
                        current.clear();
                    }
                },
                _ => {
                    current.push(ch);
                },
            }
        }

        if !current.is_empty() {
            parts.push(current);
        }

        Ok(parts)
    }

    async fn parse_smtlib_content(&self, content: &str) -> Result<ProofState> {
        let lines: Vec<&str> = content.lines().collect();
        let mut state = ProofState {
            goals: vec![],
            context: crate::core::Context::default(),
            proof_script: vec![],
            metadata: HashMap::new(),
        };

        state
            .metadata
            .insert("prover".to_string(), serde_json::json!("cvc5"));
        state
            .metadata
            .insert("format".to_string(), serde_json::json!("smtlib2"));

        let mut assertions = Vec::new();

        for line in lines {
            let trimmed = line.trim();
            if trimmed.is_empty() || trimmed.starts_with(';') {
                continue;
            }
            if trimmed.starts_with("(declare-const") {
                let inner = trimmed
                    .trim_start_matches("(declare-const")
                    .trim_end_matches(')')
                    .trim();
                let mut parts = inner.splitn(2, ' ');
                if let (Some(name), Some(ty)) = (parts.next(), parts.next()) {
                    state.context.variables.push(crate::core::Variable {
                        name: name.to_string(),
                        ty: Term::Const(ty.trim().to_string()),
                        type_info: None,
                    });
                }
                continue;
            }
            // SMT-LIB `(declare-fun x () T)` is syntactic sugar for
            // `(declare-const x T)` when the parameter list is empty.
            // Tests use this form — previously it was silently dropped,
            // so CVC5 later rejected `x` with "Symbol 'x' not declared"
            // and the cross-prover smoke test failed even though Z3
            // accepted the same input.
            if trimmed.starts_with("(declare-fun") {
                let inner = trimmed
                    .trim_start_matches("(declare-fun")
                    .trim_end_matches(')')
                    .trim();
                // Expect: "<name> ( <params>... ) <return-type>"
                if let Some(name_end) = inner.find(char::is_whitespace) {
                    let name = inner[..name_end].trim();
                    let rest = inner[name_end..].trim();
                    if let Some(params_end) = rest.find(')') {
                        let params = rest[..=params_end].trim();
                        let return_ty = rest[params_end + 1..].trim();
                        // Only nullary functions map cleanly to variables.
                        if params == "()" && !name.is_empty() && !return_ty.is_empty() {
                            state.context.variables.push(crate::core::Variable {
                                name: name.to_string(),
                                ty: Term::Const(return_ty.to_string()),
                                type_info: None,
                            });
                        }
                    }
                }
                continue;
            }
            if trimmed.starts_with("(assert") {
                // `trim_end_matches(')')` is greedy — it strips ALL trailing
                // `)` chars, which corrupts balanced forms.  `(assert (= x x))`
                // would become `(= x x` and the outer parser then misses one
                // argument (producing `(= x)`).  Strip exactly one closing
                // paren, matching the one the `(assert` opened.
                let inner = trimmed
                    .trim_start_matches("(assert")
                    .trim()
                    .strip_suffix(')')
                    .unwrap_or(trimmed.trim_start_matches("(assert").trim())
                    .trim();
                assertions.push(inner.to_string());
            }
            if trimmed.starts_with("(check-sat") && !assertions.is_empty() {
                let combined = if assertions.len() == 1 {
                    assertions[0].clone()
                } else {
                    format!("(and {})", assertions.join(" "))
                };
                let goal_term = self.smtlib_to_term(&combined)?;
                state.goals.push(Goal {
                    id: "smt_goal".to_string(),
                    target: goal_term,
                    hypotheses: vec![],
                });
            }
        }

        if state.goals.is_empty() && !assertions.is_empty() {
            let combined = if assertions.len() == 1 {
                assertions[0].clone()
            } else {
                format!("(and {})", assertions.join(" "))
            };
            let goal_term = self.smtlib_to_term(&combined)?;
            state.goals.push(Goal {
                id: "smt_goal".to_string(),
                target: goal_term,
                hypotheses: vec![],
            });
        }

        Ok(state)
    }

    fn reset(&self) -> Result<()> {
        let mut guard = self
            .process
            .lock()
            .map_err(|e| anyhow!("Failed to lock process: {}", e))?;
        if let Some(mut process) = guard.take() {
            let _ = process.child.kill();
            let _ = process.child.wait();
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SmtResult {
    Sat,
    Unsat,
    Unknown,
}

#[async_trait]
impl ProverBackend for CVC5Backend {
    fn kind(&self) -> ProverKind {
        ProverKind::CVC5
    }

    async fn version(&self) -> Result<String> {
        let output = super::version_probe::run(&self.config.base, &["--version"])
            .await
            .context("Failed to execute CVC5")?;
        if !output.status.success() {
            anyhow::bail!("CVC5 version probe failed: {}", output.status);
        }
        let version_str = String::from_utf8_lossy(&output.stdout);
        Ok(version_str.lines().next().unwrap_or("unknown").to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .context(format!("Failed to read file: {:?}", path))?;
        let mut state = self.parse_string(&content).await?;
        state.metadata.insert(
            "source_path".to_string(),
            serde_json::Value::String(path.to_string_lossy().into_owned()),
        );
        Ok(state)
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut state = self.parse_smtlib_content(content).await?;
        state.metadata.insert(
            "cvc5_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        Ok(state)
    }

    async fn apply_tactic(&self, state: &ProofState, tactic: &Tactic) -> Result<TacticResult> {
        match tactic {
            Tactic::Custom {
                prover,
                command,
                args,
            } if prover == "cvc5" || prover == "smt" => {
                let full_command = if args.is_empty() {
                    command.clone()
                } else {
                    format!("({} {})", command, args.join(" "))
                };

                let response = self.send_command(&full_command)?;

                if command == "check-sat" {
                    match response.as_str() {
                        "unsat" => Ok(TacticResult::QED),
                        "sat" => {
                            let model = self.get_model().ok();
                            let mut new_state = state.clone();
                            if let Some(m) = model {
                                new_state
                                    .metadata
                                    .insert("counterexample".to_string(), serde_json::json!(m));
                            }
                            Ok(TacticResult::Error(
                                "Formula is satisfiable (not a tautology)".to_string(),
                            ))
                        },
                        "unknown" => Ok(TacticResult::Error("Solver returned unknown".to_string())),
                        _ => Ok(TacticResult::Success(state.clone())),
                    }
                } else if response == "success" {
                    Ok(TacticResult::Success(state.clone()))
                } else {
                    let mut new_state = state.clone();
                    new_state
                        .metadata
                        .insert("last_response".to_string(), serde_json::json!(response));
                    Ok(TacticResult::Success(new_state))
                }
            },
            Tactic::Simplify => Ok(TacticResult::Success(state.clone())),
            _ => Err(anyhow!("Tactic not supported by CVC5: {:?}", tactic)),
        }
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        if state.goals.is_empty() && !state.metadata.contains_key("cvc5_source") {
            return Ok(true);
        }
        Ok(self.run_state(state).await? == ScriptVerdict::Discharged)
    }

    async fn check(&self, state: &ProofState) -> Result<ProverOutcome> {
        let start = std::time::Instant::now();
        let elapsed_ms = || start.elapsed().as_millis() as u64;
        if state.goals.is_empty() && !state.metadata.contains_key("cvc5_source") {
            return Ok(ProverOutcome::Proved {
                elapsed_ms: elapsed_ms(),
            });
        }
        Ok(match self.run_state(state).await {
            Ok(verdict) => verdict.into_outcome("CVC5", elapsed_ms()),
            Err(e) => classify_anyhow_error(&e, self.config.base.timeout),
        })
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        let mut output = String::new();
        output.push_str("; Generated by ECHIDNA CVC5 backend\n");
        output.push_str("(set-logic ALL)\n");
        if self.config.produce_models {
            output.push_str("(set-option :produce-models true)\n");
        }
        if self.config.produce_proofs {
            output.push_str("(set-option :produce-proofs true)\n");
        }
        output.push('\n');
        for def in &state.context.definitions {
            let ty = self.term_to_smtlib(&def.ty)?;
            let body = self.term_to_smtlib(&def.body)?;
            output.push_str(&format!("(define-fun {} () {} {})\n", def.name, ty, body));
        }
        output.push('\n');
        // As in the Z3 backend: a parsed script's goals are its assertions,
        // any other goal is a claim and is exported negated.
        let goals = state
            .goals
            .iter()
            .map(|g| self.term_to_smtlib(&g.target))
            .collect::<Result<Vec<_>>>()?;
        if state.metadata.contains_key("cvc5_source") {
            for (goal, smtlib) in state.goals.iter().zip(&goals) {
                output.push_str(&format!("; Goal: {}\n", goal.id));
                output.push_str(&format!("(assert {})\n", smtlib));
            }
        } else if let Some(goals) = conjoin(&goals) {
            output.push_str("; Negation of the goals: unsat means they hold\n");
            output.push_str(&format!("(assert (not {goals}))\n"));
        }
        output.push_str("\n(check-sat)\n");
        if self.config.produce_models && state.metadata.contains_key("cvc5_source") {
            output.push_str("(get-model)\n");
        }
        output.push_str("(exit)\n");
        Ok(output)
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        let mut tactics = vec![Tactic::Custom {
            prover: "cvc5".to_string(),
            command: "check-sat".to_string(),
            args: vec![],
        }];
        if limit > 1 {
            tactics.push(Tactic::Simplify);
        }
        if limit > 2 {
            tactics.push(Tactic::Custom {
                prover: "cvc5".to_string(),
                command: "get-model".to_string(),
                args: vec![],
            });
        }
        if limit > 3 && self.config.produce_proofs {
            tactics.push(Tactic::Custom {
                prover: "cvc5".to_string(),
                command: "get-proof".to_string(),
                args: vec![],
            });
        }
        Ok(
            crate::provers::gnn_augment_tactics(&self.config.base, state, "cvc5", tactics, limit)
                .await,
        )
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        Ok(vec![])
    }

    fn config(&self) -> &ProverConfig {
        &self.config.base
    }

    fn set_config(&mut self, config: ProverConfig) {
        self.config.base = config;
        let _ = self.reset();
    }
}

impl Drop for CVC5Backend {
    fn drop(&mut self) {
        let _ = self.reset();
    }
}

pub mod string_examples {
    pub fn string_concat_length() -> String {
        r#"(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (= (str.len (str.++ x y)) (+ (str.len x) (str.len y))))
(check-sat)"#
            .to_string()
    }

    pub fn string_substring() -> String {
        r#"(set-logic QF_SLIA)
(declare-const s String)
(assert (= (str.len s) 10))
(assert (= (str.substr s 0 5) "hello"))
(assert (= (str.substr s 5 5) "world"))
(check-sat)
(get-model)"#
            .to_string()
    }

    pub fn string_contains() -> String {
        r#"(set-logic QF_SLIA)
(declare-const s String)
(assert (str.contains s "abc"))
(assert (not (str.contains s "xyz")))
(assert (< (str.len s) 10))
(check-sat)
(get-model)"#
            .to_string()
    }

    pub fn regex_match() -> String {
        r#"(set-logic QF_SLIA)
(declare-const email String)
(assert (str.in.re email (re.++ (re.+ (re.range "a" "z")) (str.to.re "@") (re.+ (re.range "a" "z")) (str.to.re ".") (re.+ (re.range "a" "z")))))
(assert (= (str.len email) 15))
(check-sat)
(get-model)"#.to_string()
    }
}

pub mod sequence_examples {
    pub fn sequence_ops() -> String {
        r#"(set-logic QF_SLIA)
(declare-const s (Seq Int))
(declare-const t (Seq Int))
(assert (= (seq.len s) 5))
(assert (= (seq.nth s 0) 1))
(assert (= (seq.nth s 4) 5))
(assert (= t (seq.++ s s)))
(assert (= (seq.len t) 10))
(check-sat)
(get-model)"#
            .to_string()
    }

    pub fn sequence_contains() -> String {
        r#"(set-logic QF_SLIA)
(declare-const s (Seq Int))
(declare-const sub (Seq Int))
(assert (seq.contains s sub))
(assert (= (seq.len sub) 3))
(assert (= (seq.nth sub 0) 42))
(check-sat)
(get-model)"#
            .to_string()
    }
}

pub mod sets_examples {
    pub fn set_ops() -> String {
        r#"(set-logic QF_ALL)
(declare-const A (Set Int))
(declare-const B (Set Int))
(assert (set.member 1 A))
(assert (set.member 2 A))
(assert (set.member 2 B))
(assert (set.member 3 B))
(assert (= (set.card (set.inter A B)) 1))
(check-sat)
(get-model)"#
            .to_string()
    }

    pub fn relation_ops() -> String {
        r#"(set-logic QF_ALL)
(declare-const R (Relation Int Int))
(assert (set.member (tuple 1 2) R))
(assert (set.member (tuple 2 3) R))
(assert (set.member (tuple 1 3) (rel.tclosure R)))
(check-sat)"#
            .to_string()
    }
}

pub mod separation_logic_examples {
    pub fn sep_logic_basic() -> String {
        r#"(set-logic QF_ALL)
(declare-const x Int)
(declare-const y Int)
(assert (sep (pto x 1) (pto y 2)))
(assert (distinct x y))
(check-sat)"#
            .to_string()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sexp_parser() {
        let result = CVC5Backend::parse_sexp_parts("f x y");
        assert!(result.is_ok());
        assert_eq!(result.unwrap(), vec!["f", "x", "y"]);
    }

    #[test]
    fn test_sexp_parser_nested() {
        let result = CVC5Backend::parse_sexp_parts("f (g x) y");
        assert!(result.is_ok());
        assert_eq!(result.unwrap(), vec!["f", "(g x)", "y"]);
    }

    #[test]
    fn test_unsat_core_parser() {
        let core = "(a b c)";
        let result = CVC5Backend::parse_unsat_core(core);
        assert!(result.is_ok());
        assert_eq!(result.unwrap(), vec!["a", "b", "c"]);
    }

    #[tokio::test]
    async fn test_backend_creation() {
        let config = ProverConfig {
            executable: PathBuf::from("cvc5"),
            ..Default::default()
        };
        let backend = CVC5Backend::new(config);
        assert_eq!(backend.kind(), ProverKind::CVC5);
    }

    #[tokio::test]
    async fn test_string_examples() {
        assert!(!string_examples::string_concat_length().is_empty());
        assert!(!string_examples::string_substring().is_empty());
        assert!(!string_examples::string_contains().is_empty());
        assert!(!string_examples::regex_match().is_empty());
    }
}
