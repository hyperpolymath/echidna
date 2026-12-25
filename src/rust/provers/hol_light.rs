// SPDX-FileCopyrightText: 2025 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

#![allow(dead_code)]

//! HOL Light theorem prover backend
//!
//! HOL Light is a Tier 2 prover (complexity 3/5) written in OCaml with a powerful tactic-based
//! proof system. It's part of the HOL family (Higher-Order Logic) and known for its small
//! trusted kernel and extensive library.
//!
//! Key features:
//! - OCaml-based with interactive REPL
//! - LCF-style proof kernel (small trusted base)
//! - Rich tactic system (REWRITE_TAC, MESON_TAC, SIMP_TAC, etc.)
//! - Standard library with fundamental mathematics
//! - Term-level proof objects
//! - ML metaprogramming for proof automation
//!
//! ## Complexity: 3/5
//! - OCaml process interaction required
//! - ML parsing for tactics and terms
//! - Interactive session management
//! - Implementation time: ~2 weeks

use anyhow::{anyhow, Context as AnyhowContext, Result};
use async_trait::async_trait;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Stdio;
use tokio::fs;
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader};
use tokio::process::{Child, ChildStdin, ChildStdout, Command};
use tokio::sync::Mutex;
use tracing::{debug, info, trace, warn};

use crate::core::{
    Context as ProofContext, Definition, Goal, ProofState, Tactic, TacticResult, Term, Theorem,
};
use crate::provers::{verdict, ProverBackend, ProverConfig, ProverKind};

/// HOL Light backend implementation
pub struct HolLightBackend {
    config: ProverConfig,
    session: Mutex<Option<HolLightSession>>,
    library_loaded: Mutex<bool>,
}

impl HolLightBackend {
    pub fn new(config: ProverConfig) -> Self {
        Self {
            config,
            session: Mutex::new(None),
            library_loaded: Mutex::new(false),
        }
    }

    /// The `ocaml` binary to run: `config.executable`, or `ocaml` from PATH
    /// when none is set. Taking it from the config lets dispatch run the
    /// binary the integrity checker hashed.
    fn ocaml(&self) -> &Path {
        if self.config.executable.as_os_str().is_empty() {
            Path::new(ProverKind::HOLLight.default_executable())
        } else {
            &self.config.executable
        }
    }

    /// Start HOL Light OCaml session
    async fn start_session(&self) -> Result<HolLightSession> {
        info!("Starting HOL Light OCaml session");

        // HOL Light is typically invoked via ocaml with hol.ml loaded
        let hol_dir = self
            .config
            .library_paths
            .first()
            .cloned()
            .unwrap_or_else(|| PathBuf::from("/usr/local/lib/hol_light"));

        let hol_ml = hol_dir.join("hol.ml");

        // Start OCaml with HOL Light loaded
        let mut child = Command::new(self.ocaml())
            .current_dir(&hol_dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .context("Failed to start OCaml for HOL Light")?;

        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| anyhow!("Failed to capture stdin"))?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| anyhow!("Failed to capture stdout"))?;

        let mut session = HolLightSession {
            process: child,
            stdin,
            stdout: BufReader::new(stdout),
            command_counter: 0,
        };

        // Load HOL Light core
        if hol_ml.exists() {
            session
                .send_command(&format!("#use \"{}\";;", hol_ml.display()))
                .await?;
            info!("HOL Light core loaded");
        } else {
            warn!(
                "HOL Light core file not found at {:?}, continuing without it",
                hol_ml
            );
        }

        Ok(session)
    }

    /// Run `script` in a fresh HOL Light and report whether all of it was
    /// accepted without a new axiom and without an open goal.
    ///
    /// A fresh process, because an earlier script can redefine `prove` for
    /// everything after it. HOL Light prints nothing special when a script
    /// passes, and the OCaml toplevel exits 0 after an exception, so the
    /// verdict is a line of our own: see [`checked_script`].
    async fn check_script(&self, script: &str) -> Result<bool> {
        if !script.contains('`') {
            return Err(anyhow!(
                "HOL Light: the script has no HOL term, so it proves nothing"
            ));
        }
        if script.contains("use_file_raise_failure") {
            return Err(anyhow!(
                "HOL Light: the script changes how load failures are reported"
            ));
        }
        let hol_dir = self
            .config
            .library_paths
            .first()
            .cloned()
            .unwrap_or_else(|| PathBuf::from("/usr/local/lib/hol_light"));
        let hol_ml = hol_dir.join("hol.ml");
        if !hol_ml.exists() {
            return Err(anyhow!("HOL Light: {} not found", hol_ml.display()));
        }

        let dir = tempfile::Builder::new()
            .prefix("echidna-hol-light-")
            .tempdir()
            .context("Failed to create HOL Light temp dir")?;
        let input = dir.path().join("check.ml");
        let token = crate::ids::temp_token();
        fs::write(&input, checked_script(script, &token)).await?;

        let mut child = Command::new(self.ocaml())
            .current_dir(&hol_dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .kill_on_drop(true)
            .spawn()
            .context("Failed to start OCaml for HOL Light")?;
        if let Some(mut stdin) = child.stdin.take() {
            let commands = format!(
                "#use \"{}\";;\nuse_file_raise_failure := true;;\n#use \"{}\";;\n",
                hol_ml.display(),
                input.display()
            );
            // A prover that exits early closes the pipe; its output says why.
            let _ = stdin.write_all(commands.as_bytes()).await;
        }
        let output = child.wait_with_output().await?;
        verdict::require_success("HOL Light", &output)?;
        script_verdict(&String::from_utf8_lossy(&output.stdout), &token)
    }

    /// Get or create active session
    async fn get_session(&self) -> Result<()> {
        let mut session_lock = self.session.lock().await;

        if session_lock.is_none() {
            *session_lock = Some(self.start_session().await?);
        }

        Ok(())
    }

    /// Execute HOL Light command
    async fn execute_command(&self, command: &str) -> Result<String> {
        self.get_session().await?;

        let mut session_lock = self.session.lock().await;
        let session = session_lock
            .as_mut()
            .ok_or_else(|| anyhow!("No active session"))?;

        session.send_command(command).await
    }

    /// Load HOL Light standard library
    async fn load_library(&self) -> Result<()> {
        let mut loaded = self.library_loaded.lock().await;

        if *loaded {
            return Ok(());
        }

        info!("Loading HOL Light standard library");

        // Load essential libraries
        let libraries = vec![
            "bool.ml",
            "equal.ml",
            "ind_defs.ml",
            "pair.ml",
            "nums.ml",
            "arith.ml",
            "lists.ml",
        ];

        for lib in libraries {
            let load_cmd = format!("#use \"{}\";;", lib);
            match self.execute_command(&load_cmd).await {
                Ok(_) => debug!("Loaded library: {}", lib),
                Err(e) => warn!("Failed to load library {}: {}", lib, e),
            }
        }

        *loaded = true;
        info!("HOL Light standard library loaded");
        Ok(())
    }

    /// Parse HOL Light ML file
    fn parse_ml_file(&self, content: &str) -> Result<HolLightFile> {
        let mut parser = HolLightParser::new(content);
        parser.parse()
    }

    /// Convert HOL Light term to universal Term
    fn hol_to_term(&self, hol_term: &HolTerm) -> Result<Term> {
        match hol_term {
            HolTerm::Var { name, ty: _ } => Ok(Term::Var(name.clone())),
            HolTerm::Const { name, ty: _ } => Ok(Term::Const(name.clone())),
            HolTerm::Comb { func, arg } => {
                let func_term = self.hol_to_term(func)?;
                let arg_term = self.hol_to_term(arg)?;

                // Check if func is already an App, if so extend args
                match func_term {
                    Term::App {
                        func: inner_func,
                        mut args,
                    } => {
                        args.push(arg_term);
                        Ok(Term::App {
                            func: inner_func,
                            args,
                        })
                    },
                    _ => Ok(Term::App {
                        func: Box::new(func_term),
                        args: vec![arg_term],
                    }),
                }
            },
            HolTerm::Abs {
                var,
                var_type,
                body,
            } => {
                let var_type_term = match var_type {
                    Some(t) => Some(Box::new(self.hol_to_term(t)?)),
                    None => None,
                };
                let body_term = Box::new(self.hol_to_term(body)?);

                Ok(Term::Lambda {
                    param: var.clone(),
                    param_type: var_type_term,
                    body: body_term,
                })
            },
        }
    }

    /// Convert universal Term to HOL Light syntax
    fn term_to_hol(&self, term: &Term) -> String {
        match term {
            Term::Var(name) => format!("`{}`", name),
            Term::Const(name) => name.clone(),
            Term::App { func, args } => {
                let func_str = self.term_to_hol(func);
                let args_str = args
                    .iter()
                    .map(|a| self.term_to_hol(a))
                    .collect::<Vec<_>>()
                    .join(" ");
                format!("({} {})", func_str, args_str)
            },
            Term::Lambda {
                param,
                param_type,
                body,
            } => {
                let type_annotation = param_type
                    .as_ref()
                    .map(|t| format!(":{}", self.term_to_hol(t)))
                    .unwrap_or_default();
                format!(
                    "(\\{}{}. {})",
                    param,
                    type_annotation,
                    self.term_to_hol(body)
                )
            },
            Term::Pi {
                param,
                param_type,
                body,
            } => {
                format!(
                    "(!{} : {}. {})",
                    param,
                    self.term_to_hol(param_type),
                    self.term_to_hol(body)
                )
            },
            Term::Sigma {
                param,
                param_type,
                body,
            } => {
                format!(
                    "(?{} : {}. {})",
                    param,
                    self.term_to_hol(param_type),
                    self.term_to_hol(body)
                )
            },
            Term::Universe(level) | Term::Type(level) => format!("Type{}", level),
            Term::Sort(level) => format!("Sort{}", level),
            Term::Let {
                name, value, body, ..
            } => {
                format!(
                    "(let {} = {} in {})",
                    name,
                    self.term_to_hol(value),
                    self.term_to_hol(body)
                )
            },
            Term::Match { scrutinee, .. } => {
                format!("(match {} with ...)", self.term_to_hol(scrutinee))
            },
            Term::Fix { name, body, .. } => {
                format!("(fix {} = {})", name, self.term_to_hol(body))
            },
            Term::Hole(name) => format!("?{}", name),
            Term::Meta(id) => format!("?{}", id),
            Term::ProverSpecific { data, .. } => data.as_str().unwrap_or("<term>").to_string(),
        }
    }

    /// Map ECHIDNA tactic to HOL Light tactic
    fn tactic_to_hol(&self, tactic: &Tactic) -> Result<String> {
        match tactic {
            Tactic::Apply(theorem_name) => Ok(format!("MATCH_MP_TAC {};;", theorem_name)),
            Tactic::Intro(_name) => Ok("GEN_TAC;;".to_string()),
            Tactic::Cases(term) => {
                let term_str = self.term_to_hol(term);
                Ok(format!("STRUCT_CASES_TAC (SPEC {} cases);;", term_str))
            },
            Tactic::Induction(term) => {
                let _term_str = self.term_to_hol(term);
                Ok("INDUCT_TAC;;".to_string())
            },
            Tactic::Rewrite(theorem_name) => Ok(format!("REWRITE_TAC[{}];;", theorem_name)),
            Tactic::Simplify => Ok("SIMP_TAC[];;".to_string()),
            Tactic::Reflexivity => Ok("REFL_TAC;;".to_string()),
            Tactic::Assumption => Ok("ASM_REWRITE_TAC[];;".to_string()),
            Tactic::Exact(term) => {
                let term_str = self.term_to_hol(term);
                Ok(format!("ACCEPT_TAC {};;", term_str))
            },
            Tactic::Custom {
                prover,
                command,
                args,
            } => {
                if prover != "hol_light" {
                    return Err(anyhow!("Custom tactic not for HOL Light"));
                }

                let args_str = args.join(" ");
                Ok(format!("{} {};;", command, args_str))
            },
        }
    }

    /// Export proof to HOL Light ML format
    fn export_to_hol(&self, state: &ProofState) -> Result<String> {
        let mut output = String::new();

        output.push_str("(* Generated by ECHIDNA *)\n");
        output.push_str("(* HOL Light proof script *)\n\n");

        output.push_str("#use \"hol.ml\";;\n\n");

        // Export definitions
        for def in &state.context.definitions {
            output.push_str(&format!(
                "let {} = new_definition `{} = {}`;;  \n\n",
                def.name,
                self.term_to_hol(&Term::Const(def.name.clone())),
                self.term_to_hol(&def.body)
            ));
        }

        // Export theorems
        for theorem in &state.context.theorems {
            output.push_str(&format!("(* {} *)\n", theorem.name));
            output.push_str(&format!("let {} = prove\n", theorem.name));
            output.push_str(&format!("  ({},\n", self.term_to_hol(&theorem.statement)));

            if let Some(proof) = &theorem.proof {
                for tactic in proof {
                    if let Ok(hol_tactic) = self.tactic_to_hol(tactic) {
                        output.push_str(&format!("   {}\n", hol_tactic));
                    }
                }
            } else {
                output.push_str("   (* Proof to be completed *)\n");
                output.push_str("   ADMIT_TAC);;\n");
            }
            output.push('\n');
        }

        // Export goals
        for (i, goal) in state.goals.iter().enumerate() {
            output.push_str(&format!("(* Goal {} *)\n", i + 1));
            output.push_str(&format!("g `{}`;;\n", self.term_to_hol(&goal.target)));
            output.push_str("(* Apply tactics here *)\n\n");
        }

        Ok(output)
    }

    /// Parse HOL Light theorem from output
    fn parse_theorem_from_output(&self, output: &str) -> Option<(String, Term)> {
        // HOL Light output format: `|- theorem_statement`
        if output.contains("|-") {
            let parts: Vec<&str> = output.splitn(2, "|-").collect();
            if parts.len() == 2 {
                let statement = parts[1].trim();
                // Parse statement as term (simplified - would need full parser)
                return Some((
                    "theorem".to_string(),
                    Term::ProverSpecific {
                        prover: "hol_light".to_string(),
                        data: serde_json::json!(statement),
                    },
                ));
            }
        }
        None
    }
}

/// `script` between a phrase that announces HOL Light is loaded and a phrase
/// that prints the verdict. `#use` stops a file at the first phrase that
/// fails, so the last phrase runs only when all of `script` was accepted. It
/// then prints the verdict only when `script` added no axiom (`new_axiom`,
/// `mk_thm` and `CHEAT_TAC` all add one) and left no goal open. The check is
/// built before `script` runs, so `script` cannot shadow what it uses.
fn checked_script(script: &str, token: &str) -> String {
    format!(
        "let echidna_check_{token} =\n\
         \x20 let count () = List.length (axioms()) and stack = current_goalstack\n\
         \x20 and say s = print_newline (); print_endline (s ^ \"{token}\") in\n\
         \x20 let before = count () in\n\
         \x20 say \"ECHIDNA-LOADED-\";\n\
         \x20 fun () ->\n\
         \x20   let is_open = match !stack with (_,(_::_),_)::_ -> true | _ -> false in\n\
         \x20   if count () = before && not is_open then say \"ECHIDNA-ACCEPTED-\";;\n\
         {script}\n\
         echidna_check_{token} ();;\n"
    )
}

/// Verdict of a [`checked_script`] run: an error when HOL Light never got as
/// far as the script.
fn script_verdict(output: &str, token: &str) -> Result<bool> {
    if !verdict::has_line(output, &format!("ECHIDNA-LOADED-{token}")) {
        let tail: Vec<&str> = output.lines().rev().take(10).collect();
        return Err(anyhow!(
            "HOL Light did not load: {}",
            tail.into_iter().rev().collect::<Vec<_>>().join("\n")
        ));
    }
    Ok(verdict::has_line(
        output,
        &format!("ECHIDNA-ACCEPTED-{token}"),
    ))
}

#[async_trait]
impl ProverBackend for HolLightBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::HOLLight
    }

    async fn version(&self) -> Result<String> {
        // HOL Light doesn't have a --version flag, return session info
        self.get_session().await?;
        Ok("HOL Light (OCaml session)".to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        info!("Parsing HOL Light file: {:?}", path);

        let content = fs::read_to_string(&path)
            .await
            .with_context(|| format!("Failed to read file: {:?}", path))?;

        let mut state = self.parse_string(&content).await?;
        state.metadata.insert(
            "source_path".to_string(),
            serde_json::Value::String(path.to_string_lossy().into_owned()),
        );
        Ok(state)
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        debug!("Parsing HOL Light content ({} bytes)", content.len());

        let file = self.parse_ml_file(content)?;

        let mut goals = Vec::new();
        let mut context = ProofContext::default();

        // Extract theorems
        for theorem in &file.theorems {
            let statement = self.hol_to_term(&theorem.statement)?;

            if theorem.proof.is_none() {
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
                aspects: vec!["hol_light".to_string()],
            });
        }

        // Extract definitions
        for def in &file.definitions {
            let def_term = self.hol_to_term(&def.term)?;

            context.definitions.push(Definition {
                name: def.name.clone(),
                ty: Term::ProverSpecific {
                    prover: "hol_light".to_string(),
                    data: serde_json::json!(def.def_type.clone()),
                },
                body: def_term,
                type_info: None,
            });
        }

        Ok(ProofState {
            goals,
            context,
            proof_script: vec![],
            metadata: {
                let mut meta = HashMap::new();
                meta.insert("prover".to_string(), serde_json::json!("hol_light"));
                meta.insert(
                    "theorems".to_string(),
                    serde_json::json!(file.theorems.len()),
                );
                meta.insert(
                    "definitions".to_string(),
                    serde_json::json!(file.definitions.len()),
                );
                meta.insert(
                    "hol_light_source".to_string(),
                    serde_json::Value::String(content.to_string()),
                );
                meta
            },
        })
    }

    async fn apply_tactic(&self, state: &ProofState, tactic: &Tactic) -> Result<TacticResult> {
        debug!("Applying tactic: {:?}", tactic);

        if state.goals.is_empty() {
            return Ok(TacticResult::Error(
                "No goal to apply a tactic to".to_string(),
            ));
        }

        let hol_tactic = self.tactic_to_hol(tactic)?;
        let goal = &state.goals[0];
        // `top_thm` raises unless the tactic closed the goal, so the script is
        // accepted only when HOL Light proved it.
        let script = format!(
            "g `{}`;;\ne ({});;\nlet echidna_goal = top_thm();;",
            self.term_to_hol(&goal.target),
            hol_tactic.trim_end_matches(";;")
        );
        match self.check_script(&script).await {
            Ok(true) => {
                let mut new_state = state.clone();
                new_state.proof_script.push(tactic.clone());
                new_state.goals.remove(0);
                if new_state.goals.is_empty() {
                    Ok(TacticResult::QED)
                } else {
                    Ok(TacticResult::Success(new_state))
                }
            },
            Ok(false) => Ok(TacticResult::Error(format!(
                "HOL Light: the tactic did not close goal {}",
                goal.id
            ))),
            Err(e) => Ok(TacticResult::Error(format!("Tactic failed: {}", e))),
        }
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        info!("Verifying HOL Light proof");

        // The proofs are in the source, so only a run over the original
        // source can settle it: the exporter writes goals without tactics and
        // proves theorems by `ADMIT_TAC`.
        let source = match state.metadata.get("source_path").and_then(|v| v.as_str()) {
            Some(path) => super::bounded_read_proof_file(path).await?,
            None => verdict::required_source("HOL Light", state, "hol_light_source")?.to_string(),
        };
        self.check_script(&source).await
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        self.export_to_hol(state)
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        debug!("Suggesting HOL Light tactics (limit: {})", limit);

        if state.goals.is_empty() {
            return Ok(vec![]);
        }

        let goal = &state.goals[0];
        let mut suggestions = Vec::new();

        // Analyze goal structure and suggest tactics
        match &goal.target {
            Term::Pi { .. } => {
                suggestions.push(Tactic::Intro(None));
            },
            Term::App { func, .. } => {
                // Check if it's an equality
                if let Term::Const(name) = func.as_ref() {
                    if name == "=" {
                        suggestions.push(Tactic::Reflexivity);
                        suggestions.push(Tactic::Simplify);
                    }
                }

                // Suggest applicable theorems
                for theorem in state
                    .context
                    .theorems
                    .iter()
                    .take(limit - suggestions.len())
                {
                    suggestions.push(Tactic::Apply(theorem.name.clone()));
                }
            },
            _ => {
                suggestions.push(Tactic::Assumption);
                suggestions.push(Tactic::Simplify);
            },
        }

        // Always suggest powerful tactics
        if suggestions.len() < limit {
            suggestions.push(Tactic::Custom {
                prover: "hol_light".to_string(),
                command: "MESON_TAC".to_string(),
                args: vec![],
            });
        }

        if suggestions.len() < limit {
            suggestions.push(Tactic::Custom {
                prover: "hol_light".to_string(),
                command: "ASM_MESON_TAC".to_string(),
                args: vec![],
            });
        }

        Ok(crate::provers::gnn_augment_tactics(
            &self.config,
            state,
            "hol_light",
            suggestions,
            limit,
        )
        .await)
    }

    async fn search_theorems(&self, pattern: &str) -> Result<Vec<String>> {
        debug!("Searching theorems for pattern: {}", pattern);

        // Use HOL Light's search function
        let search_cmd = format!("search `{}`;;", pattern);

        match self.execute_command(&search_cmd).await {
            Ok(output) => {
                let results: Vec<String> = output
                    .lines()
                    .filter(|line| line.contains("|-"))
                    .map(|line| line.trim().to_string())
                    .take(100)
                    .collect();

                info!("Found {} theorems matching '{}'", results.len(), pattern);
                Ok(results)
            },
            Err(e) => {
                warn!("Search failed: {}", e);
                Ok(vec![])
            },
        }
    }

    fn config(&self) -> &ProverConfig {
        &self.config
    }

    fn set_config(&mut self, config: ProverConfig) {
        self.config = config;
    }
}

// ============================================================================
// HOL Light Session Management
// ============================================================================

struct HolLightSession {
    process: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    command_counter: u64,
}

impl HolLightSession {
    async fn send_command(&mut self, command: &str) -> Result<String> {
        trace!("Sending command: {}", command);

        // Write command to stdin
        self.stdin.write_all(command.as_bytes()).await?;
        self.stdin.write_all(b"\n").await?;
        self.stdin.flush().await?;

        // Read response from stdout
        let mut response = String::new();
        let mut buffer = String::new();
        let mut lines_read = 0;
        let max_lines = 1000;

        while lines_read < max_lines {
            buffer.clear();
            let bytes_read = self.stdout.read_line(&mut buffer).await?;

            if bytes_read == 0 {
                break; // EOF
            }

            response.push_str(&buffer);
            lines_read += 1;

            // Check for OCaml prompt (indicates command completed)
            if buffer.trim() == "#" || buffer.contains("# ") {
                break;
            }

            // Check for common completion markers
            if buffer.contains("val ")
                || buffer.contains("Exception")
                || buffer.contains("Theorem")
                || buffer.contains("No subgoals")
            {
                // Read one more line (likely the prompt)
                buffer.clear();
                let _ = self.stdout.read_line(&mut buffer).await;
                response.push_str(&buffer);
                break;
            }
        }

        self.command_counter += 1;
        trace!(
            "Command response ({} lines): {}",
            lines_read,
            response.trim()
        );

        Ok(response)
    }
}

impl Drop for HolLightSession {
    fn drop(&mut self) {
        // Attempt to gracefully terminate the OCaml process
        let _ = self.process.start_kill();
    }
}

// ============================================================================
// HOL Light Parser
// ============================================================================

#[derive(Debug, Clone)]
struct HolLightFile {
    theorems: Vec<HolTheorem>,
    definitions: Vec<HolDefinition>,
    tactics: Vec<HolTactic>,
}

#[derive(Debug, Clone)]
struct HolTheorem {
    name: String,
    statement: HolTerm,
    proof: Option<Vec<HolTactic>>,
}

#[derive(Debug, Clone)]
struct HolDefinition {
    name: String,
    def_type: String,
    term: HolTerm,
}

#[derive(Debug, Clone)]
enum HolTactic {
    RewriteTac(Vec<String>),
    AsmRewriteTac(Vec<String>),
    InductTac,
    StructCasesTac(String),
    MesonTac(Vec<String>),
    SimpTac(Vec<String>),
    GenTac,
    DischTac,
    ConjTac,
    MatchMpTac(String),
    AcceptTac(String),
    Custom(String),
}

#[derive(Debug, Clone, PartialEq)]
enum HolTerm {
    Var {
        name: String,
        ty: Option<Box<HolTerm>>,
    },
    Const {
        name: String,
        ty: Option<Box<HolTerm>>,
    },
    Comb {
        func: Box<HolTerm>,
        arg: Box<HolTerm>,
    },
    Abs {
        var: String,
        var_type: Option<Box<HolTerm>>,
        body: Box<HolTerm>,
    },
}

struct HolLightParser {
    input: String,
    pos: usize,
}

impl HolLightParser {
    fn new(input: &str) -> Self {
        HolLightParser {
            input: input.to_string(),
            pos: 0,
        }
    }

    fn parse(&mut self) -> Result<HolLightFile> {
        let mut theorems = Vec::new();
        let mut definitions = Vec::new();
        let tactics = Vec::new();

        while self.pos < self.input.len() {
            self.skip_whitespace_and_comments();

            if self.pos >= self.input.len() {
                break;
            }

            // Try to parse different constructs
            if self.check_keyword("let") {
                if let Ok(def_or_thm) = self.parse_let_binding() {
                    match def_or_thm {
                        LetBinding::Definition(def) => definitions.push(def),
                        LetBinding::Theorem(thm) => theorems.push(thm),
                    }
                }
            } else if self.check_keyword("prove") {
                if let Ok(thm) = self.parse_prove() {
                    theorems.push(thm);
                }
            } else if self.check_keyword("g") {
                if let Ok(goal) = self.parse_goal() {
                    theorems.push(goal);
                }
            } else {
                // Skip unrecognized content
                self.pos += 1;
            }
        }

        Ok(HolLightFile {
            theorems,
            definitions,
            tactics,
        })
    }

    fn parse_let_binding(&mut self) -> Result<LetBinding> {
        self.expect_keyword("let")?;

        let name = self
            .parse_identifier()
            .ok_or_else(|| anyhow!("Expected identifier after 'let'"))?;

        self.skip_whitespace_and_comments();
        self.expect_char('=')?;
        self.skip_whitespace_and_comments();

        // Check if it's a theorem (prove) or definition
        if self.check_keyword("prove") {
            self.consume_keyword("prove");
            let theorem = self.parse_prove_body(&name)?;
            Ok(LetBinding::Theorem(theorem))
        } else if self.check_keyword("new_definition") {
            let definition = self.parse_new_definition(&name)?;
            Ok(LetBinding::Definition(definition))
        } else {
            // Generic definition
            let term = self.parse_simple_term()?;
            Ok(LetBinding::Definition(HolDefinition {
                name,
                def_type: "definition".to_string(),
                term,
            }))
        }
    }

    fn parse_prove(&mut self) -> Result<HolTheorem> {
        self.expect_keyword("prove")?;
        self.parse_prove_body("anonymous")
    }

    fn parse_prove_body(&mut self, name: &str) -> Result<HolTheorem> {
        self.skip_whitespace_and_comments();
        self.expect_char('(')?;

        // Parse statement (backtick-quoted term)
        let statement = self.parse_term()?;

        self.skip_whitespace_and_comments();
        self.expect_char(',')?;

        // Parse tactics (simplified - would need full tactic parser)
        let proof = Vec::new();

        // Skip to closing paren
        let mut depth = 1;
        while depth > 0 && self.pos < self.input.len() {
            if self.peek() == Some('(') {
                depth += 1;
            } else if self.peek() == Some(')') {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
            self.pos += 1;
        }

        if self.peek() == Some(')') {
            self.pos += 1;
        }

        Ok(HolTheorem {
            name: name.to_string(),
            statement,
            proof: Some(proof),
        })
    }

    fn parse_new_definition(&mut self, name: &str) -> Result<HolDefinition> {
        self.expect_keyword("new_definition")?;
        self.skip_whitespace_and_comments();

        // Parse backtick-quoted term
        let term = self.parse_term()?;

        Ok(HolDefinition {
            name: name.to_string(),
            def_type: "new_definition".to_string(),
            term,
        })
    }

    fn parse_goal(&mut self) -> Result<HolTheorem> {
        self.expect_keyword("g")?;
        self.skip_whitespace_and_comments();

        let statement = self.parse_term()?;

        Ok(HolTheorem {
            name: format!("goal_{}", self.pos),
            statement,
            proof: None,
        })
    }

    fn parse_term(&mut self) -> Result<HolTerm> {
        self.skip_whitespace_and_comments();

        // Backtick-quoted term
        if self.peek() == Some('`') {
            self.pos += 1; // consume `
            let start = self.pos;

            while self.pos < self.input.len() && self.peek() != Some('`') {
                self.pos += 1;
            }

            let content = self.input[start..self.pos].to_string();

            if self.peek() == Some('`') {
                self.pos += 1; // consume closing `
            }

            // Parse the content as a term
            return self.parse_term_content(&content);
        }

        self.parse_simple_term()
    }

    fn parse_term_content(&self, content: &str) -> Result<HolTerm> {
        // Simplified term parser - handles basic cases
        let trimmed = content.trim();

        if trimmed.is_empty() {
            return Ok(HolTerm::Const {
                name: "T".to_string(),
                ty: None,
            });
        }

        // Check for lambda abstraction
        if trimmed.starts_with('\\') || trimmed.starts_with("fun ") {
            // Lambda: \x. body
            return Ok(HolTerm::Abs {
                var: "x".to_string(),
                var_type: None,
                body: Box::new(HolTerm::Const {
                    name: "body".to_string(),
                    ty: None,
                }),
            });
        }

        // Check for forall: !x. body
        if trimmed.starts_with('!') {
            return Ok(HolTerm::Abs {
                var: "x".to_string(),
                var_type: None,
                body: Box::new(HolTerm::Const {
                    name: "body".to_string(),
                    ty: None,
                }),
            });
        }

        // Default: treat as constant or variable
        if trimmed.chars().next().unwrap_or('a').is_uppercase() {
            Ok(HolTerm::Const {
                name: trimmed.to_string(),
                ty: None,
            })
        } else {
            Ok(HolTerm::Var {
                name: trimmed.to_string(),
                ty: None,
            })
        }
    }

    fn parse_simple_term(&mut self) -> Result<HolTerm> {
        self.skip_whitespace_and_comments();

        if let Some(id) = self.parse_identifier() {
            if id.chars().next().is_some_and(|c| c.is_uppercase()) {
                Ok(HolTerm::Const { name: id, ty: None })
            } else {
                Ok(HolTerm::Var { name: id, ty: None })
            }
        } else {
            Err(anyhow!("Expected term"))
        }
    }

    fn parse_identifier(&mut self) -> Option<String> {
        self.skip_whitespace_and_comments();

        let start = self.pos;
        while self.pos < self.input.len() {
            let ch = self.input.as_bytes()[self.pos] as char;
            if ch.is_alphanumeric() || ch == '_' || ch == '\'' {
                self.pos += 1;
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

    fn peek(&self) -> Option<char> {
        if self.pos < self.input.len() {
            Some(self.input.as_bytes()[self.pos] as char)
        } else {
            None
        }
    }

    fn check_keyword(&self, keyword: &str) -> bool {
        self.input[self.pos..].starts_with(keyword)
    }

    fn consume_keyword(&mut self, keyword: &str) {
        self.skip_whitespace_and_comments();
        if self.input[self.pos..].starts_with(keyword) {
            self.pos += keyword.len();
        }
    }

    fn expect_keyword(&mut self, keyword: &str) -> Result<()> {
        self.skip_whitespace_and_comments();

        if !self.input[self.pos..].starts_with(keyword) {
            return Err(anyhow!(
                "Expected keyword '{}' at position {}",
                keyword,
                self.pos
            ));
        }

        self.pos += keyword.len();
        Ok(())
    }

    fn expect_char(&mut self, ch: char) -> Result<()> {
        self.skip_whitespace_and_comments();

        if self.peek() != Some(ch) {
            return Err(anyhow!("Expected '{}' at position {}", ch, self.pos));
        }

        self.pos += 1;
        Ok(())
    }

    fn skip_whitespace_and_comments(&mut self) {
        while self.pos < self.input.len() {
            let ch = self.input.as_bytes()[self.pos] as char;

            if ch.is_whitespace() {
                self.pos += 1;
            } else if self.input[self.pos..].starts_with("(*") {
                // ML comment: (* ... *)
                self.pos += 2;
                let mut depth = 1;

                while depth > 0 && self.pos + 1 < self.input.len() {
                    if self.input[self.pos..].starts_with("(*") {
                        depth += 1;
                        self.pos += 2;
                    } else if self.input[self.pos..].starts_with("*)") {
                        depth -= 1;
                        self.pos += 2;
                    } else {
                        self.pos += 1;
                    }
                }
            } else {
                break;
            }
        }
    }
}

enum LetBinding {
    Definition(HolDefinition),
    Theorem(HolTheorem),
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Output of a real HOL Light (Debian 20231021) under OCaml 4.14.
    #[test]
    fn verdict_needs_the_line_after_the_script() {
        let loaded = "# \nECHIDNA-LOADED-t0\nval echidna_check_t0 : unit -> unit = <fun>\n";
        let run = |rest: &str| script_verdict(&format!("{loaded}{rest}"), "t0");
        let theorem = "val ( T1 ) : thm = |- !x. x + 0 = x\n";
        assert!(run(&format!("{theorem}\nECHIDNA-ACCEPTED-t0\n- : unit = ()\n")).unwrap());
        for (what, rest) in [
            ("no verdict line", theorem),
            (
                "failed proof",
                "Exception: Failure \"TAC_PROOF: Unsolved goals\".\n",
            ),
            (
                "failure with none of the words the old check looked for",
                "Parse error: [use_file] expected (in [use_file])\n",
            ),
            ("another run's verdict", "ECHIDNA-ACCEPTED-t1\n"),
            (
                "a goal left open",
                "- : goalstack = 1 subgoal (1 total)\n\n`!x. x + 0 = 1`\n",
            ),
        ] {
            assert!(!run(rest).unwrap(), "{what}");
        }
        assert!(script_verdict("Cannot find file hol.ml.\n", "t0").is_err());
    }

    #[tokio::test]
    async fn verdict_refuses_scripts_that_prove_nothing() {
        let backend = HolLightBackend::new(ProverConfig::default());
        assert!(backend.verify_proof(&ProofState::default()).await.is_err());
        assert!(backend.check_script("let x = 1;;").await.is_err());
        assert!(backend
            .check_script("use_file_raise_failure := false;; let T = ASSUME `p:bool`;;")
            .await
            .is_err());
    }

    /// Needs HOL Light: `HOL_LIGHT_DIR` names the directory of `hol.ml`.
    /// Loading HOL Light takes minutes per script.
    #[tokio::test]
    #[ignore = "requires HOL Light"]
    async fn verdict_live_hol_light() {
        let backend = HolLightBackend::new(ProverConfig {
            executable: PathBuf::from("ocaml"),
            library_paths: vec![std::env::var("HOL_LIGHT_DIR").unwrap().into()],
            ..Default::default()
        });
        let prove =
            |claim: &str, tactic: &str| format!("let T1 = prove(`!x:num. {claim}`, {tactic});;");
        let good = prove("x + 0 = x", "REWRITE_TAC[ADD_0]");
        let bad = prove("x + 0 = 1", "REWRITE_TAC[ADD_0]");
        let cheat = prove("x + 0 = 1", "CHEAT_TAC");
        let (good, bad, cheat) = tokio::join!(
            backend.check_script(&good),
            backend.check_script(&bad),
            backend.check_script(&cheat)
        );
        assert!(good.unwrap());
        assert!(!bad.unwrap());
        assert!(!cheat.unwrap());
    }

    #[tokio::test]
    async fn test_hol_light_backend_creation() {
        let config = ProverConfig::default();
        let backend = HolLightBackend::new(config);
        assert_eq!(backend.kind(), ProverKind::HOLLight);
        assert_eq!(backend.kind().complexity(), 3);
        assert_eq!(backend.kind().tier(), 2);
    }

    #[test]
    fn test_hol_light_parser_basic() -> Result<()> {
        let content = r#"
            let ADD_SYM = prove
              (`!m n. m + n = n + m`,
               REWRITE_TAC[ADD_AC]);;
        "#;

        let mut parser = HolLightParser::new(content);
        let file = parser.parse()?;

        assert_eq!(file.theorems.len(), 1);
        assert_eq!(file.theorems[0].name, "ADD_SYM");
        Ok(())
    }

    #[test]
    fn test_term_conversion() -> Result<()> {
        let config = ProverConfig::default();
        let backend = HolLightBackend::new(config);

        let hol_term = HolTerm::Var {
            name: "x".to_string(),
            ty: None,
        };

        let term = backend.hol_to_term(&hol_term)?;
        assert!(matches!(term, Term::Var(_)));
        Ok(())
    }

    #[test]
    fn test_tactic_to_hol() -> Result<()> {
        let config = ProverConfig::default();
        let backend = HolLightBackend::new(config);

        let tactic = Tactic::Reflexivity;
        let hol_tactic = backend.tactic_to_hol(&tactic)?;
        assert!(hol_tactic.contains("REFL_TAC"));
        Ok(())
    }

    #[test]
    fn test_export_format() -> Result<()> {
        let config = ProverConfig::default();
        let backend = HolLightBackend::new(config);

        let state = ProofState::new(Term::Const("goal".to_string()));
        let exported = backend.export_to_hol(&state)?;

        assert!(exported.contains("Generated by ECHIDNA"));
        assert!(exported.contains("#use \"hol.ml\""));
        Ok(())
    }

    #[tokio::test]
    async fn test_tactic_suggestions() -> Result<()> {
        let config = ProverConfig::default();
        let backend = HolLightBackend::new(config);

        let state = ProofState::new(Term::App {
            func: Box::new(Term::Const("=".to_string())),
            args: vec![Term::Var("x".to_string()), Term::Var("x".to_string())],
        });

        let tactics = backend.suggest_tactics(&state, 5).await?;
        assert!(!tactics.is_empty());
        assert!(tactics.iter().any(|t| matches!(t, Tactic::Reflexivity)));
        Ok(())
    }

    #[test]
    fn test_parse_goal() -> Result<()> {
        let content = r#"
            g `!x. x = x`;;
        "#;

        let mut parser = HolLightParser::new(content);
        let file = parser.parse()?;

        assert_eq!(file.theorems.len(), 1);
        assert!(file.theorems[0].proof.is_none());
        Ok(())
    }

    #[test]
    fn test_parse_definition() -> Result<()> {
        let content = r#"
            let ONE = new_definition `ONE = SUC 0`;;
        "#;

        let mut parser = HolLightParser::new(content);
        let file = parser.parse()?;

        assert_eq!(file.definitions.len(), 1);
        assert_eq!(file.definitions[0].name, "ONE");
        Ok(())
    }
}
