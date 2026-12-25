// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath)

//! TLC Model Checker Backend
//!
//! TLC is the explicit-state model checker for TLA+ specifications.
//! It exhaustively checks finite models of TLA+ specifications against
//! temporal logic properties (invariants, liveness, fairness).
//!
//! Input format: TLA+ specifications (.tla files) with a configuration (.cfg).
//! Executable: `tlc2` (Java-based, typically invoked via `java -jar tla2tools.jar`).
//!
//! Features:
//! - Exhaustive state exploration for finite models
//! - Invariant checking (state predicates that must always hold)
//! - Temporal property checking (liveness, fairness)
//! - Symmetry reduction and state constraints
//! - Distributed model checking mode

#![allow(dead_code)]

use anyhow::{anyhow, Context, Result};
use async_trait::async_trait;
use std::path::{Path, PathBuf};
use tokio::process::Command;

use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Definition, Goal, ProofState, Tactic, TacticResult, Term};

/// TLC TLA+ model checker backend
///
/// Integrates the TLC model checker for verifying TLA+ specifications.
/// TLC performs exhaustive state-space exploration of finite instances
/// and checks invariants, temporal properties, and deadlock freedom.
pub struct TLCBackend {
    /// Backend configuration (executable path, timeout, etc.)
    config: ProverConfig,
}

impl TLCBackend {
    /// Create a new TLC backend with the given configuration
    pub fn new(config: ProverConfig) -> Self {
        TLCBackend { config }
    }

    /// Convert proof state to TLA+ specification format
    ///
    /// Generates a valid TLA+ module from the ECHIDNA proof state.
    /// Axioms become operator definitions, goals become invariant
    /// or temporal property assertions.
    fn to_tla(&self, state: &ProofState) -> Result<String> {
        let mut tla = String::new();

        // Header
        tla.push_str("\\* ECHIDNA TLC Export\n");
        tla.push_str("---- MODULE EchidnaModel ----\n");
        tla.push_str("EXTENDS Naturals, Sequences, TLC\n\n");

        // Add definitions as TLA+ operators
        for def in &state.context.definitions {
            tla.push_str(&format!("{}\n", def.name));
        }

        // Add axioms as TLA+ definitions or ASSUME statements
        for axiom in &state.context.axioms {
            if axiom.contains("==") || axiom.contains("VARIABLE") || axiom.contains("Init") {
                tla.push_str(axiom);
                tla.push('\n');
            } else {
                tla.push_str(&format!("ASSUME {}\n", axiom));
            }
        }

        // Add goals as property definitions
        for goal in &state.goals {
            let target_str = format!("{}", goal.target);
            tla.push_str(&format!("\\* Property: {}\n", goal.id));
            tla.push_str(&format!("{} == {}\n", goal.id, target_str));
        }

        tla.push_str("\n====\n");

        Ok(tla)
    }

    /// Generate a TLC configuration (.cfg) file for the specification
    ///
    /// Lists invariants and temporal properties for TLC to check.
    fn to_cfg(&self, state: &ProofState) -> String {
        let mut cfg = String::new();
        cfg.push_str("\\* ECHIDNA TLC Configuration\n");

        // Add invariants and properties
        for goal in &state.goals {
            let target_str = format!("{}", goal.target);
            if target_str.contains("[]") || target_str.contains("<>") || target_str.contains("~>") {
                cfg.push_str(&format!("PROPERTY {}\n", goal.id));
            } else {
                cfg.push_str(&format!("INVARIANT {}\n", goal.id));
            }
        }

        cfg
    }

    /// Verdict of a TLC run.
    ///
    /// `PrintT("...")` shows its string in quotes, so a whole-line match is
    /// enough to keep a specification from printing the success line.
    fn parse_result(&self, output: &str) -> Result<bool> {
        for line in output.lines().map(str::trim) {
            let line = line.strip_prefix("Error: ").unwrap_or(line);
            if ((line.starts_with("Invariant ") || line.starts_with("Action property "))
                && line.contains(" is violated"))
                || line.starts_with("Temporal properties were violated")
                || line.starts_with("Deadlock reached")
                || (line.starts_with("The invariant of ") && line.ends_with("is equal to FALSE"))
            {
                return Ok(false);
            }
        }
        if output
            .lines()
            .any(|l| l.trim().starts_with("Error:") || l.contains("TLC threw"))
        {
            return Err(anyhow!("TLC error: {}", verdict::excerpt(output)));
        }
        if verdict::has_line(output, "Model checking completed. No error has been found.") {
            return Ok(true);
        }
        Err(anyhow!("TLC inconclusive: {}", verdict::excerpt(output)))
    }

    /// Run TLC and read the verdict. Without `cfg` TLC reads the
    /// configuration next to the module.
    async fn run_tlc(&self, module: &Path, cfg: Option<&Path>) -> Result<bool> {
        let mut cmd = Command::new(&self.config.executable);
        cmd.arg(module);
        if let Some(cfg) = cfg {
            cmd.arg("-config").arg(cfg);
        }
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout),
            cmd.kill_on_drop(true).output(),
        )
        .await
        .map_err(|_| anyhow!("TLC timed out after {} seconds", self.config.timeout))?
        .context("Failed to execute TLC")?;
        let proved = self.parse_result(&verdict::combined(&output))?;
        if proved {
            verdict::require_success("TLC", &output)?;
        }
        Ok(proved)
    }

    /// The invariants and properties a TLC configuration names.
    fn checked_names(cfg: &str) -> Vec<String> {
        let mut names = Vec::new();
        let mut checking = false;
        for word in cfg
            .lines()
            .flat_map(|l| l.split("\\*").next().unwrap_or("").split_whitespace())
        {
            match word {
                "INVARIANT" | "INVARIANTS" | "PROPERTY" | "PROPERTIES" => checking = true,
                "SPECIFICATION" | "INIT" | "NEXT" | "CONSTANT" | "CONSTANTS" | "CONSTRAINT"
                | "CONSTRAINTS" | "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" | "SYMMETRY"
                | "VIEW" | "CHECK_DEADLOCK" | "POSTCONDITION" | "ALIAS" => checking = false,
                name if checking => names.push(name.to_string()),
                _ => {},
            }
        }
        names
    }

    /// Refuse a run whose verdict would not be about the module's theorems.
    /// TLC never checks a `THEOREM`; it checks what the configuration names.
    fn require_checked_theorems(state: &ProofState, cfg: &str) -> Result<()> {
        let checked = Self::checked_names(cfg);
        if checked.is_empty() {
            return Err(anyhow!(
                "TLC: the configuration names no INVARIANT or PROPERTY, so nothing is checked"
            ));
        }
        for goal in &state.goals {
            let text = goal.target.to_string();
            let mut words = text.split(|c: char| !c.is_alphanumeric() && c != '_');
            if !words.any(|w| checked.iter().any(|n| n == w)) {
                return Err(anyhow!(
                    "TLC: the configuration checks nothing that THEOREM {} mentions",
                    text
                ));
            }
        }
        Ok(())
    }

    /// Parse TLA+ source to extract operator definitions, variables,
    /// and property specifications into the proof state
    fn parse_tla(&self, content: &str) -> Result<ProofState> {
        let mut state = ProofState::default();

        for line in content.lines() {
            let trimmed = line.trim();

            // Skip empty lines and comments
            if trimmed.is_empty()
                || trimmed.starts_with("\\*")
                || trimmed.starts_with("----")
                || trimmed.starts_with("====")
            {
                continue;
            }

            // Detect VARIABLE declarations
            if trimmed.starts_with("VARIABLE") || trimmed.starts_with("VARIABLES") {
                state.context.axioms.push(trimmed.to_string());
            }

            // Detect operator definitions (Init, Next, etc.)
            if trimmed.contains("==") {
                state.context.definitions.push(Definition {
                    name: trimmed.to_string(),
                    ty: Term::Const("TLA_OP".to_string()),
                    body: Term::Const(trimmed.to_string()),
                    type_info: None,
                });
            }

            // Detect ASSUME statements
            if trimmed.starts_with("ASSUME") {
                let assume_body = trimmed.trim_start_matches("ASSUME").trim();
                state.context.axioms.push(assume_body.to_string());
            }

            // Detect THEOREM or property assertions
            if trimmed.starts_with("THEOREM") {
                let theorem = trimmed.trim_start_matches("THEOREM").trim();
                state.goals.push(Goal {
                    id: format!("theorem_{}", state.goals.len()),
                    target: Term::Const(theorem.to_string()),
                    hypotheses: vec![],
                });
            }
        }

        Ok(state)
    }
}

#[async_trait]
impl ProverBackend for TLCBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::TLC
    }

    async fn version(&self) -> Result<String> {
        // TLC is Java-based; running with -h or no args typically outputs version
        let output = Command::new(&self.config.executable)
            .arg("-h")
            .output()
            .await
            .context("Failed to run tlc2 -h")?;

        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);

        let combined = format!("{}\n{}", stdout, stderr);
        let version = combined
            .lines()
            .find(|l| l.contains("TLC") || l.contains("Version") || l.contains("version"))
            .unwrap_or("unknown")
            .to_string();

        Ok(version.trim().to_string())
    }

    async fn parse_file(&self, path: PathBuf) -> Result<ProofState> {
        let content = super::bounded_read_proof_file(&path)
            .await
            .context("Failed to read TLA+ file")?;
        let mut state = self.parse_string(&content).await?;
        state.metadata.insert(
            "source_path".to_string(),
            serde_json::Value::String(path.to_string_lossy().into_owned()),
        );
        Ok(state)
    }

    async fn parse_string(&self, content: &str) -> Result<ProofState> {
        let mut state = self.parse_tla(content)?;
        state.metadata.insert(
            "tlc_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        Ok(state)
    }

    async fn apply_tactic(&self, state: &ProofState, tactic: &Tactic) -> Result<TacticResult> {
        match tactic {
            // AddInvariant: add an invariant to check
            Tactic::Custom {
                prover,
                command,
                args,
            } if prover == "tlc" && command == "add_invariant" => {
                let inv_text = args.join(" ");
                let mut new_state = state.clone();
                new_state.goals.push(Goal {
                    id: format!("inv_{}", new_state.goals.len()),
                    target: Term::Const(inv_text),
                    hypotheses: vec![],
                });
                new_state.proof_script.push(tactic.clone());
                Ok(TacticResult::Success(new_state))
            },

            // AddProperty: add a temporal property to check
            Tactic::Custom {
                prover,
                command,
                args,
            } if prover == "tlc" && command == "add_property" => {
                let prop_text = args.join(" ");
                let mut new_state = state.clone();
                new_state.goals.push(Goal {
                    id: format!("prop_{}", new_state.goals.len()),
                    target: Term::Const(prop_text),
                    hypotheses: vec![],
                });
                new_state.proof_script.push(tactic.clone());
                Ok(TacticResult::Success(new_state))
            },

            // SetConstraint: add a state constraint to reduce the state space
            Tactic::Custom {
                prover,
                command,
                args,
            } if prover == "tlc" && command == "set_constraint" => {
                let constraint = args.join(" ");
                let mut new_state = state.clone();
                new_state.metadata.insert(
                    "constraint".to_string(),
                    serde_json::Value::String(constraint),
                );
                new_state.proof_script.push(tactic.clone());
                Ok(TacticResult::Success(new_state))
            },

            _ => Ok(TacticResult::Error(format!(
                "Tactic {:?} not supported for TLC model checker",
                tactic
            ))),
        }
    }

    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        // Prefer the original .tla file — `to_tla(state)` is lossy.
        if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
            let cfg = super::bounded_read_proof_file(Path::new(path).with_extension("cfg"))
                .await
                .context("TLC: the module needs a configuration (.cfg) next to it")?;
            Self::require_checked_theorems(state, &cfg)?;
            return self.run_tlc(Path::new(path), None).await;
        }
        if state.goals.is_empty() {
            return Err(anyhow!("TLC: there is no property to check"));
        }
        let tla_code = if state.metadata.contains_key("tlc_source") {
            verdict::required_source("TLC", state, "tlc_source")?.to_string()
        } else {
            self.to_tla(state)?
        };
        let cfg_code = self.to_cfg(state);

        // Write TLA+ and CFG to temporary files
        let tmp_dir =
            tempfile::tempdir().context("Failed to create temporary directory for TLC")?;
        let tla_file = tmp_dir.path().join("EchidnaModel.tla");
        let cfg_file = tmp_dir.path().join("EchidnaModel.cfg");
        tokio::fs::write(&tla_file, &tla_code)
            .await
            .context("Failed to write temporary TLA+ file")?;
        tokio::fs::write(&cfg_file, &cfg_code)
            .await
            .context("Failed to write temporary TLC config file")?;
        self.run_tlc(&tla_file, Some(&cfg_file)).await
    }

    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_tla(state)
    }

    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        let tactics = vec![
            Tactic::Custom {
                prover: "tlc".to_string(),
                command: "add_invariant".to_string(),
                args: vec!["TypeOK".to_string()],
            },
            Tactic::Custom {
                prover: "tlc".to_string(),
                command: "add_property".to_string(),
                args: vec!["[]<>(done)".to_string()],
            },
            Tactic::Custom {
                prover: "tlc".to_string(),
                command: "set_constraint".to_string(),
                args: vec!["counter < 10".to_string()],
            },
        ];

        Ok(crate::provers::gnn_augment_tactics(&self.config, state, "tlc", tactics, limit).await)
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        Ok(vec![])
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
    async fn test_tlc_tla_export() {
        let config = ProverConfig {
            executable: PathBuf::from("tlc2"),
            timeout: 30,
            ..Default::default()
        };

        let backend = TLCBackend::new(config);

        let mut state = ProofState::default();
        state.goals.push(Goal {
            id: "inv_0".to_string(),
            target: Term::Const("x > 0".to_string()),
            hypotheses: vec![],
        });

        let tla = backend.to_tla(&state).unwrap();

        assert!(tla.contains("ECHIDNA TLC Export"));
        assert!(tla.contains("MODULE EchidnaModel"));
        assert!(tla.contains("inv_0 == x > 0"));
    }

    #[tokio::test]
    async fn test_tlc_parse_tla() {
        let config = ProverConfig {
            executable: PathBuf::from("tlc2"),
            timeout: 30,
            ..Default::default()
        };

        let backend = TLCBackend::new(config);

        let tla = r#"
---- MODULE Counter ----
EXTENDS Naturals
VARIABLE counter
Init == counter = 0
Next == counter' = counter + 1
THEOREM Spec => []<>(counter > 10)
====
"#;

        let state = backend.parse_string(tla).await.unwrap();

        assert!(
            !state.context.definitions.is_empty(),
            "Should have parsed definitions"
        );
        assert!(!state.goals.is_empty(), "Should have parsed theorem");
    }

    #[test]
    fn test_tlc_parse_result_success() {
        let config = ProverConfig {
            executable: PathBuf::from("tlc2"),
            timeout: 30,
            ..Default::default()
        };

        let backend = TLCBackend::new(config);

        let success = "Model checking completed. No error has been found.\nFinished in 00:01:23\n";
        assert!(backend.parse_result(success).unwrap());
    }

    #[test]
    fn test_tlc_parse_result_failure() {
        let config = ProverConfig {
            executable: PathBuf::from("tlc2"),
            timeout: 30,
            ..Default::default()
        };

        let backend = TLCBackend::new(config);

        let inv_fail = "Invariant TypeOK is violated.\n";
        assert!(!backend.parse_result(inv_fail).unwrap());

        let deadlock = "Deadlock reached.\n";
        assert!(!backend.parse_result(deadlock).unwrap());
    }

    #[test]
    fn test_tlc_cfg_generation() {
        let config = ProverConfig {
            executable: PathBuf::from("tlc2"),
            timeout: 30,
            ..Default::default()
        };

        let backend = TLCBackend::new(config);

        let mut state = ProofState::default();
        state.goals.push(Goal {
            id: "inv_0".to_string(),
            target: Term::Const("TypeOK".to_string()),
            hypotheses: vec![],
        });
        state.goals.push(Goal {
            id: "prop_0".to_string(),
            target: Term::Const("[]<>(done)".to_string()),
            hypotheses: vec![],
        });

        let cfg = backend.to_cfg(&state);
        assert!(cfg.contains("INVARIANT inv_0"));
        assert!(cfg.contains("PROPERTY prop_0"));
    }

    /// Output copied from real runs of TLC (tla2tools 1.8.0).
    #[test]
    fn verdict_a_printed_string_is_not_a_verdict() {
        let backend = TLCBackend::new(ProverConfig::default());
        let proved = |out: &str| backend.parse_result(out).unwrap_or(false);
        const OK: &str = "Model checking completed. No error has been found.";
        assert!(proved(&format!("{OK}\n  Estimates of the probability\n")));
        for refuted in [
            // ASSUME PrintT("Model checking completed. ...")
            format!("\"{OK}\"\nError: Invariant Bad is violated.\nError: The behavior up to this point is:\n"),
            format!("\"{OK}\"\nFinished in 00s\n"),
            "Error: The invariant of g is equal to FALSE\n".to_string(),
        ] {
            assert!(!proved(&refuted), "{refuted}");
        }
    }

    #[tokio::test]
    async fn verdict_a_theorem_tlc_does_not_check_is_refused() {
        // Real TLC prints "No error has been found" and exits 0 for this
        // module with an empty configuration.
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("A.tla");
        std::fs::write(&path, "---- MODULE A ----\nTHEOREM 1 = 2\n====\n").unwrap();
        std::fs::write(dir.path().join("A.cfg"), "").unwrap();
        let backend = TLCBackend::new(ProverConfig::default());
        let state = backend.parse_file(path).await.unwrap();
        let error = backend.verify_proof(&state).await.unwrap_err().to_string();
        assert!(error.contains("nothing is checked"), "{error}");

        let mut state = ProofState::default();
        state.goals.push(Goal {
            id: "t".to_string(),
            target: Term::Const("Spec => []TypeOK".to_string()),
            hypotheses: vec![],
        });
        assert!(TLCBackend::require_checked_theorems(&state, "INVARIANT TypeOK\n").is_ok());
        assert!(TLCBackend::require_checked_theorems(&state, "INVARIANT Other\n").is_err());
        assert!(TLCBackend::require_checked_theorems(&state, "INIT TypeOK\n").is_err());
    }

    /// Against the real TLC; skipped where it is not installed.
    #[tokio::test]
    async fn verdict_real_tlc() {
        let backend = TLCBackend::new(ProverConfig {
            executable: PathBuf::from("tlc2"),
            timeout: 60,
            ..Default::default()
        });
        for (cfg, want) in [
            ("INIT Init\nNEXT Next\nINVARIANT Inv\n", true),
            ("INIT Init\nNEXT Next\nINVARIANT Bad\n", false),
            ("INIT Init\nNEXT Next\nINVARIANTS Inv Bad\n", false),
            ("INIT Init\nNEXT Next\n", false),
        ] {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("M.tla");
            std::fs::write(
                &path,
                "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nInv == x < 3\nBad == x < 2\nASSUME PrintT(\"Model checking completed. No error has been found.\")\n====\n",
            )
            .unwrap();
            std::fs::write(dir.path().join("M.cfg"), cfg).unwrap();
            let state = backend.parse_file(path).await.unwrap();
            match backend.verify_proof(&state).await {
                Err(e) if format!("{e:#}").contains("No such file") => {
                    eprintln!("tlc2 not installed, skipping");
                    return;
                },
                answer => assert_eq!(answer.unwrap_or(false), want, "{cfg}"),
            }
        }
    }
}
