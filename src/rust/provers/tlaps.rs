// SPDX-License-Identifier: MPL-2.0
//! TLAPS (TLA+ Proof System) backend for distributed system verification
#![allow(dead_code)]
use super::{verdict, ProverBackend, ProverConfig, ProverKind};
use crate::core::{Goal, ProofState, Tactic, TacticResult, Term};
use anyhow::{Context, Result};
use async_trait::async_trait;
use std::path::PathBuf;
use std::process::Stdio;
use tokio::process::Command;

pub struct TLAPSBackend {
    config: ProverConfig,
}
impl TLAPSBackend {
    pub fn new(config: ProverConfig) -> Self {
        TLAPSBackend { config }
    }
    fn to_input_format(&self, state: &ProofState) -> Result<String> {
        let mut s = String::from("---- MODULE Export ----\n");
        for g in &state.goals {
            s.push_str(&format!("THEOREM {}\nPROOF OBVIOUS\n", g.target));
        }
        s.push_str("====\n");
        Ok(s)
    }
    /// The proof manager ends each module with `[INFO]: All 3 obligations
    /// proved.` or `[ERROR]: 1/3 obligations failed.`
    fn parse_result(&self, output: &str) -> Result<bool> {
        let mut proved = false;
        for line in output.lines().map(str::trim) {
            if line.starts_with("[ERROR]") {
                return Ok(false);
            }
            let count = line
                .strip_prefix("[INFO]: All ")
                .and_then(|l| {
                    l.strip_suffix(" obligation proved.")
                        .or_else(|| l.strip_suffix(" obligations proved."))
                })
                .and_then(|n| n.parse::<u64>().ok());
            proved |= count.is_some_and(|n| n > 0);
        }
        if !proved {
            anyhow::bail!("TLAPS inconclusive: {}", verdict::excerpt(output));
        }
        Ok(true)
    }

    /// Run the proof manager on one module file and read its verdict.
    /// `source` is the file's text: a theorem without a proof, or with
    /// `OMITTED`, makes no obligation, so the summary says nothing about it.
    async fn run_file(&self, path: &std::path::Path, source: &str) -> Result<bool> {
        if let Some(statement) = statement_without_proof(source) {
            anyhow::bail!("TLAPS: no proof is given for `{statement}`");
        }
        let output = tokio::time::timeout(
            tokio::time::Duration::from_secs(self.config.timeout + 5),
            Command::new(&self.config.executable)
                .arg(path)
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .output(),
        )
        .await
        .context("TLAPS timed out")??;
        let proved = self.parse_result(&verdict::combined(&output))?;
        if proved {
            verdict::require_success("TLAPS", &output)?;
        }
        Ok(proved)
    }
}
/// The first theorem of a TLA+ module that has no proof, or one that omits a
/// step, if there is any.
fn statement_without_proof(source: &str) -> Option<String> {
    // Drop `(* ... *)` and `\\* ...` comments.
    let mut code = String::new();
    let mut depth = 0usize;
    for line in source.lines() {
        let mut rest = line;
        while let Some(c) = rest.chars().next() {
            if rest.starts_with("(*") {
                depth += 1;
                rest = &rest[2..];
            } else if depth > 0 && rest.starts_with("*)") {
                depth -= 1;
                rest = &rest[2..];
            } else if depth == 0 && rest.starts_with("\\*") {
                break;
            } else {
                if depth == 0 {
                    code.push(c);
                }
                rest = &rest[c.len_utf8()..];
            }
        }
        code.push(' ');
    }
    // The statement or step still waiting for its proof, with its level (0 for
    // a theorem). A deeper step, `BY` or `OBVIOUS` starts that proof.
    let mut open: Option<(u32, String)> = None;
    let mut previous = "";
    let mut words = code.split_whitespace().peekable();
    while let Some(word) = words.next() {
        let is_reference = previous.ends_with(',') || previous == "BY";
        let step = word
            .strip_prefix('<')
            .and_then(|w| w.split_once('>'))
            .and_then(|(level, _)| level.parse::<u32>().ok())
            .filter(|_| !is_reference);
        let next = words.peek().copied().unwrap_or("");
        match word {
            "THEOREM" | "LEMMA" | "PROPOSITION" | "COROLLARY" => {
                if let Some((_, statement)) = open {
                    return Some(statement);
                }
                open = Some((0, format!("{word} {next}")));
            },
            "OMITTED" => return Some(open.map_or_else(|| word.to_string(), |(_, s)| s)),
            "BY" | "OBVIOUS" => open = None,
            _ => {},
        }
        if let Some(level) = step {
            if let Some((outer, statement)) = open.take() {
                if outer > 0 && level <= outer {
                    return Some(statement);
                }
            }
            // These steps state nothing that needs a proof.
            if !["DEFINE", "USE", "HIDE", "HAVE", "TAKE", "WITNESS"].contains(&next) {
                open = Some((level, format!("{word} {next}")));
            }
        }
        previous = word;
    }
    open.map(|(_, statement)| statement)
}

#[async_trait]
impl ProverBackend for TLAPSBackend {
    fn kind(&self) -> ProverKind {
        ProverKind::TLAPS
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
            "tlaps_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        for line in content.lines() {
            let l = line.trim();
            if l.is_empty()
                || l.starts_with("\\*")
                || l.starts_with("----")
                || l.starts_with("====")
            {
                continue;
            }
            if l.starts_with("THEOREM") {
                state.goals.push(Goal {
                    id: format!("goal_{}", state.goals.len()),
                    target: Term::Const(l.to_string()),
                    hypotheses: vec![],
                });
            }
        }
        if state.goals.is_empty() {
            state.goals.push(Goal {
                id: "goal_0".to_string(),
                target: Term::Const("TRUE".to_string()),
                hypotheses: vec![],
            });
        }
        Ok(state)
    }
    async fn apply_tactic(&self, _: &ProofState, _: &Tactic) -> Result<TacticResult> {
        Err(anyhow::anyhow!("TLAPS: use OBVIOUS/BY/QED"))
    }
    async fn verify_proof(&self, state: &ProofState) -> Result<bool> {
        if let Some(path) = state.metadata.get("source_path").and_then(|v| v.as_str()) {
            let source = super::bounded_read_proof_file(path).await?;
            return self.run_file(std::path::Path::new(path), &source).await;
        }
        let input = if state.metadata.contains_key("tlaps_source") {
            verdict::required_source("TLAPS", state, "tlaps_source")?.to_string()
        } else {
            // One theorem per goal; the summary line covers them all.
            verdict::single_goal_states("TLAPS", state)?;
            self.to_input_format(state)?
        };
        // The proof manager reads a file named after its module.
        let module = input
            .split_whitespace()
            .skip_while(|w| *w != "MODULE")
            .nth(1)
            .filter(|m| m.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
            .context("TLAPS: the source has no MODULE header")?;
        let dir = tempfile::tempdir().context("TLAPS: tempdir")?;
        let path = dir.path().join(format!("{module}.tla"));
        tokio::fs::write(&path, input.as_bytes()).await?;
        self.run_file(&path, &input).await
    }
    async fn export(&self, state: &ProofState) -> Result<String> {
        self.to_input_format(state)
    }
    async fn suggest_tactics(&self, state: &ProofState, limit: usize) -> Result<Vec<Tactic>> {
        // TLAPS (TLA+ Proof System) is the Isabelle-based backend for TLA+
        // proofs. Proof steps use the TLA+ proof language, which maps onto
        // these canonical decomposition tactics.
        let tactics = vec![
            Tactic::Custom {
                prover: "tlaps".to_string(),
                command: "BY".to_string(),
                args: vec!["SMT".to_string()],
            },
            Tactic::Custom {
                prover: "tlaps".to_string(),
                command: "BY".to_string(),
                args: vec!["Isabelle".to_string()],
            },
            Tactic::Custom {
                prover: "tlaps".to_string(),
                command: "OBVIOUS".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "tlaps".to_string(),
                command: "ASSUME".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "tlaps".to_string(),
                command: "CASE".to_string(),
                args: vec![],
            },
            Tactic::Custom {
                prover: "tlaps".to_string(),
                command: "USE".to_string(),
                args: vec![],
            },
            Tactic::Simplify,
        ];
        Ok(crate::provers::gnn_augment_tactics(&self.config, state, "tlaps", tactics, limit).await)
    }

    async fn search_theorems(&self, _pattern: &str) -> Result<Vec<String>> {
        // TLAPS delegates theorem search to its Isabelle back-end;
        // no native programmatic search interface is available.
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
    async fn test_tlaps_export() {
        let b = TLAPSBackend::new(ProverConfig {
            executable: PathBuf::from("tlapm"),
            timeout: 10,
            ..Default::default()
        });
        let mut s = ProofState::default();
        s.goals.push(Goal {
            id: "g".to_string(),
            target: Term::Const("TRUE".to_string()),
            hypotheses: vec![],
        });
        assert!(b.to_input_format(&s).unwrap().contains("MODULE"));
    }
    #[tokio::test]
    async fn test_tlaps_parse() {
        let b = TLAPSBackend::new(ProverConfig {
            executable: PathBuf::from("tlapm"),
            timeout: 10,
            ..Default::default()
        });
        let s = b
            .parse_string("---- MODULE T ----\nTHEOREM TRUE\n====")
            .await
            .unwrap();
        assert!(!s.goals.is_empty());
    }
    #[test]
    fn test_tlaps_result() {
        let b = TLAPSBackend::new(ProverConfig {
            executable: PathBuf::from("tlapm"),
            timeout: 10,
            ..Default::default()
        });
        assert!(b.parse_result("[INFO]: All 1 obligation proved.").unwrap());
    }

    /// Messages from `src/tlapm_lib.ml` in the TLAPS source. The proof
    /// manager itself was not available to run.
    #[test]
    fn verdict_reads_the_obligation_count() {
        let b = TLAPSBackend::new(ProverConfig::default());
        for (out, want) in [
            (
                "File \"./M.tla\", line 1:\n[INFO]: All 1 obligation proved.\n",
                Some(true),
            ),
            ("[INFO]: All 12 obligations proved.\n", Some(true)),
            ("[ERROR]: 1/3 obligations failed.\n", Some(false)),
            (
                "[INFO]: All 2 obligations proved.\n[ERROR]: 1/3 obligations failed.\n",
                Some(false),
            ),
            ("[INFO]: All 0 obligation proved.\n", None),
            (
                "[ERROR]: Could not prove or check:\n  PROVE unproved\n",
                Some(false),
            ),
            ("THEOREM proved == TRUE QED\n", None),
        ] {
            assert_eq!(b.parse_result(out).ok(), want, "{out}");
        }
    }

    #[test]
    fn verdict_every_statement_needs_a_proof() {
        for (source, complete) in [
            ("THEOREM A == TRUE\nOBVIOUS\n", true),
            (
                "THEOREM A == TRUE\n<1>1. TRUE OBVIOUS\n<1> QED BY <1>1\n",
                true,
            ),
            ("THEOREM A == TRUE\nBY DEF X\nLEMMA B == FALSE\n", false),
            ("THEOREM A == FALSE\nTHEOREM B == TRUE\nOBVIOUS\n", false),
            ("THEOREM A == FALSE\nPROOF OMITTED\n", false),
            ("THEOREM A == FALSE\n<1>1. FALSE\n<1> QED BY <1>1\n", false),
            ("THEOREM A == FALSE\n<1>1. TRUE OBVIOUS\n<1> QED\n", false),
            (
                "THEOREM A == TRUE\n<1>1. TRUE\n  <2> QED OBVIOUS\n<1> QED BY <1>1,\n <1>1\n",
                true,
            ),
            ("THEOREM A == FALSE \\* OBVIOUS\n", false),
            ("THEOREM A == FALSE (* PROOF\n OBVIOUS *)\n", false),
        ] {
            assert_eq!(
                statement_without_proof(source).is_none(),
                complete,
                "{source}"
            );
        }
    }

    #[test]
    fn verdict_states_every_goal() {
        let b = TLAPSBackend::new(ProverConfig::default());
        let mut s = ProofState::default();
        for g in ["TRUE", "FALSE"] {
            s.goals.push(Goal {
                id: g.to_string(),
                target: Term::Const(g.to_string()),
                hypotheses: vec![],
            });
        }
        assert_eq!(b.to_input_format(&s).unwrap().matches("THEOREM").count(), 2);
    }
}
