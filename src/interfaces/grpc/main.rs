// SPDX-License-Identifier: MPL-2.0
// ECHIDNA gRPC Server - wired to core

use echidna::core::{Tactic as CoreTactic, TacticResult, Term};
use echidna::prove_contract::ECHIDNA_VERSION;
use echidna::provers::{ProverBackend, ProverConfig, ProverFactory, ProverKind as CoreProverKind};
use echidna_proto::v1::proof_service_server::{ProofService, ProofServiceServer};
use echidna_proto::v1::*;
use std::collections::HashMap;
use std::sync::Arc;
use tokio::sync::{Mutex, RwLock};
use tonic::{transport::Server, Request, Response, Status};

// FFI wrapper module — file lives next to main.rs.
mod ffi_wrapper;

pub mod echidna_proto {
    pub mod v1 {
        tonic::include_proto!("echidna.v1");
    }
}

/// Wrapper for FFI-based prover backend
struct FfiProverBackend {
    handle: i32,
    config: ProverConfig,
}

impl FfiProverBackend {
    pub fn new(handle: i32) -> Self {
        FfiProverBackend {
            handle,
            config: ProverConfig::default(),
        }
    }
}

#[async_trait::async_trait]
impl ProverBackend for FfiProverBackend {
    async fn parse_file(
        &self,
        path: std::path::PathBuf,
    ) -> anyhow::Result<echidna::core::ProofState> {
        let content = std::fs::read_to_string(&path)?;
        ffi_wrapper::parse_string(self.handle, &content)?;
        let mut state = echidna::core::ProofState::new(Term::Hole(content.clone()));
        state.metadata.insert(
            "source_path".to_string(),
            serde_json::Value::String(path.to_string_lossy().into_owned()),
        );
        state
            .metadata
            .insert("ffi_source".to_string(), serde_json::Value::String(content));
        Ok(state)
    }

    async fn parse_string(&self, content: &str) -> anyhow::Result<echidna::core::ProofState> {
        ffi_wrapper::parse_string(self.handle, content)?;
        let mut state = echidna::core::ProofState::new(Term::Hole(content.to_string()));
        state.metadata.insert(
            "ffi_source".to_string(),
            serde_json::Value::String(content.to_string()),
        );
        Ok(state)
    }

    async fn verify_proof(&self, _state: &echidna::core::ProofState) -> anyhow::Result<bool> {
        ffi_wrapper::verify_proof(self.handle)
    }

    async fn apply_tactic(
        &self,
        state: &echidna::core::ProofState,
        tactic: &CoreTactic,
    ) -> anyhow::Result<TacticResult> {
        let tactic_str = format!("{:?}", tactic);
        if ffi_wrapper::apply_tactic(self.handle, &tactic_str)? {
            Ok(TacticResult::Success(state.clone()))
        } else {
            Ok(TacticResult::Error("Tactic failed".to_string()))
        }
    }

    async fn suggest_tactics(
        &self,
        _state: &echidna::core::ProofState,
        limit: usize,
    ) -> anyhow::Result<Vec<CoreTactic>> {
        let tactic_names = ffi_wrapper::suggest_tactics(self.handle, limit)?;
        let tactics = tactic_names
            .into_iter()
            .map(|name| CoreTactic::Custom {
                prover: "ffi".to_string(),
                command: name,
                args: vec![],
            })
            .collect();
        Ok(tactics)
    }

    async fn search_theorems(&self, _pattern: &str) -> anyhow::Result<Vec<String>> {
        // FFI layer doesn't expose theorem search yet; return empty so the
        // gRPC service can still satisfy the trait contract.
        Ok(Vec::new())
    }

    async fn export(&self, _state: &echidna::core::ProofState) -> anyhow::Result<String> {
        ffi_wrapper::export_proof(self.handle)
    }

    async fn version(&self) -> anyhow::Result<String> {
        ffi_wrapper::get_version()
    }

    fn kind(&self) -> CoreProverKind {
        // This is a bit simplified - in a real implementation we'd track the kind
        CoreProverKind::Lean // Default, would need to be set during creation
    }

    fn config(&self) -> &ProverConfig {
        &self.config
    }

    fn set_config(&mut self, config: ProverConfig) {
        self.config = config;
    }
}

struct ProofSession {
    prover_kind: CoreProverKind,
    prover: Box<dyn ProverBackend>,
    state: Option<echidna::core::ProofState>,
    goal: String,
    status: i32,
    history: Vec<String>,
    start_time: std::time::Instant,
}

impl std::fmt::Debug for ProofSession {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ProofSession")
            .field("prover_kind", &self.prover_kind)
            .field("goal", &self.goal)
            .field("status", &self.status)
            .finish()
    }
}

#[derive(Debug)]
pub struct ProofServiceImpl {
    sessions: Arc<RwLock<HashMap<String, Arc<Mutex<ProofSession>>>>>,
    ffi_initialized: bool,
}

impl Default for ProofServiceImpl {
    fn default() -> Self {
        // Initialize FFI layer
        let ffi_initialized = ffi_wrapper::init_ffi().is_ok();
        if ffi_initialized {
            tracing::info!("FFI layer initialized successfully");
        } else {
            tracing::warn!("FFI layer initialization failed, falling back to direct Rust calls");
        }

        ProofServiceImpl {
            sessions: Arc::new(RwLock::new(HashMap::new())),
            ffi_initialized,
        }
    }
}

#[tonic::async_trait]
impl ProofService for ProofServiceImpl {
    async fn submit_proof(
        &self,
        request: Request<SubmitProofRequest>,
    ) -> Result<Response<ProofResponse>, Status> {
        let req = request.into_inner();

        let core_kind = proto_kind_to_core(req.prover)
            .ok_or_else(|| Status::invalid_argument("Unknown prover kind"))?;

        let proof_id = echidna::ids::new_record_id().to_string();

        // Try FFI path first if available
        if self.ffi_initialized {
            match ffi_wrapper::create_prover(echidna::ffi::kind_to_u8(core_kind)) {
                Ok(handle) => {
                    if ffi_wrapper::parse_string(handle, &req.goal).is_ok() {
                        let valid = ffi_wrapper::verify_proof(handle).unwrap_or(false);

                        let status = if valid {
                            ProofStatus::Success as i32
                        } else {
                            ProofStatus::InProgress as i32
                        };

                        let session = ProofSession {
                            prover_kind: core_kind,
                            prover: Box::new(FfiProverBackend::new(handle)),
                            state: Some(echidna::core::ProofState::new(Term::Hole(
                                req.goal.clone(),
                            ))),
                            goal: req.goal.clone(),
                            status,
                            history: vec![],
                            start_time: std::time::Instant::now(),
                        };

                        self.sessions
                            .write()
                            .await
                            .insert(proof_id.clone(), Arc::new(Mutex::new(session)));

                        return Ok(Response::new(ProofResponse {
                            proof_id,
                            prover: req.prover,
                            goal: req.goal,
                            status,
                            proof_script: vec![],
                            time_elapsed: None,
                            error_message: None,
                        }));
                    }
                },
                Err(e) => {
                    tracing::warn!("FFI prover creation failed: {}", e);
                },
            }
        }

        // Fallback to direct Rust path
        let mut config = ProverConfig::default();
        if let Some(timeout) = req.timeout_seconds {
            config.timeout = timeout as u64;
        }

        let prover = ProverFactory::create(core_kind, config)
            .map_err(|e| Status::internal(e.to_string()))?;

        let proof_state = prover
            .parse_string(&req.goal)
            .await
            .map_err(|e| Status::invalid_argument(format!("Parse error: {}", e)))?;

        let valid = prover.verify_proof(&proof_state).await.unwrap_or(false);

        let status = if valid || proof_state.goals.is_empty() {
            ProofStatus::Success as i32
        } else {
            ProofStatus::InProgress as i32
        };

        let script: Vec<String> = proof_state
            .proof_script
            .iter()
            .map(|t| format!("{:?}", t))
            .collect();

        let session = ProofSession {
            prover_kind: core_kind,
            prover,
            state: Some(proof_state),
            goal: req.goal.clone(),
            status,
            history: vec![],
            start_time: std::time::Instant::now(),
        };

        self.sessions
            .write()
            .await
            .insert(proof_id.clone(), Arc::new(Mutex::new(session)));

        Ok(Response::new(ProofResponse {
            proof_id,
            prover: req.prover,
            goal: req.goal,
            status,
            proof_script: script,
            time_elapsed: None,
            error_message: None,
        }))
    }

    async fn get_proof_status(
        &self,
        request: Request<GetProofStatusRequest>,
    ) -> Result<Response<ProofResponse>, Status> {
        let req = request.into_inner();
        let sessions = self.sessions.read().await;
        let session_arc = sessions
            .get(&req.proof_id)
            .ok_or_else(|| Status::not_found("Proof not found"))?
            .clone();
        drop(sessions);

        let session = session_arc.lock().await;
        let elapsed = session.start_time.elapsed().as_secs_f64();

        let script: Vec<String> = session
            .state
            .as_ref()
            .map(|s| s.proof_script.iter().map(|t| format!("{:?}", t)).collect())
            .unwrap_or_default();

        Ok(Response::new(ProofResponse {
            proof_id: req.proof_id,
            prover: core_kind_to_proto(session.prover_kind).unwrap_or_default(),
            goal: session.goal.clone(),
            status: session.status,
            proof_script: script,
            time_elapsed: Some(elapsed),
            error_message: None,
        }))
    }

    type StreamProofStream = tokio_stream::wrappers::ReceiverStream<Result<ProofUpdate, Status>>;

    async fn stream_proof(
        &self,
        request: Request<StreamProofRequest>,
    ) -> Result<Response<Self::StreamProofStream>, Status> {
        let req = request.into_inner();
        let sessions = self.sessions.read().await;
        let session_arc = sessions
            .get(&req.proof_id)
            .ok_or_else(|| Status::not_found("Proof not found"))?
            .clone();
        drop(sessions);

        let proof_id = req.proof_id.clone();
        let (tx, rx) = tokio::sync::mpsc::channel(16);

        tokio::spawn(async move {
            let session = session_arc.lock().await;
            let status = session.status;

            // Send initial status
            let _ = tx
                .send(Ok(ProofUpdate {
                    proof_id: proof_id.clone(),
                    status,
                    message: "Proof session active".to_string(),
                    progress: Some(0.0),
                }))
                .await;

            // Send current state
            if let Some(state) = &session.state {
                let goals = state.goals.len();
                let progress = if goals == 0 { 1.0 } else { 0.5 };

                let _ = tx
                    .send(Ok(ProofUpdate {
                        proof_id: proof_id.clone(),
                        status,
                        message: format!("{} goals remaining", goals),
                        progress: Some(progress),
                    }))
                    .await;
            }

            // Send completion
            let _ = tx
                .send(Ok(ProofUpdate {
                    proof_id,
                    status,
                    message: "Stream complete".to_string(),
                    progress: Some(1.0),
                }))
                .await;
        });

        Ok(Response::new(tokio_stream::wrappers::ReceiverStream::new(
            rx,
        )))
    }

    async fn apply_tactic(
        &self,
        request: Request<ApplyTacticRequest>,
    ) -> Result<Response<TacticResponse>, Status> {
        let req = request.into_inner();

        let sessions = self.sessions.read().await;
        let session_arc = sessions
            .get(&req.proof_id)
            .ok_or_else(|| Status::not_found("Proof not found"))?
            .clone();
        drop(sessions);

        let mut session = session_arc.lock().await;

        let proof_state = session
            .state
            .as_ref()
            .ok_or_else(|| Status::failed_precondition("No proof state"))?;

        let tactic = parse_tactic(&req.tactic_name, &req.tactic_args);

        let result = session
            .prover
            .apply_tactic(proof_state, &tactic)
            .await
            .map_err(|e| Status::internal(e.to_string()))?;

        let success = match &result {
            TacticResult::Success(new_state) => {
                let complete = new_state.is_complete();
                session.state = Some(new_state.clone());
                session.history.push(format!("{:?}", tactic));
                if complete {
                    session.status = ProofStatus::Success as i32;
                }
                true
            },
            TacticResult::QED => {
                session.status = ProofStatus::Success as i32;
                if let Some(s) = session.state.as_mut() {
                    s.goals.clear();
                }
                true
            },
            TacticResult::Error(_) => false,
        };

        let elapsed = session.start_time.elapsed().as_secs_f64();
        let script: Vec<String> = session
            .state
            .as_ref()
            .map(|s| s.proof_script.iter().map(|t| format!("{:?}", t)).collect())
            .unwrap_or_default();

        Ok(Response::new(TacticResponse {
            success,
            proof_state: Some(ProofResponse {
                proof_id: req.proof_id,
                prover: core_kind_to_proto(session.prover_kind).unwrap_or_default(),
                goal: session.goal.clone(),
                status: session.status,
                proof_script: script,
                time_elapsed: Some(elapsed),
                error_message: match &result {
                    TacticResult::Error(msg) => Some(msg.clone()),
                    _ => None,
                },
            }),
        }))
    }

    async fn cancel_proof(
        &self,
        request: Request<CancelProofRequest>,
    ) -> Result<Response<CancelProofResponse>, Status> {
        let req = request.into_inner();
        let mut sessions = self.sessions.write().await;
        let success = sessions.remove(&req.proof_id).is_some();
        Ok(Response::new(CancelProofResponse { success }))
    }

    async fn list_provers(
        &self,
        _request: Request<ListProversRequest>,
    ) -> Result<Response<ListProversResponse>, Status> {
        let provers: Vec<echidna_proto::v1::ProverInfo> = CoreProverKind::all()
            .into_iter()
            // A prover the proto cannot name is left out: no request could ask
            // for it, and it used to be listed as `UNSPECIFIED`.
            .filter_map(|kind| {
                Some(echidna_proto::v1::ProverInfo {
                    kind: core_kind_to_proto(kind)?,
                    version: format!("{kind:?} (ECHIDNA v{ECHIDNA_VERSION})"),
                    tier: kind.tier() as i32,
                    complexity: kind.complexity() as i32,
                    available: true,
                })
            })
            .collect();

        Ok(Response::new(ListProversResponse { provers }))
    }

    async fn suggest_tactics(
        &self,
        request: Request<SuggestTacticsRequest>,
    ) -> Result<Response<SuggestTacticsResponse>, Status> {
        let req = request.into_inner();
        let limit = req.limit.unwrap_or(5) as usize;

        let sessions = self.sessions.read().await;
        let session_arc = sessions
            .get(&req.proof_id)
            .ok_or_else(|| Status::not_found("Proof not found"))?
            .clone();
        drop(sessions);

        let session = session_arc.lock().await;
        let proof_state = session
            .state
            .as_ref()
            .ok_or_else(|| Status::failed_precondition("No proof state"))?;

        let core_tactics = session
            .prover
            .suggest_tactics(proof_state, limit)
            .await
            .unwrap_or_default();

        let tactics: Vec<echidna_proto::v1::Tactic> = core_tactics
            .iter()
            .map(|t| echidna_proto::v1::Tactic {
                name: format!("{:?}", t),
                args: vec![],
                description: Some("Prover-suggested tactic".to_string()),
                confidence: None,
            })
            .collect();

        Ok(Response::new(SuggestTacticsResponse { tactics }))
    }
}

// ========== Helpers ==========

fn parse_tactic(name: &str, args: &[String]) -> CoreTactic {
    match name.to_lowercase().as_str() {
        "apply" => CoreTactic::Apply(args.first().cloned().unwrap_or_default()),
        "intro" => CoreTactic::Intro(args.first().cloned()),
        "rewrite" => CoreTactic::Rewrite(args.first().cloned().unwrap_or_default()),
        "simplify" | "simp" => CoreTactic::Simplify,
        "reflexivity" | "refl" => CoreTactic::Reflexivity,
        "assumption" => CoreTactic::Assumption,
        _ => CoreTactic::Custom {
            prover: "grpc".to_string(),
            command: name.to_string(),
            args: args.to_vec(),
        },
    }
}

fn proto_kind_to_core(kind: i32) -> Option<CoreProverKind> {
    match kind {
        1 => Some(CoreProverKind::Agda),
        2 => Some(CoreProverKind::Coq),
        3 => Some(CoreProverKind::Lean),
        4 => Some(CoreProverKind::Isabelle),
        5 => Some(CoreProverKind::Z3),
        6 => Some(CoreProverKind::CVC5),
        7 => Some(CoreProverKind::Metamath),
        8 => Some(CoreProverKind::HOLLight),
        9 => Some(CoreProverKind::Mizar),
        10 => Some(CoreProverKind::PVS),
        11 => Some(CoreProverKind::ACL2),
        12 => Some(CoreProverKind::HOL4),
        13 => Some(CoreProverKind::Idris2),
        14 => Some(CoreProverKind::Vampire),
        15 => Some(CoreProverKind::EProver),
        16 => Some(CoreProverKind::SPASS),
        17 => Some(CoreProverKind::AltErgo),
        _ => None,
    }
}

/// The proto value for `kind`, or `None` when the proto cannot name it.
fn core_kind_to_proto(kind: CoreProverKind) -> Option<i32> {
    (0..=i32::from(u8::MAX)).find(|code| proto_kind_to_core(*code) == Some(kind))
}

#[tokio::main]
async fn main() -> Result<(), Box<dyn std::error::Error>> {
    #[cfg(unix)]
    tokio::spawn(echidna::provers::process::stop_provers_on_signal());

    tracing_subscriber::fmt()
        .with_env_filter(tracing_subscriber::EnvFilter::from_default_env())
        .init();

    let addr = "[::1]:50051".parse()?;
    let proof_service = ProofServiceImpl::default();

    tracing::info!("gRPC server listening on {}", addr);

    Server::builder()
        .add_service(ProofServiceServer::new(proof_service))
        .serve(addr)
        .await?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A proto name stands for the core prover of the same name, both ways,
    /// and the core provers without one are not listed under another.
    #[test]
    fn every_proto_prover_is_the_core_prover_of_that_name() {
        let plain = |name: &str| name.replace('_', "").to_uppercase();
        let mut named = 0;
        for code in 1..=i32::from(u8::MAX) {
            let proto = echidna_proto::v1::ProverKind::try_from(code).ok();
            let core = proto_kind_to_core(code);
            assert_eq!(
                proto.is_some(),
                core.is_some(),
                "{code}: {proto:?} {core:?}"
            );
            let (Some(proto), Some(core)) = (proto, core) else {
                continue;
            };
            let proto = proto.as_str_name().trim_start_matches("PROVER_KIND_");
            assert_eq!(plain(proto), plain(&format!("{core:?}")), "{code}");
            assert_eq!(core_kind_to_proto(core), Some(code));
            named += 1;
        }
        assert!(named > 0);
        assert_eq!(proto_kind_to_core(0), None, "UNSPECIFIED names no prover");
        assert_eq!(core_kind_to_proto(CoreProverKind::Boogie), None);
    }

    #[tokio::test]
    async fn listed_provers_carry_their_own_kind() {
        let service = ProofServiceImpl::default();
        let listed = service
            .list_provers(Request::new(ListProversRequest {}))
            .await
            .unwrap()
            .into_inner()
            .provers;
        assert!(!listed.is_empty());
        for info in listed {
            let core = proto_kind_to_core(info.kind).expect("a listed prover has a kind");
            assert!(info.version.starts_with(&format!("{core:?} ")), "{info:?}");
        }
    }
}
