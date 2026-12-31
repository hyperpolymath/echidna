// SPDX-License-Identifier: MPL-2.0
// ECHIDNA gRPC Server - wired to core

use echidna::core::Tactic as CoreTactic;
use echidna::prove_contract::ECHIDNA_VERSION;
use echidna::provers::{ProverConfig, ProverFactory, ProverKind as CoreProverKind};
use echidna::session::{Session, Standing};
use echidna_proto::v1::proof_service_server::{ProofService, ProofServiceServer};
use echidna_proto::v1::*;
use std::collections::HashMap;
use std::sync::Arc;
use tokio::sync::{Mutex, RwLock};
use tonic::{transport::Server, Request, Response, Status};

pub mod echidna_proto {
    pub mod v1 {
        tonic::include_proto!("echidna.v1");
    }
}

struct ProofSession {
    prover_kind: CoreProverKind,
    proof: Session,
    goal: String,
    start_time: std::time::Instant,
}

impl std::fmt::Debug for ProofSession {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ProofSession")
            .field("prover_kind", &self.prover_kind)
            .field("goal", &self.goal)
            .field("standing", &self.proof.standing())
            .finish()
    }
}

#[derive(Debug, Default)]
pub struct ProofServiceImpl {
    sessions: Arc<RwLock<HashMap<String, Arc<Mutex<ProofSession>>>>>,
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

        let mut config = ProverConfig::default();
        if let Some(timeout) = req.timeout_seconds {
            config.timeout = timeout as u64;
        }

        let prover = ProverFactory::create(core_kind, config)
            .map_err(|e| Status::internal(e.to_string()))?;

        let start_time = std::time::Instant::now();
        let proof = Session::open(prover, &req.goal)
            .await
            .map_err(|e| Status::invalid_argument(format!("Parse error: {e}")))?;

        let session = ProofSession {
            prover_kind: core_kind,
            proof,
            goal: req.goal,
            start_time,
        };
        let response = describe(proof_id.clone(), &session);

        self.sessions
            .write()
            .await
            .insert(proof_id, Arc::new(Mutex::new(session)));

        Ok(Response::new(response))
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
        Ok(Response::new(describe(req.proof_id, &session)))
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
            let status = status(&session.proof);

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
            let goals = session.proof.state.goals.len();
            let progress = if goals == 0 { 1.0 } else { 0.5 };

            let _ = tx
                .send(Ok(ProofUpdate {
                    proof_id: proof_id.clone(),
                    status,
                    message: format!("{} goals remaining", goals),
                    progress: Some(progress),
                }))
                .await;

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

        let tactic = parse_tactic(&req.tactic_name, &req.tactic_args);

        let applied = session
            .proof
            .apply(&tactic)
            .await
            .map_err(|e| Status::internal(e.to_string()))?;

        let mut proof_state = describe(req.proof_id, &session);
        let success = applied.is_ok();
        if let Err(reason) = applied {
            proof_state.error_message = Some(reason);
        }
        Ok(Response::new(TacticResponse {
            success,
            proof_state: Some(proof_state),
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
        let core_tactics = session
            .proof
            .prover
            .suggest_tactics(&session.proof.state, limit)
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

fn status(proof: &Session) -> i32 {
    let status = match proof.standing() {
        Standing::Proved => ProofStatus::Success,
        Standing::Open => ProofStatus::InProgress,
        Standing::Refused => ProofStatus::Failed,
        Standing::TimedOut => ProofStatus::Timeout,
        Standing::Failed => ProofStatus::Error,
    };
    status as i32
}

fn describe(proof_id: String, session: &ProofSession) -> ProofResponse {
    let script = &session.proof.state.proof_script;
    ProofResponse {
        proof_id,
        prover: core_kind_to_proto(session.prover_kind).unwrap_or_default(),
        goal: session.goal.clone(),
        status: status(&session.proof),
        proof_script: script.iter().map(|t| format!("{t:?}")).collect(),
        time_elapsed: Some(session.start_time.elapsed().as_secs_f64()),
        error_message: session.proof.reason().map(str::to_string),
    }
}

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

    /// Whether Coq is installed or not: the first proof used to end the process,
    /// and a proof with no goal left counted as a success.
    #[tokio::test]
    async fn a_wrong_proof_is_no_success() {
        let service = ProofServiceImpl::default();
        let submitted = SubmitProofRequest {
            goal: "Theorem t : 1 = 2. Proof. reflexivity. Qed.".to_string(),
            prover: ProverKind::Coq as i32,
            timeout_seconds: Some(30),
        };
        let answer = service.submit_proof(Request::new(submitted)).await.unwrap();
        let answer = answer.into_inner();
        assert!(
            [ProofStatus::Failed as i32, ProofStatus::Error as i32].contains(&answer.status),
            "{answer:?}"
        );
        assert!(answer.error_message.is_some());

        let nothing = SubmitProofRequest {
            goal: "nonsense".to_string(),
            prover: ProverKind::Vampire as i32,
            ..Default::default()
        };
        assert!(service.submit_proof(Request::new(nothing)).await.is_err());
    }
}
