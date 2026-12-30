// SPDX-License-Identifier: MPL-2.0
//! A proof is proved when its prover says so, and on no other ground. The REST,
//! GraphQL and gRPC servers used to call a proof with no goal left a success,
//! whatever the prover said, so that Coq "proved" `1 = 2`.

mod common;

use common::mock_prover::MockProver;
use echidna::core::{ProofState, Tactic, TacticResult};
use echidna::provers::outcome::ProverOutcome;
use echidna::provers::{ProverConfig, ProverFactory, ProverKind};
use echidna::session::{judge, Session, Standing};

/// A proof with a theorem and no goal, as most parsers leave a finished script.
fn stated() -> ProofState {
    let mut state = common::simple_proof_state();
    state.goals.clear();
    state.context.axioms.push("stated".to_string());
    state
}

async fn session(parsed: ProofState, said: anyhow::Result<bool>) -> anyhow::Result<Session> {
    let prover = MockProver::new(ProverKind::Coq);
    prover.add_parse_result(Ok(parsed));
    prover.add_verify_result(said);
    Session::open(Box::new(prover), "…").await
}

#[tokio::test]
async fn only_the_prover_calls_a_proof_proved() {
    let open = common::simple_proof_state;
    assert!(!open().goals.is_empty());
    let broken = || anyhow::anyhow!("no such program");
    for (state, said, standing) in [
        (stated(), Ok(true), Standing::Proved),
        (stated(), Ok(false), Standing::Refused),
        (stated(), Err(broken()), Standing::Failed),
        (open(), Ok(true), Standing::Proved),
        (open(), Ok(false), Standing::Open),
        (open(), Err(broken()), Standing::Failed),
    ] {
        let label = format!("{} goals, {said:?}", state.goals.len());
        let session = session(state, said).await.unwrap();
        assert_eq!(session.standing(), standing, "{label}");
        let explained = !matches!(standing, Standing::Proved | Standing::Open);
        assert_eq!(session.reason().is_some(), explained, "{label}");
    }
}

#[tokio::test]
async fn a_text_that_states_nothing_opens_no_session() {
    let opened = session(ProofState::default(), Ok(true)).await;
    assert!(opened.is_err());
}

/// A tactic that closes the last goal is followed by the prover's check.
#[tokio::test]
async fn closing_the_last_goal_does_not_prove() {
    for (closing, said, standing) in [
        (TacticResult::QED, true, Standing::Proved),
        (TacticResult::QED, false, Standing::Open),
        (TacticResult::Success(stated()), true, Standing::Proved),
        (TacticResult::Success(stated()), false, Standing::Open),
    ] {
        let prover = MockProver::new(ProverKind::Lean);
        prover.add_parse_result(Ok(common::simple_proof_state()));
        // The mock answers with the last of these first.
        prover.add_verify_result(Ok(said));
        prover.add_verify_result(Ok(false));
        prover.add_tactic_result(Ok(closing));
        prover.add_tactic_result(Ok(TacticResult::Error("does not apply".into())));
        let mut session = Session::open(Box::new(prover), "…").await.unwrap();
        assert_eq!(session.standing(), Standing::Open);

        let applied = session.apply(&Tactic::Simplify).await.unwrap();
        assert_eq!(applied, Err("does not apply".to_string()));
        assert_eq!(session.standing(), Standing::Open);

        assert_eq!(session.apply(&Tactic::Simplify).await.unwrap(), Ok(()));
        assert_eq!(session.standing(), standing, "{said}");
        assert_eq!(session.reason().is_some(), !said);
    }
}

/// No backend, whether its prover is installed or not, proves nothing at all.
#[tokio::test]
async fn no_backend_proves_a_state_that_claims_nothing() {
    let mut fooled = Vec::new();
    for kind in ProverKind::all() {
        let prover = ProverFactory::create(kind, ProverConfig::default()).unwrap();
        let state = ProofState::default();
        let checked = judge(&*prover, &state).await;
        if matches!(checked, ProverOutcome::Proved { .. })
            || matches!(prover.verify_proof(&state).await, Ok(true))
        {
            fooled.push(kind);
        }
    }
    assert!(fooled.is_empty(), "{fooled:?}");
}
