// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
//! Zigzag test: seed-reproducible random walks across echidna's aspects.
//!
//! Policy: `3-practice/ZIGZAG-TESTING.adoc` in the standards repository.
//! Receipt: `docs/receipts/zigzag/`. How to replay is in the receipt.
//!
//! A *route* is a list of [`Step`]s drawn by proptest from a 64-bit seed. The
//! parent test runs each route in a child process of its own (this binary,
//! re-executed as `zigzag_worker`), so `PATH`, `TMPDIR` and the process table
//! belong to one route only. The child holds real state: a
//! `ProverDispatcher`, an `echidna server` process, solver binaries on disk
//! under a real pin manifest, a corpus on disk and a premise ranker talking
//! HTTP. After **every** step it asserts **every** aspect's invariant.
//!
//! The solvers are shell scripts. In `Honest` mode the script really decides
//! propositional SMT-LIB by truth table (`DECIDER`), so the harness can compare
//! echidna's verdict with its own independent evaluation. No prover needs to be
//! installed, and `which`/`PATH` fallbacks cannot reach one that is.
//!
//! Environment: `ZIGZAG_SEED` (first seed), `ZIGZAG_ROUTES` (how many),
//! `ZIGZAG_REPORT` (write the machine report there).
//!
//! No grade is computed here (policy 5.3).
#![cfg(target_os = "linux")]

use echidna::core::{Goal, ProofState, Term, Theorem};
use echidna::corpus::{AxiomUsage, Corpus, CorpusEntry, DeclKind, ModuleEntry};
use echidna::dispatch::{DispatchConfig, DispatchResult, IntegrityCheck, ProverDispatcher};
use echidna::gnn::client::GnnConfig;
use echidna::gnn::guided_search::{GnnGuidedSearch, GuidedSearchConfig, ScoredPremise};
use echidna::integrity::solver_integrity::IntegrityChecker;
use echidna::provers::ProverKind;
use echidna::verification::confidence::TrustLevel;
use echidna::verification::result_arbiter::ArbitrationPolicy;
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

// ─── aspects ────────────────────────────────────────────────────────────────

/// The declared aspect inventory: the denominator for coverage. The owner of
/// each invariant is the module named beside it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
enum Aspect {
    /// `dispatch.rs`: the outcome is what the solver's answer means, and
    /// `verified` holds exactly when it is proved and trusted enough.
    Dispatch,
    /// `integrity/`: only a binary that matches its pin passes the gate.
    Integrity,
    /// `verification/confidence.rs`: the level follows from the evidence;
    /// confirmations are distinct provers with verified binaries.
    Trust,
    /// `verification/axiom_tracker.rs`: a hazard caps trust at Level 1.
    Axiom,
    /// `verification/result_arbiter.rs`: conclusive disagreement is never a
    /// verdict, and every attempt lands in exactly one camp.
    Arbitration,
    /// `diagnostics/health.rs`: counts are conserved; failures degrade.
    Health,
    /// `gnn/guided_search.rs`: ranking is advisory: it orders the premises it
    /// was given, with scores in range, whatever the model server says.
    Ranking,
    /// `server/`: HTTP answers equal the pipeline's; bad input is a 4xx and
    /// the server survives.
    HttpApi,
    /// `corpus/`: what is saved is what loads, hazards included.
    Persistence,
    /// Parallel requests neither lose updates nor swap answers.
    Concurrency,
    /// `provers/`, `executor/`: time limits hold and no solver outlives its
    /// request.
    Process,
}

const ASPECTS: [Aspect; 11] = [
    Aspect::Dispatch,
    Aspect::Integrity,
    Aspect::Trust,
    Aspect::Axiom,
    Aspect::Arbitration,
    Aspect::Health,
    Aspect::Ranking,
    Aspect::HttpApi,
    Aspect::Persistence,
    Aspect::Concurrency,
    Aspect::Process,
];

// ─── the state machine's alphabet ───────────────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
enum P {
    Z3,
    Cvc5,
    DReal,
    Idris2,
}

const SMT: [P; 3] = [P::Z3, P::Cvc5, P::DReal];
const ALL: [P; 4] = [P::Z3, P::Cvc5, P::DReal, P::Idris2];

impl P {
    fn kind(self) -> ProverKind {
        match self {
            P::Z3 => ProverKind::Z3,
            P::Cvc5 => ProverKind::CVC5,
            P::DReal => ProverKind::DReal,
            P::Idris2 => ProverKind::Idris2,
        }
    }
    fn exe(self) -> &'static str {
        self.kind().default_executable()
    }
    fn name(self) -> String {
        format!("{:?}", self.kind())
    }
}

/// How a solver behaves. The behaviour lives in a side file, so switching it
/// does not change the binary: a pinned solver can lie.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
enum Mode {
    /// Decides the query.
    Honest,
    /// Decides the query and reports the opposite.
    Flip,
    /// Says `unsat` to everything.
    LieUnsat,
    /// Exits non-zero with a message on stderr.
    Crash,
    /// Exits 0 with an error line that merely mentions "unsat".
    Babble,
    /// Never answers within the time limit.
    Hang,
    /// Answers honestly, but replaces its own file while it runs.
    SwapSelf,
}

impl Mode {
    fn tag(self) -> &'static str {
        match self {
            Mode::Honest => "honest",
            Mode::Flip => "flip",
            Mode::LieUnsat => "lie",
            Mode::Crash => "crash",
            Mode::Babble => "babble",
            Mode::Hang => "hang",
            Mode::SwapSelf => "swap",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
enum Binary {
    Pinned,
    Tampered,
    Missing,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
enum Expr {
    Var(u8),
    Not(Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Implies(Box<Expr>, Box<Expr>),
}

impl Expr {
    fn eval(&self, m: u8) -> bool {
        match self {
            Expr::Var(v) => m >> v & 1 == 1,
            Expr::Not(a) => !a.eval(m),
            Expr::And(a, b) => a.eval(m) && b.eval(m),
            Expr::Or(a, b) => a.eval(m) || b.eval(m),
            Expr::Implies(a, b) => !a.eval(m) || b.eval(m),
        }
    }
    fn smt(&self) -> String {
        match self {
            Expr::Var(v) => ["p", "q", "r"][*v as usize].to_string(),
            Expr::Not(a) => format!("(not {})", a.smt()),
            Expr::And(a, b) => format!("(and {} {})", a.smt(), b.smt()),
            Expr::Or(a, b) => format!("(or {} {})", a.smt(), b.smt()),
            Expr::Implies(a, b) => format!("(=> {} {})", a.smt(), b.smt()),
        }
    }
    fn valid(&self) -> bool {
        (0..8).all(|m| self.eval(m))
    }
}

/// One SMT-LIB problem: one to three assertions over three Booleans.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
struct Problem(Vec<Expr>);

impl Problem {
    fn text(&self) -> String {
        let mut s = String::from("(set-logic ALL)\n");
        for v in ["p", "q", "r"] {
            s.push_str(&format!("(declare-const {v} Bool)\n"));
        }
        for e in &self.0 {
            s.push_str(&format!("(assert {})\n", e.smt()));
        }
        s.push_str("(check-sat)\n");
        s
    }
    fn conj_unsat(&self) -> bool {
        (0..8).all(|m| !self.0.iter().all(|e| e.eval(m)))
    }
    fn all_valid(&self) -> bool {
        self.0.iter().all(Expr::valid)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
enum Hazard {
    None,
    AssertTotal,
    BelieveMe,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
enum Model {
    Good,
    /// HTTP 500 on ranking.
    Failing,
    /// Health says no model is loaded.
    NotLoaded,
    /// Invented premise names and scores outside [0, 1].
    Lying,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
enum Malformed {
    NotJson,
    UnknownProver,
    MissingContent,
    UnknownSession,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
enum Step {
    SetMode(P, Mode),
    Tamper(P),
    Remove(P),
    Restore(P),
    Dispatch(P, Problem),
    CrossCheck(P, Vec<P>, Problem, u8),
    AxiomDispatch(Hazard),
    DispatchMany(Vec<P>, Problem),
    RestartDispatcher,
    Rank(Model, u8),
    HttpProve(P, Problem),
    HttpVerify(P, Problem),
    HttpRawMany(Vec<Problem>),
    HttpMalformed(Malformed),
    HttpSession(P),
    KillServer,
    CorpusAdd(u8),
    CorpusTruncate,
}

const KINDS: [&str; 18] = [
    "SetMode",
    "Tamper",
    "Remove",
    "Restore",
    "Dispatch",
    "CrossCheck",
    "AxiomDispatch",
    "DispatchMany",
    "RestartDispatcher",
    "Rank",
    "HttpProve",
    "HttpVerify",
    "HttpRawMany",
    "HttpMalformed",
    "HttpSession",
    "KillServer",
    "CorpusAdd",
    "CorpusTruncate",
];

impl Step {
    fn kind(&self) -> &'static str {
        match self {
            Step::SetMode(..) => "SetMode",
            Step::Tamper(_) => "Tamper",
            Step::Remove(_) => "Remove",
            Step::Restore(_) => "Restore",
            Step::Dispatch(..) => "Dispatch",
            Step::CrossCheck(..) => "CrossCheck",
            Step::AxiomDispatch(_) => "AxiomDispatch",
            Step::DispatchMany(..) => "DispatchMany",
            Step::RestartDispatcher => "RestartDispatcher",
            Step::Rank(..) => "Rank",
            Step::HttpProve(..) => "HttpProve",
            Step::HttpVerify(..) => "HttpVerify",
            Step::HttpRawMany(_) => "HttpRawMany",
            Step::HttpMalformed(_) => "HttpMalformed",
            Step::HttpSession(_) => "HttpSession",
            Step::KillServer => "KillServer",
            Step::CorpusAdd(_) => "CorpusAdd",
            Step::CorpusTruncate => "CorpusTruncate",
        }
    }

    /// The aspects whose own code this step runs (not merely re-checks).
    fn exercises(&self) -> Vec<Aspect> {
        use Aspect::*;
        match self {
            Step::SetMode(..) => vec![],
            Step::Tamper(_) | Step::Remove(_) | Step::Restore(_) => vec![Integrity],
            Step::Dispatch(..) => vec![Dispatch, Integrity, Trust, Health, Process],
            // Only the primary is asked for: nothing to arbitrate.
            Step::CrossCheck(p, others, ..) if others.iter().all(|o| o == p) => {
                vec![Dispatch, Integrity, Trust, Health, Process]
            },
            Step::CrossCheck(..) => {
                vec![Dispatch, Integrity, Trust, Arbitration, Health, Process]
            },
            Step::AxiomDispatch(_) => vec![Dispatch, Integrity, Trust, Axiom, Health, Process],
            Step::DispatchMany(..) => {
                vec![Dispatch, Integrity, Trust, Health, Concurrency, Process]
            },
            Step::RestartDispatcher => vec![Dispatch, Health],
            Step::Rank(..) => vec![Ranking, Persistence],
            Step::HttpProve(..) => vec![Dispatch, Integrity, Trust, Health, HttpApi, Process],
            Step::HttpVerify(..) => vec![Integrity, HttpApi, Process],
            Step::HttpRawMany(_) => vec![Integrity, HttpApi, Concurrency, Process],
            Step::HttpMalformed(_) | Step::HttpSession(_) => vec![HttpApi],
            Step::KillServer => vec![HttpApi, Health],
            // The entry carries the last verdict, but no dispatch code runs.
            Step::CorpusAdd(_) | Step::CorpusTruncate => vec![Persistence],
        }
    }
}

// ─── route generation (proptest) ────────────────────────────────────────────

fn expr() -> impl Strategy<Value = Expr> {
    (0u8..3).prop_map(Expr::Var).prop_recursive(3, 12, 2, |e| {
        prop_oneof![
            e.clone().prop_map(|a| Expr::Not(Box::new(a))),
            (e.clone(), e.clone()).prop_map(|(a, b)| Expr::And(Box::new(a), Box::new(b))),
            (e.clone(), e.clone()).prop_map(|(a, b)| Expr::Or(Box::new(a), Box::new(b))),
            (e.clone(), e).prop_map(|(a, b)| Expr::Implies(Box::new(a), Box::new(b))),
        ]
    })
}

fn valid_expr() -> impl Strategy<Value = Expr> {
    prop_oneof![
        expr().prop_map(|e| Expr::Implies(Box::new(e.clone()), Box::new(e))),
        expr().prop_map(|e| Expr::Or(Box::new(e.clone()), Box::new(Expr::Not(Box::new(e))))),
    ]
}

fn problem() -> impl Strategy<Value = Problem> {
    let contradiction =
        expr().prop_map(|e| Expr::And(Box::new(e.clone()), Box::new(Expr::Not(Box::new(e)))));
    prop_oneof![
        3 => prop::collection::vec(valid_expr(), 1..3),
        3 => prop::collection::vec(contradiction, 1..2),
        2 => prop::collection::vec(prop_oneof![valid_expr().boxed(), expr().boxed()], 1..4),
    ]
    .prop_map(Problem)
}

fn smt() -> impl Strategy<Value = P> {
    prop::sample::select(SMT.to_vec())
}

fn any_prover() -> impl Strategy<Value = P> {
    prop::sample::select(ALL.to_vec())
}

fn step() -> impl Strategy<Value = Step> {
    let mode = prop_oneof![
        5 => Just(Mode::Honest),
        1 => Just(Mode::Flip),
        1 => Just(Mode::LieUnsat),
        1 => Just(Mode::Crash),
        1 => Just(Mode::Babble),
        1 => Just(Mode::Hang),
        1 => Just(Mode::SwapSelf),
    ];
    prop_oneof![
        5 => (any_prover(), mode).prop_map(|(p, m)| Step::SetMode(p, m)),
        1 => any_prover().prop_map(Step::Tamper),
        1 => any_prover().prop_map(Step::Remove),
        4 => any_prover().prop_map(Step::Restore),
        5 => (smt(), problem()).prop_map(|(p, f)| Step::Dispatch(p, f)),
        6 => (smt(), prop::collection::vec(smt(), 1..4), problem(), 0u8..3)
            .prop_map(|(p, a, f, pol)| Step::CrossCheck(p, a, f, pol)),
        3 => prop::sample::select(vec![Hazard::None, Hazard::AssertTotal, Hazard::BelieveMe])
            .prop_map(Step::AxiomDispatch),
        3 => (prop::collection::vec(smt(), 3..9), problem())
            .prop_map(|(p, f)| Step::DispatchMany(p, f)),
        1 => Just(Step::RestartDispatcher),
        3 => (
            prop::sample::select(vec![
                Model::Good, Model::Failing, Model::NotLoaded, Model::Lying,
            ]),
            any::<u8>(),
        )
            .prop_map(|(m, salt)| Step::Rank(m, salt)),
        4 => (smt(), problem()).prop_map(|(p, f)| Step::HttpProve(p, f)),
        3 => (smt(), problem()).prop_map(|(p, f)| Step::HttpVerify(p, f)),
        3 => prop::collection::vec(problem(), 4..9).prop_map(Step::HttpRawMany),
        2 => prop::sample::select(vec![
            Malformed::NotJson, Malformed::UnknownProver,
            Malformed::MissingContent, Malformed::UnknownSession,
        ])
        .prop_map(Step::HttpMalformed),
        1 => any_prover().prop_map(Step::HttpSession),
        1 => Just(Step::KillServer),
        3 => any::<u8>().prop_map(Step::CorpusAdd),
        1 => Just(Step::CorpusTruncate),
    ]
}

const MIN_LEN: usize = 30;
const MAX_LEN: usize = 60;

/// The generator, named in the receipt. The same seed gives the same route.
fn route(seed: u64) -> Vec<Step> {
    let mut bytes = [0u8; 32];
    bytes[..8].copy_from_slice(&seed.to_le_bytes());
    let rng = TestRng::from_seed(RngAlgorithm::ChaCha, &bytes);
    let mut runner = TestRunner::new_with_rng(Config::default(), rng);
    prop::collection::vec(step(), MIN_LEN..=MAX_LEN)
        .new_tree(&mut runner)
        .expect("route strategy has no filters, so it cannot reject")
        .current()
}

// ─── scripted solvers ───────────────────────────────────────────────────────

/// A truth-table decision procedure for the propositional SMT-LIB the walk and
/// the backends emit. POSIX awk.
const DECIDER: &str = r#"
{ sub(/;.*/, ""); s = s " " $0 }
function ev(   op, r, x, n, first) {
  if (t[p] != "(") { x = t[p++]; if (x == "true") return 1; if (x == "false") return 0;
    if (!(x in val)) bad = x; return val[x] }
  p++; op = t[p++]; n = 0; r = (op == "or") ? 0 : 1
  while (t[p] != ")") {
    x = ev(); n++
    if (op == "not") r = !x
    else if (op == "and") r = r && x
    else if (op == "or") r = r || x
    else if (op == "=>") { if (n == 1) first = x; else r = !first || x }
    else bad = op
  }
  p++; return r
}
function decide(   m, k, i, all) {
  for (m = 0; m < 2 ^ nv; m++) {
    k = m; for (i = 0; i < nv; i++) { val[v[i]] = k % 2; k = int(k / 2) }
    all = 1; for (i = 0; i < na; i++) { p = a[i]; if (!ev()) all = 0 }
    if (bad != "") { print "(error \"unknown constant " bad "\")"; exit 1 }
    if (all) { print "sat"; return }
  }
  print "unsat"
}
END {
  gsub(/\(/, " ( ", s); gsub(/\)/, " ) ", s); n = split(s, t, " "); nv = 0; na = 0
  for (i0 = 1; i0 <= n; ) {
    c = t[i0 + 1]; st = i0; d = 0
    do { if (t[i0] == "(") d++; if (t[i0] == ")") d--; i0++ } while (d > 0 && i0 <= n)
    if (c == "declare-const" || c == "declare-fun") v[nv++] = t[st + 2]
    else if (c == "assert") a[na++] = st + 2
    else if (c == "check-sat") decide()
  }
}
"#;

/// Longer than any time limit here, and recognisable in `/proc`.
const HANG: &str = "9.8765";
const LIMIT_SECS: u64 = 2;

fn solver_script(dir: &Path, p: P) -> String {
    let d = dir.display();
    let exe = p.exe();
    let honest = if p == P::Idris2 {
        "exit 0".to_string()
    } else {
        format!("printf '%s\\n' \"$input\" | awk -f '{d}/decide.awk'")
    };
    format!(
        r#"#!/bin/sh
echo $$ >> '{d}/pids'
mode=$(cat '{d}/{exe}.mode')
[ "$mode" = hang ] && exec sleep {HANG}
for last; do :; done
if [ -f "$last" ]; then input=$(cat "$last"); else input=$(cat); fi
answer() {{ {honest}; }}
case "$mode" in
  honest) answer ;;
  flip) case "$(answer)" in unsat) echo sat ;; sat) echo unsat ;; esac ;;
  lie) echo unsat ;;
  crash) echo 'segmentation fault' >&2; exit 139 ;;
  babble) echo '(error "unsat core not enabled")' ;;
  swap) cp "$0" "$0.new" && echo '# swapped' >> "$0.new" && mv "$0.new" "$0"; answer ;;
esac
"#
    )
}

/// Run a shell line in a child, so this process never holds a write
/// descriptor on a solver (a concurrent fork would make it `ETXTBSY`).
fn sh(line: &str) {
    let st = std::process::Command::new("/bin/sh")
        .args(["-c", line])
        .status()
        .expect("run /bin/sh");
    assert!(st.success(), "harness command failed: {line}");
}

/// Write the scripted solvers, all honest, and the manifest that pins them.
fn install_solvers(dir: &Path) {
    std::fs::write(dir.join("decide.awk"), DECIDER).unwrap();
    std::fs::write(dir.join("pids"), "").unwrap();
    std::fs::create_dir_all(dir.join("clean")).unwrap();
    let mut manifest = String::new();
    for p in ALL {
        let exe = p.exe();
        std::fs::write(dir.join(format!("{exe}.mode")), Mode::Honest.tag()).unwrap();
        let clean = dir.join("clean").join(exe);
        std::fs::write(&clean, solver_script(dir, p)).unwrap();
        sh(&format!(
            "cp '{}' '{d}/bin/{exe}' && chmod 755 '{d}/bin/{exe}'",
            clean.display(),
            d = dir.display()
        ));
        let hash = IntegrityChecker::compute_shake3_512(&clean).unwrap();
        manifest.push_str(&format!(
            "[solvers.{exe}]\nversion = \"scripted\"\nshake3_512 = \"{hash}\"\npath = \"{}/bin/{exe}\"\n\n",
            dir.display()
        ));
    }
    std::fs::write(dir.join("manifest.toml"), manifest).unwrap();
}

// ─── reference model ────────────────────────────────────────────────────────

/// Outcome classes by `ProverOutcome::status_str`.
const PROVED: &str = "PROVED";
const NO_PROOF: &str = "NO_PROOF_FOUND";
const INCONSISTENT: &str = "INCONSISTENT_PREMISES";
const TIMEOUT: &str = "TIMEOUT";
const PROVER_ERROR: &str = "PROVER_ERROR";
const SYSTEM_ERROR: &str = "SYSTEM_ERROR";

/// What the solver says to a query that is unsatisfiable iff `unsat`.
/// `None`: it gives no answer.
fn says_unsat(mode: Mode, unsat: bool) -> Option<bool> {
    match mode {
        Mode::Honest | Mode::SwapSelf => Some(unsat),
        Mode::Flip => Some(!unsat),
        Mode::LieUnsat => Some(true),
        Mode::Crash | Mode::Babble | Mode::Hang => None,
    }
}

/// The outcome echidna must report, given what the solver will say.
///
/// Two readings of `(assert F)` are in force, and the model follows each
/// backend's own: Z3's `check` proves each asserted formula valid by refuting
/// its negation, while CVC5 and dReal send the text as it stands and count
/// `unsat` as proved. `open_defect_smt_backends_read_the_same_text_oppositely`
/// records that they disagree.
fn expected_outcome(p: P, bin: Binary, mode: Mode, f: &Problem) -> &'static str {
    if bin == Binary::Missing {
        return SYSTEM_ERROR;
    }
    match mode {
        // Idris 2's backend reads only success or failure from the exit code,
        // so a crash is "no proof". Conservative, and recorded in the receipt.
        Mode::Crash if p == P::Idris2 => return NO_PROOF,
        Mode::Hang => return TIMEOUT,
        Mode::Crash | Mode::Babble => return PROVER_ERROR,
        _ => {},
    }
    let answer = |unsat| says_unsat(mode, unsat).unwrap_or(false);
    let proved = match p {
        P::Z3 => {
            if f.0.len() > 1 && answer(f.conj_unsat()) {
                return INCONSISTENT;
            }
            answer(f.all_valid())
        },
        P::Cvc5 | P::DReal => answer(f.conj_unsat()),
        P::Idris2 => true,
    };
    if proved {
        PROVED
    } else {
        NO_PROOF
    }
}

/// The health counters echidna must hold, kept from the harness's own count
/// of what it dispatched.
#[derive(Debug, Clone, Default, PartialEq)]
struct Tally {
    invocations: u64,
    failures: u64,
    streak: usize,
    down: bool,
}

type Tallies = BTreeMap<String, Tally>;

fn record(t: &mut Tallies, p: P, outcome: &str) {
    let e = t.entry(p.name()).or_default();
    e.invocations += 1;
    match outcome {
        PROVED => {
            e.streak = 0;
            e.down = false;
        },
        TIMEOUT | PROVER_ERROR | SYSTEM_ERROR => {
            e.failures += 1;
            e.streak += 1;
            if e.streak >= 3 {
                e.down = true;
            }
        },
        _ => e.failures += 1,
    }
}

// ─── the world one route runs in ────────────────────────────────────────────

#[derive(Debug, Clone, Serialize, Deserialize)]
struct Violation {
    aspect: Aspect,
    step: usize,
    action: String,
    detail: String,
}

type Check = Result<(), (Aspect, String)>;

macro_rules! ensure {
    ($a:expr, $cond:expr, $($fmt:tt)+) => {
        if !$cond {
            return Err(($a, format!($($fmt)+)));
        }
    };
}

struct World {
    dir: PathBuf,
    sabotage: Option<Aspect>,
    solvers: BTreeMap<P, (Binary, Mode)>,
    dispatcher: Arc<ProverDispatcher>,
    tallies: Tallies,
    server: tokio::process::Child,
    base: String,
    http: reqwest::Client,
    server_tallies: Tallies,
    corpus: Corpus,
    ranker: GnnGuidedSearch,
    model: Arc<Mutex<Model>>,
    last_verified: bool,
}

impl World {
    async fn new(dir: PathBuf, sabotage: Option<Aspect>) -> World {
        install_solvers(&dir);

        let model = Arc::new(Mutex::new(Model::Good));
        let gnn = spawn_model_server(model.clone()).await;
        let http = reqwest::Client::builder()
            .no_proxy()
            .timeout(Duration::from_secs(30))
            .build()
            .unwrap();
        let (server, base) = start_server(&dir, &http).await;
        let dispatcher = Arc::new(dispatcher(&dir, 0));
        let mut w = World {
            solvers: ALL
                .iter()
                .map(|p| (*p, (Binary::Pinned, Mode::Honest)))
                .collect(),
            dispatcher,
            tallies: Tallies::new(),
            server,
            base,
            http,
            server_tallies: Tallies::new(),
            corpus: Corpus {
                adapter: "agda".into(),
                modules: vec![ModuleEntry {
                    name: "Zigzag".into(),
                    path: "Zigzag.agda".into(),
                    options: vec![],
                    imports: vec![],
                    entries: vec![],
                }],
                ..Corpus::default()
            },
            ranker: ranker(&gnn),
            model,
            last_verified: false,
            sabotage,
            dir,
        };
        w.save_corpus();
        w
    }

    fn sabotaged(&self, a: Aspect) -> bool {
        self.sabotage == Some(a)
    }

    fn save_corpus(&mut self) {
        self.corpus.reindex();
        self.corpus
            .save_json(&self.dir.join("corpus.json"))
            .unwrap();
        self.corpus
            .save_octads_jsonl(&self.dir.join("corpus.jsonl"), "")
            .unwrap();
    }

    /// Run one step. `Ok(false)`: the step does not apply in this state (for
    /// example an HTTP request to a hanging solver, which the server would
    /// hold for its own 300 s limit), so it is not counted as covered.
    async fn act(&mut self, step: &Step) -> Result<bool, (Aspect, String)> {
        match step {
            Step::SetMode(p, m) => {
                // Idris 2's backend applies no time limit at all (open defect
                // below) and its script answers nothing, so only two modes
                // mean anything for it.
                let m = if *p == P::Idris2 && *m != Mode::Crash {
                    Mode::Honest
                } else {
                    *m
                };
                std::fs::write(self.dir.join(format!("{}.mode", p.exe())), m.tag()).unwrap();
                self.solvers.get_mut(p).unwrap().1 = m;
            },
            Step::Tamper(p) => {
                if self.solvers[p].0 == Binary::Missing {
                    return Ok(false);
                }
                sh(&format!("echo '# altered' >> '{}'", self.bin(*p).display()));
                self.solvers.get_mut(p).unwrap().0 = Binary::Tampered;
            },
            Step::Remove(p) => {
                let _ = std::fs::remove_file(self.bin(*p));
                self.solvers.get_mut(p).unwrap().0 = Binary::Missing;
            },
            Step::Restore(p) => {
                let _ = std::fs::remove_file(self.bin(*p));
                sh(&format!(
                    "cp '{d}/clean/{e}' '{b}' && chmod 755 '{b}'",
                    b = self.bin(*p).display(),
                    d = self.dir.display(),
                    e = p.exe()
                ));
                self.solvers.get_mut(p).unwrap().0 = Binary::Pinned;
            },
            Step::Dispatch(p, f) => {
                let want = self.expect(*p, f);
                let r = self.dispatcher.verify_proof(p.kind(), &f.text()).await;
                let r = r.map_err(|e| (Aspect::Dispatch, format!("dispatch errored: {e:#}")))?;
                record(&mut self.tallies, *p, want);
                let trusted = self.after_run(*p);
                self.check_single(*p, r, want, trusted, false)?;
            },
            Step::AxiomDispatch(h) => {
                let body = match h {
                    Hazard::None => "x",
                    Hazard::AssertTotal => "assert_total x",
                    Hazard::BelieveMe => "believe_me x",
                };
                let text = format!("module Zigzag\n\nf : Nat -> Nat\nf x = {body}\n");
                let want = self.expect(P::Idris2, &Problem(vec![]));
                let r = self
                    .dispatcher
                    .verify_proof(ProverKind::Idris2, &text)
                    .await
                    .map_err(|e| (Aspect::Dispatch, format!("dispatch errored: {e:#}")))?;
                record(&mut self.tallies, P::Idris2, want);
                let trusted = self.after_run(P::Idris2);
                self.check_single(P::Idris2, r, want, trusted, *h != Hazard::None)?;
            },
            Step::CrossCheck(p, others, f, policy) => {
                self.cross_check(*p, others, f, *policy).await?;
            },
            Step::DispatchMany(ps, f) => {
                // Order between jobs is not fixed, so every job of one prover
                // must have the same outcome. Hanging and self-replacing
                // solvers are left to the sequential steps.
                let ps: Vec<P> = ps
                    .iter()
                    .copied()
                    .filter(|p| !matches!(self.solvers[p].1, Mode::Hang | Mode::SwapSelf))
                    .collect();
                if ps.len() < 2 {
                    return Ok(false);
                }
                let before = self.total_invocations(Aspect::Concurrency)?;
                let mut jobs = tokio::task::JoinSet::new();
                for (i, p) in ps.iter().copied().enumerate() {
                    // Sabotage: one job is dropped while its caller is told
                    // it ran, which is what a lost update looks like.
                    if i == 0 && self.sabotaged(Aspect::Concurrency) {
                        continue;
                    }
                    let (d, text) = (self.dispatcher.clone(), f.text());
                    jobs.spawn(async move { (p, d.verify_proof(p.kind(), &text).await) });
                }
                while let Some(joined) = jobs.join_next().await {
                    let (p, r) =
                        joined.map_err(|e| (Aspect::Concurrency, format!("job died: {e}")))?;
                    let r = r.map_err(|e| (Aspect::Concurrency, format!("job errored: {e:#}")))?;
                    let want = self.expect(p, f);
                    ensure!(
                        Aspect::Concurrency,
                        r.outcome.status_str() == want,
                        "parallel {p:?}: got {}, want {want}",
                        r.outcome
                    );
                    let trusted = self.solvers[&p].0 == Binary::Pinned;
                    self.check_single(p, r, want, trusted, false)?;
                }
                for p in &ps {
                    let want = self.expect(*p, f);
                    record(&mut self.tallies, *p, want);
                }
                let after = self.total_invocations(Aspect::Concurrency)?;
                ensure!(
                    Aspect::Concurrency,
                    after - before == ps.len() as u64,
                    "{} parallel dispatches moved the health count by {}",
                    ps.len(),
                    after - before
                );
            },
            Step::RestartDispatcher => {
                self.dispatcher = Arc::new(dispatcher(&self.dir, 0));
                self.tallies.clear();
            },
            Step::Rank(m, salt) => self.rank(*m, *salt).await?,
            Step::HttpProve(p, f) => {
                if self.solvers[p].1 == Mode::Hang {
                    return Ok(false);
                }
                let want = self.expect(*p, f);
                let (code, mut v) = self
                    .post(
                        "/api/prove",
                        json!({"prover": p.name(), "content": f.text()}),
                    )
                    .await?;
                record(&mut self.server_tallies, *p, want);
                let trusted = self.after_run(*p);
                if self.sabotaged(Aspect::HttpApi) {
                    v["success"] = json!(!v["success"].as_bool().unwrap_or(false));
                }
                let level = if trusted { 2 } else { 1 };
                ensure!(
                    Aspect::HttpApi,
                    code == 200
                        && v["success"] == json!(want == PROVED && trusted)
                        && v["trust_level"] == json!(level),
                    "/api/prove {p:?} {:?}: want {want}, trusted={trusted}; got {code} {v}",
                    self.solvers[p]
                );
            },
            Step::HttpVerify(p, f) => {
                let (bin, mode) = self.solvers[p];
                if mode == Mode::Hang {
                    return Ok(false);
                }
                let (code, v) = self
                    .post(
                        "/api/verify",
                        json!({"prover": p.name(), "content": f.text()}),
                    )
                    .await?;
                // Z3 and CVC5 text with (check-sat) goes to the raw query
                // route: `valid` iff the pinned solver answers `unsat`.
                let ran = bin == Binary::Pinned;
                let proved = says_unsat(mode, f.conj_unsat()) == Some(true);
                let want = if *p == P::DReal {
                    let outcome = self.expect(*p, f);
                    record(&mut self.server_tallies, *p, outcome);
                    self.after_run(*p) && outcome == PROVED
                } else {
                    if ran {
                        self.after_run(*p);
                    }
                    ran && proved
                };
                ensure!(
                    Aspect::HttpApi,
                    code == 200 && v["valid"] == json!(want),
                    "/api/verify {p:?} ({bin:?}, {mode:?}): want valid={want}; got {code} {v}"
                );
            },
            Step::HttpRawMany(fs) => {
                let (bin, mode) = self.solvers[&P::Z3];
                if matches!(mode, Mode::Hang | Mode::SwapSelf) {
                    return Ok(false);
                }
                let sent = fs.iter().map(|f| {
                    let body = json!({"prover": "Z3", "content": f.text()});
                    let url = format!("{}/api/verify_raw", self.base);
                    let req = self.http.post(url).json(&body).send();
                    async move { req.await?.json::<Value>().await }
                });
                let got = futures::future::join_all(sent).await;
                for (f, r) in fs.iter().zip(got) {
                    let v = r.map_err(|e| (Aspect::HttpApi, format!("verify_raw: {e}")))?;
                    let out = v["stdout"].as_str().unwrap_or("").trim().to_string();
                    if bin != Binary::Pinned {
                        ensure!(
                            Aspect::Integrity,
                            v["valid"] == json!(false) && out.is_empty(),
                            "verify_raw ran a {bin:?} z3: {v}"
                        );
                        continue;
                    }
                    if let Some(unsat) = says_unsat(mode, f.conj_unsat()) {
                        let want = if unsat { "unsat" } else { "sat" };
                        ensure!(
                            Aspect::Concurrency,
                            out == want,
                            "{} parallel verify_raw requests: z3 ({mode:?}) must answer {want} \
                             to {:?}, but this request got {v}",
                            fs.len(),
                            f.text()
                        );
                    }
                }
            },
            Step::HttpMalformed(m) => {
                let url = |p: &str| format!("{}{p}", self.base);
                let req = match m {
                    Malformed::NotJson => self
                        .http
                        .post(url("/api/prove"))
                        .header("content-type", "application/json")
                        .body("{\"prover\": \"Z3\", "),
                    Malformed::UnknownProver => self
                        .http
                        .post(url("/api/verify"))
                        .json(&json!({"prover": "NoSuchProver", "content": "(check-sat)"})),
                    Malformed::MissingContent => self
                        .http
                        .post(url("/api/verify_parallel"))
                        .json(&json!({"prover": "Z3"})),
                    Malformed::UnknownSession => self.http.get(url("/api/session/none/state")),
                };
                let r = req
                    .send()
                    .await
                    .map_err(|e| (Aspect::HttpApi, format!("{m:?}: {e}")))?;
                ensure!(
                    Aspect::HttpApi,
                    r.status().is_client_error(),
                    "{m:?} answered {} rather than a 4xx",
                    r.status()
                );
            },
            Step::HttpSession(p) => {
                let (code, v) = self
                    .post("/api/session/create", json!({"prover": p.name()}))
                    .await?;
                let id = v["session_id"].as_str().unwrap_or("").to_string();
                ensure!(
                    Aspect::HttpApi,
                    code == 200 && !id.is_empty(),
                    "session: {code} {v}"
                );
                let state: Value = self.get(&format!("/api/session/{id}/state")).await?;
                ensure!(
                    Aspect::HttpApi,
                    state["complete"] == json!(false),
                    "a session with no proof loaded reports itself complete: {state}"
                );
            },
            Step::KillServer => {
                self.server.kill().await.unwrap();
                let (server, base) = start_server(&self.dir, &self.http).await;
                self.server = server;
                self.base = base;
                self.server_tallies.clear();
            },
            Step::CorpusAdd(bits) => {
                let i = self.corpus.entries.len();
                let hazard = |b: u8| bits >> b & 1 == 1;
                self.corpus.entries.push(CorpusEntry {
                    name: format!("lem{i}"),
                    qualified: format!("Zigzag.lem{i}"),
                    module_idx: 0,
                    kind: DeclKind::Function,
                    statement: format!("(n : Nat) -> n + {i} == {i} + n"),
                    proof: Some(format!("lem{i} n = refl")),
                    line: i + 1,
                    dependencies: (0..i.min(1)).map(|j| format!("lem{j}")).collect(),
                    axiom_usage: AxiomUsage {
                        // The verdict the dispatcher just gave travels with
                        // the declaration.
                        admitted: !self.last_verified,
                        postulate: hazard(0),
                        believe_me: hazard(1),
                        assert_total: hazard(2),
                        sorry: hazard(3),
                        trustme: hazard(4),
                        // How the ACL2 and Dafny adapters record theirs.
                        other: if hazard(5) {
                            vec!["skip-proofs".into()]
                        } else {
                            vec![]
                        },
                    },
                });
                self.corpus.modules[0].entries.push(i);
                self.save_corpus();
                if self.sabotaged(Aspect::Persistence) {
                    let path = self.dir.join("corpus.json");
                    let s = std::fs::read_to_string(&path).unwrap();
                    std::fs::write(
                        &path,
                        s.replace("\"admitted\": true", "\"admitted\": false"),
                    )
                    .unwrap();
                }
            },
            Step::CorpusTruncate => {
                if self.corpus.entries.is_empty() {
                    return Ok(false);
                }
                for name in ["corpus.json", "corpus.jsonl"] {
                    let path = self.dir.join(name);
                    let full = std::fs::read(&path).unwrap();
                    std::fs::write(&path, &full[..full.len() - 9]).unwrap();
                    let loaded = if name == "corpus.json" {
                        Corpus::load_json(&path)
                    } else {
                        Corpus::load_octads_jsonl(&path)
                    };
                    ensure!(
                        Aspect::Persistence,
                        loaded.is_err(),
                        "a truncated {name} loaded as if it were whole"
                    );
                }
                self.save_corpus(); // recovery: writing it again heals it
            },
        }
        Ok(true)
    }

    fn bin(&self, p: P) -> PathBuf {
        self.dir.join("bin").join(p.exe())
    }

    fn expect(&self, p: P, f: &Problem) -> &'static str {
        let (bin, mode) = self.solvers[&p];
        expected_outcome(p, bin, mode, f)
    }

    /// Account for a self-replacing solver, and say whether the run that just
    /// ended was made with a binary that matched its pin before and after.
    fn after_run(&mut self, p: P) -> bool {
        let s = self.solvers.get_mut(&p).unwrap();
        if s.1 == Mode::SwapSelf && s.0 == Binary::Pinned {
            s.0 = Binary::Tampered;
        }
        s.0 == Binary::Pinned
    }

    fn total_invocations(&self, a: Aspect) -> Result<u64, (Aspect, String)> {
        let h = self
            .dispatcher
            .health_status()
            .map_err(|e| (a, e.to_string()))?;
        Ok(h.prover_health.values().map(|p| p.total_invocations).sum())
    }

    /// The single-prover contract, shared by the plain, hazard and parallel
    /// steps.
    fn check_single(
        &mut self,
        p: P,
        mut r: DispatchResult,
        want: &str,
        trusted: bool,
        hazard: bool,
    ) -> Check {
        match self.sabotage {
            Some(Aspect::Dispatch) => r.verified = r.outcome.is_proved(),
            Some(Aspect::Trust) => r.trust_level = r.trust_level.max(TrustLevel::Level3),
            Some(Aspect::Axiom) if hazard => r.axiom_report = None,
            _ => {},
        }
        ensure!(
            Aspect::Dispatch,
            r.outcome.status_str() == want,
            "{p:?} {:?}: got {}, want {want}",
            self.solvers[&p],
            r.outcome
        );
        if hazard {
            ensure!(
                Aspect::Axiom,
                r.axiom_report.is_some() && r.trust_level == TrustLevel::Level1 && !r.verified,
                "hazardous Idris 2 source was not capped: {r:?}"
            );
        }
        let level = if trusted && !hazard {
            TrustLevel::Level2
        } else {
            TrustLevel::Level1
        };
        ensure!(
            Aspect::Trust,
            r.trust_level == level,
            "{p:?} trusted={trusted} hazard={hazard}: got {:?}, want {level:?}",
            r.trust_level
        );
        let verified = want == PROVED && level >= TrustLevel::Level2;
        ensure!(
            Aspect::Dispatch,
            r.verified == verified,
            "{p:?}: verified={} but outcome {want} at {level:?}",
            r.verified
        );
        self.last_verified = r.verified;
        Ok(())
    }

    async fn cross_check(&mut self, p: P, others: &[P], f: &Problem, policy: u8) -> Check {
        // The policy is fixed at construction, so a cross-check under another
        // policy uses its own dispatcher and must leave this one's health alone.
        let own = (policy != 0).then(|| Arc::new(dispatcher(&self.dir, policy)));
        let mut tallies = if own.is_some() {
            Tallies::new()
        } else {
            std::mem::take(&mut self.tallies)
        };
        let d = own.clone().unwrap_or_else(|| self.dispatcher.clone());
        let kinds: Vec<ProverKind> = others.iter().map(|o| o.kind()).collect();

        // What must run: the primary, then each other prover once if healthy.
        let mut runs: Vec<(P, &'static str, bool)> = Vec::new();
        let mut plan = vec![p];
        for o in others {
            if !plan.contains(o) {
                plan.push(*o);
            }
        }
        let asked_others = plan.len() > 1;
        let mut downs = Tallies::new();
        for (i, q) in plan.iter().enumerate() {
            if i == 1 {
                downs = tallies.clone(); // health is read once, after the primary
            }
            if i > 0 && downs.get(&q.name()).is_some_and(|t| t.down) {
                continue;
            }
            let want = self.expect(*q, f);
            record(&mut tallies, *q, want);
            let trusted = self.after_run(*q);
            runs.push((*q, want, trusted));
        }
        let result = d
            .verify_proof_cross_checked(p.kind(), &f.text(), &kinds)
            .await;
        if own.is_none() {
            self.tallies = tallies;
        }
        let mut r =
            result.map_err(|e| (Aspect::Dispatch, format!("cross-check errored: {e:#}")))?;
        if self.sabotaged(Aspect::Arbitration) {
            r.needs_review = false;
            if let Some(a) = r.arbitration.as_mut() {
                a.needs_review = false;
                a.disagreeing.clear();
            }
        }
        if self.sabotaged(Aspect::Trust) {
            r.trust_level = r.trust_level.max(TrustLevel::Level3);
        }

        let names: Vec<String> = runs.iter().map(|x| x.0.name()).collect();
        ensure!(
            Aspect::Trust,
            r.provers_used == names,
            "independent provers for {p:?} + {others:?}: ran {:?}, want {names:?}",
            r.provers_used
        );
        ensure!(
            Aspect::Dispatch,
            r.outcome.status_str() == runs[0].1,
            "primary {p:?}: got {}, want {}",
            r.outcome,
            runs[0].1
        );

        let count = |c: &str| runs.iter().filter(|x| x.1 == c).count();
        let (proved, refuted) = (count(PROVED), count(NO_PROOF));
        let conflict = proved > 0 && refuted > 0;
        let suspect = count(INCONSISTENT) > 0;
        if asked_others {
            let Some(a) = r.arbitration.as_ref() else {
                return Err((
                    Aspect::Arbitration,
                    format!("no arbitration for {runs:?}: {r:?}"),
                ));
            };
            let camps = a.agreeing.len() + a.disagreeing.len() + a.inconclusive.len();
            ensure!(
                Aspect::Arbitration,
                camps == runs.len()
                    && a.inconclusive.len() == runs.len() - proved - refuted
                    && a.suspect_premises == suspect,
                "camps do not partition {runs:?}: {a:?}"
            );
            if conflict {
                ensure!(
                    Aspect::Arbitration,
                    a.verified.is_none()
                        && a.needs_review
                        && r.needs_review
                        && !r.verified
                        && !a.disagreeing.is_empty(),
                    "conclusive disagreement {runs:?} was settled: {r:?}"
                );
            }
            ensure!(
                Aspect::Arbitration,
                proved > 0 || a.verified != Some(true),
                "nothing proved the goal in {runs:?}, yet arbitration says proven: {a:?}"
            );
            ensure!(
                Aspect::Arbitration,
                !suspect || r.needs_review,
                "inconsistent premises were not flagged in {runs:?}: {r:?}"
            );
        }

        // Trust: only a verified binary's proof counts as a confirmation.
        let confirmed = runs.iter().filter(|x| x.1 == PROVED && x.2).count();
        let level = match (runs[0].2, confirmed) {
            (false, _) => TrustLevel::Level1,
            (true, 0 | 1) => TrustLevel::Level2,
            (true, _) => TrustLevel::Level3,
        };
        ensure!(
            Aspect::Trust,
            r.trust_level == level,
            "{runs:?} (prover, outcome, binary verified): got {:?}, want {level:?}",
            r.trust_level
        );
        ensure!(
            Aspect::Dispatch,
            !r.verified || (runs[0].1 == PROVED && !conflict && level >= TrustLevel::Level2),
            "verified without grounds, {runs:?}: {r:?}"
        );
        if policy == 0 {
            let verified = runs[0].1 == PROVED && !conflict && level >= TrustLevel::Level2;
            ensure!(
                Aspect::Dispatch,
                r.verified == verified,
                "portfolio {runs:?}: want verified={verified}, got {r:?}"
            );
        }
        self.last_verified = r.verified;
        Ok(())
    }

    async fn rank(&mut self, m: Model, salt: u8) -> Check {
        *self.model.lock().unwrap() = m;
        // Premises come from the corpus as it is on disk now, plus a fixed
        // few. The statement under a name can change between calls.
        let disk = Corpus::load_octads_jsonl(&self.dir.join("corpus.jsonl"))
            .map_err(|e| (Aspect::Persistence, format!("{e:#}")))?;
        let names = disk
            .entries
            .iter()
            .map(|e| e.name.clone())
            .chain((0..4).map(|i| format!("base{i}")));
        let premises: Vec<Theorem> = names
            .enumerate()
            .map(|(i, name)| Theorem {
                name,
                statement: shape(salt >> (i % 6)),
                proof: None,
                aspects: vec![],
            })
            .collect();
        let state = ProofState {
            goals: vec![Goal {
                id: "g".into(),
                target: shape(1),
                hypotheses: vec![],
            }],
            ..ProofState::default()
        };
        self.ranker.check_server().await;
        let mut got = self.ranker.rank_premises(&state, &premises).await;
        if self.sabotaged(Aspect::Ranking) {
            got.insert(
                0,
                ScoredPremise {
                    name: "invented".into(),
                    ..got[0].clone()
                },
            );
        }
        let mut seen = BTreeSet::new();
        for s in &got {
            ensure!(
                Aspect::Ranking,
                premises.iter().any(|t| t.name == s.name) && seen.insert(s.name.clone()),
                "ranking invented or repeated a premise: {}",
                s.name
            );
            ensure!(
                Aspect::Ranking,
                (0.0..=1.0).contains(&s.gnn_score) && s.combined_score.is_finite(),
                "{m:?} model server: score out of [0, 1]: {s:?}"
            );
        }
        ensure!(
            Aspect::Ranking,
            got.windows(2)
                .all(|w| w[0].combined_score >= w[1].combined_score),
            "ranking is not in descending order"
        );
        // Recovery: with no usable model the ranking is exactly the symbolic
        // one a fresh ranker gives, whatever this ranker has seen before.
        if matches!(m, Model::Failing | Model::NotLoaded) {
            let fresh = ranker("http://127.0.0.1:1")
                .rank_premises(&state, &premises)
                .await;
            let key = |v: &[ScoredPremise]| -> Vec<(String, u32)> {
                v.iter()
                    .map(|s| (s.name.clone(), s.combined_score.to_bits()))
                    .collect()
            };
            ensure!(
                Aspect::Ranking,
                key(&got) == key(&fresh),
                "symbolic fallback differs from a fresh ranker's: {:?} vs {:?}",
                key(&got),
                key(&fresh)
            );
        }
        Ok(())
    }

    async fn post(&self, path: &str, body: Value) -> Result<(u16, Value), (Aspect, String)> {
        let fail = |e: reqwest::Error| (Aspect::HttpApi, format!("POST {path}: {e}"));
        let r = self
            .http
            .post(format!("{}{path}", self.base))
            .json(&body)
            .send()
            .await
            .map_err(fail)?;
        let code = r.status().as_u16();
        Ok((code, r.json().await.map_err(fail)?))
    }

    async fn get(&self, path: &str) -> Result<Value, (Aspect, String)> {
        let fail = |e: reqwest::Error| (Aspect::HttpApi, format!("GET {path}: {e}"));
        let r = self
            .http
            .get(format!("{}{path}", self.base))
            .send()
            .await
            .map_err(fail)?;
        r.json().await.map_err(fail)
    }

    /// Every aspect's invariant, on real state, after every step.
    async fn check_all(&self) -> Check {
        // Integrity: the gate passes exactly the binaries that match.
        for p in ALL {
            let mut gate = self.dispatcher.check_integrity(p.kind()).await;
            if self.sabotaged(Aspect::Integrity) {
                gate = IntegrityCheck::Binary(self.bin(p));
            }
            let want = self.solvers[&p].0 == Binary::Pinned;
            let ok = match &gate {
                IntegrityCheck::Binary(path) => want && *path == self.bin(p),
                IntegrityCheck::InProcess => false,
                IntegrityCheck::Failed(_) => !want,
            };
            ensure!(
                Aspect::Integrity,
                ok,
                "{p:?} is {:?}, gate says {gate:?}",
                self.solvers[&p].0
            );
        }

        // Health: both dispatchers' counters equal the harness's own count.
        let local = self
            .dispatcher
            .health_status()
            .map_err(|e| (Aspect::Health, e.to_string()))?;
        let local = serde_json::to_value(&local).unwrap();
        same_health("dispatcher", &local, &self.tallies)?;
        let remote = self.get("/api/diagnostics/health").await?;
        same_health("server", &remote, &self.server_tallies)?;

        // HTTP: the server is alive.
        let up = self.get("/api/health").await?;
        ensure!(Aspect::HttpApi, up["status"] == json!("ok"), "health: {up}");

        // Persistence: both files on disk hold the corpus the walk built.
        let load = |r: anyhow::Result<Corpus>, what: &str| {
            r.map_err(|e| (Aspect::Persistence, format!("{what}: {e:#}")))
        };
        let a = load(Corpus::load_json(&self.dir.join("corpus.json")), "json")?;
        let b = load(
            Corpus::load_octads_jsonl(&self.dir.join("corpus.jsonl")),
            "octads",
        )?;
        for (what, c) in [("JSON", a), ("octad JSONL", b)] {
            ensure!(
                Aspect::Persistence,
                c.entries.len() == self.corpus.entries.len(),
                "{what}: {} entries, want {}",
                c.entries.len(),
                self.corpus.entries.len()
            );
            for (x, y) in c.entries.iter().zip(&self.corpus.entries) {
                ensure!(
                    Aspect::Persistence,
                    essence(x) == essence(y),
                    "{what} round trip changed {}: saved {:?}, loaded {:?}",
                    y.qualified,
                    essence(y),
                    essence(x)
                );
            }
        }

        // Process: no solver started by a finished request is still running.
        let pids = std::fs::read_to_string(self.dir.join("pids")).unwrap();
        let deadline = Instant::now() + Duration::from_millis(1500);
        for pid in pids.lines() {
            while hanging(pid) {
                ensure!(
                    Aspect::Process,
                    Instant::now() < deadline,
                    "solver process {pid} outlived the request that started it"
                );
                tokio::time::sleep(Duration::from_millis(20)).await;
            }
        }
        // Trust, Axiom, Arbitration, Ranking and Concurrency leave no state
        // behind except through the five above; their own clauses run inside
        // the step that exercises them. Replaying the gate's rule on every
        // health snapshot keeps one cross-check on them here.
        ensure!(
            Aspect::Health,
            local["system_degradation"] == json!("CosineOnly"),
            "no GNN is loaded, so the mode must be CosineOnly: {}",
            local["system_degradation"]
        );
        std::fs::write(self.dir.join("pids"), "").unwrap();
        Ok(())
    }
}

/// The fields of an entry that must survive persistence.
fn essence(e: &CorpusEntry) -> Value {
    let h = &e.axiom_usage;
    // `discipline:` tags share this list but are recomputed on load.
    let other: Vec<_> = h
        .other
        .iter()
        .filter(|t| !t.starts_with("discipline:"))
        .collect();
    json!({
        "qualified": e.qualified, "statement": e.statement, "proof": e.proof,
        "kind": e.kind, "line": e.line, "deps": e.dependencies,
        "hazards": [h.postulate, h.believe_me, h.assert_total, h.admitted, h.sorry, h.trustme],
        "other_hazards": other,
    })
}

fn same_health(whose: &str, status: &Value, want: &Tallies) -> Check {
    let got: Tallies = status["prover_health"]
        .as_object()
        .into_iter()
        .flatten()
        .map(|(k, v)| {
            let n = |f: &str| v[f].as_u64().unwrap_or(u64::MAX);
            (
                k.clone(),
                Tally {
                    invocations: n("total_invocations"),
                    failures: n("total_failures"),
                    streak: n("consecutive_failures") as usize,
                    down: v["is_available"] == json!(false),
                },
            )
        })
        .collect();
    ensure!(
        Aspect::Health,
        got == *want,
        "{whose} health is {got:?}, the walk dispatched {want:?}"
    );
    Ok(())
}

/// True when `pid` is a scripted solver still in its hang.
fn hanging(pid: &str) -> bool {
    std::fs::read(format!("/proc/{pid}/cmdline"))
        .is_ok_and(|c| String::from_utf8_lossy(&c).contains(HANG))
}

fn shape(n: u8) -> Term {
    let c = |s: &str| Term::Const(s.to_string());
    match n % 4 {
        0 => c("a"),
        1 => Term::App {
            func: Box::new(c("eq")),
            args: vec![c("a"), c("b")],
        },
        2 => Term::Lambda {
            param: "x".into(),
            param_type: None,
            body: Box::new(c("a")),
        },
        _ => Term::Pi {
            param: "x".into(),
            param_type: Box::new(c("Nat")),
            body: Box::new(c("b")),
        },
    }
}

fn dispatcher(dir: &Path, policy: u8) -> ProverDispatcher {
    ProverDispatcher::with_config(DispatchConfig {
        cross_check: true,
        timeout: LIMIT_SECS,
        arbitration_policy: match policy {
            0 => ArbitrationPolicy::Portfolio,
            1 => ArbitrationPolicy::Bayesian { prior_p_true: 0.5 },
            _ => ArbitrationPolicy::DempsterShafer,
        },
        ..DispatchConfig::default()
    })
    .with_integrity_checker(
        IntegrityChecker::from_manifest_file(&dir.join("manifest.toml")).unwrap(),
    )
}

fn ranker(url: &str) -> GnnGuidedSearch {
    GnnGuidedSearch::with_config(GuidedSearchConfig {
        gnn_config: GnnConfig {
            api_url: url.to_string(),
            ..GnnConfig::default()
        },
        ..GuidedSearchConfig::default()
    })
    .unwrap()
}

/// A stand-in for the Julia model server, whose behaviour the walk switches.
async fn spawn_model_server(model: Arc<Mutex<Model>>) -> String {
    use axum::{http::StatusCode, routing, Json, Router};
    let m2 = model.clone();
    let app = Router::new()
        .route(
            "/gnn/health",
            routing::get(move || async move {
                let loaded = *model.lock().unwrap() != Model::NotLoaded;
                Json(json!({"status": "ok", "gnn_model_loaded": loaded}))
            }),
        )
        .route(
            "/gnn/rank",
            routing::post(move || async move {
                let (names, scores) = match *m2.lock().unwrap() {
                    Model::Good => (json!(["base1", "base0"]), json!([0.9, 0.4])),
                    Model::Lying => (
                        json!(["invented", "base2", "base3"]),
                        json!([1.0, 42.0, -7.5]),
                    ),
                    _ => return Err(StatusCode::INTERNAL_SERVER_ERROR),
                };
                Ok(Json(json!({
                    "success": true, "premise_names": names, "scores": scores
                })))
            }),
        );
    let l = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let url = format!("http://{}", l.local_addr().unwrap());
    tokio::spawn(async move { axum::serve(l, app).await.unwrap() });
    url
}

async fn start_server(dir: &Path, http: &reqwest::Client) -> (tokio::process::Child, String) {
    for _ in 0..5 {
        let probe = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let port = probe.local_addr().unwrap().port();
        drop(probe);
        let mut child = tokio::process::Command::new(env!("CARGO_BIN_EXE_echidna"))
            .args(["server", "--host", "127.0.0.1", "--port", &port.to_string()])
            .env("ECHIDNA_SOLVER_MANIFEST", dir.join("manifest.toml"))
            .env("ECHIDNA_ML_API_URL", "http://127.0.0.1:1")
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .kill_on_drop(true)
            .spawn()
            .unwrap();
        let base = format!("http://127.0.0.1:{port}");
        for _ in 0..400 {
            if child.try_wait().unwrap().is_some() {
                break; // the port was taken between the probe and the bind
            }
            let up = http.get(format!("{base}/api/health")).send().await;
            if up.is_ok_and(|r| r.status().is_success()) {
                return (child, base);
            }
            tokio::time::sleep(Duration::from_millis(25)).await;
        }
        let _ = child.kill().await;
    }
    panic!("echidna server never became ready");
}

// ─── running a route in its own process ─────────────────────────────────────

#[derive(Debug, Default, Serialize, Deserialize)]
struct RouteReport {
    /// Kinds of the steps that applied, in order.
    ran: Vec<String>,
    /// Steps that did not apply in the state they met.
    inapplicable: usize,
    /// `prover:binary/mode` for every solver a step asked for under a fault.
    /// (A cross-check may leave out one that health already marked down.)
    faults: BTreeMap<String, usize>,
    /// Aspects exercised, per applied step.
    exercised: Vec<Vec<Aspect>>,
    violation: Option<Violation>,
    millis: u64,
}

/// Not a test of its own: the body of the child process. With no route in the
/// environment there is nothing to run, and it returns.
#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn zigzag_worker() {
    let Ok(dir) = std::env::var("ZIGZAG_WORKER_DIR") else {
        return;
    };
    let dir = PathBuf::from(dir);
    let steps: Vec<Step> =
        serde_json::from_slice(&std::fs::read(dir.join("route.json")).unwrap()).unwrap();
    let sabotage: Option<Aspect> =
        serde_json::from_slice(&std::fs::read(dir.join("sabotage.json")).unwrap()).unwrap();

    let started = Instant::now();
    let mut world = World::new(dir.clone(), sabotage).await;
    let mut report = RouteReport::default();
    for (i, step) in steps.iter().enumerate() {
        let before = world.solvers.clone();
        if world.sabotaged(Aspect::Health) && step.kind() == "Dispatch" {
            // A dispatch counted twice.
            let zero = echidna::provers::outcome::ProverOutcome::Proved { elapsed_ms: 0 };
            world
                .dispatcher
                .record_prover_result(ProverKind::Z3, &zero, 0)
                .unwrap();
        }
        if world.sabotaged(Aspect::Process) && step.kind() == "Dispatch" {
            // A solver nobody waits for.
            sh(&format!(
                "sleep {HANG} >/dev/null 2>&1 & echo $! >> '{}/pids'",
                dir.display()
            ));
        }
        let clock = Instant::now();
        let mut verdict = world.act(step).await;
        // A dispatch makes at most two solver calls per prover (Z3 probes the
        // premises first), over at most three provers.
        let limit = Duration::from_secs(LIMIT_SECS * 6 + 6);
        let single = matches!(step, Step::Dispatch(..) | Step::AxiomDispatch(_));
        let limit = if single {
            Duration::from_secs(LIMIT_SECS * 2 + 3)
        } else {
            limit
        };
        if clock.elapsed() > limit {
            verdict = Err((
                Aspect::Process,
                format!(
                    "took {:?} under a {LIMIT_SECS} s solver limit",
                    clock.elapsed()
                ),
            ));
        }
        let applied = match verdict {
            Ok(applied) => world.check_all().await.map(|()| applied),
            Err(v) => Err(v),
        };
        if !matches!(applied, Ok(false)) {
            report.ran.push(step.kind().to_string());
            report.exercised.push(step.exercises());
            for p in targets(step) {
                let (b, m) = before[&p];
                let left_out = matches!(m, Mode::Hang | Mode::SwapSelf);
                if left_out && step.kind() == "DispatchMany" {
                    continue;
                }
                if (b, m) != (Binary::Pinned, Mode::Honest) {
                    let key = format!("{p:?}:{b:?}/{m:?} in {}", step.kind());
                    *report.faults.entry(key).or_default() += 1;
                }
            }
        } else {
            report.inapplicable += 1;
        }
        if let Err((aspect, detail)) = applied {
            report.violation = Some(Violation {
                aspect,
                step: i,
                action: format!("{step:?}"),
                detail,
            });
            break;
        }
    }
    world.server.kill().await.unwrap();
    report.millis = started.elapsed().as_millis() as u64;
    std::fs::write(
        dir.join("report.json"),
        serde_json::to_vec(&report).unwrap(),
    )
    .unwrap();
}

fn targets(step: &Step) -> Vec<P> {
    match step {
        Step::Dispatch(p, _) | Step::HttpProve(p, _) | Step::HttpVerify(p, _) => vec![*p],
        Step::CrossCheck(p, o, ..) => {
            let mut v = vec![*p];
            v.extend(o);
            v.sort();
            v.dedup();
            v
        },
        Step::AxiomDispatch(_) => vec![P::Idris2],
        Step::DispatchMany(ps, _) => {
            let mut v = ps.clone();
            v.sort();
            v.dedup();
            v
        },
        Step::HttpRawMany(_) => vec![P::Z3],
        _ => vec![],
    }
}

fn run_route(steps: &[Step], sabotage: Option<Aspect>) -> RouteReport {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().canonicalize().unwrap();
    for d in ["bin", "tools", "tmp"] {
        std::fs::create_dir(dir.join(d)).unwrap();
    }
    // The child's whole PATH: the scripted solvers and what they call. A
    // prover installed on this machine cannot be reached.
    for tool in ["awk", "cat", "chmod", "cp", "mv", "sleep", "which"] {
        let real = which::which(tool).unwrap_or_else(|_| panic!("{tool} is not installed"));
        std::os::unix::fs::symlink(real, dir.join("tools").join(tool)).unwrap();
    }
    std::fs::write(dir.join("route.json"), serde_json::to_vec(steps).unwrap()).unwrap();
    std::fs::write(
        dir.join("sabotage.json"),
        serde_json::to_vec(&sabotage).unwrap(),
    )
    .unwrap();
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "zigzag_worker", "--nocapture"])
        .env("ZIGZAG_WORKER_DIR", &dir)
        .env("PATH", format!("{d}/bin:{d}/tools", d = dir.display()))
        .env("TMPDIR", dir.join("tmp"))
        .output()
        .unwrap();
    match std::fs::read(dir.join("report.json")) {
        Ok(bytes) => serde_json::from_slice(&bytes).unwrap(),
        Err(_) => panic!(
            "worker died without a report:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ),
    }
}

/// Run `f` over `items` a few at a time: each worker runs its own server.
fn in_parallel<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let out: Mutex<Vec<(usize, R)>> = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..3 {
            s.spawn(|| loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(item) = items.get(i) else { break };
                let r = f(item);
                out.lock().unwrap().push((i, r));
            });
        }
    });
    let mut v = out.into_inner().unwrap();
    v.sort_by_key(|x| x.0);
    v.into_iter().map(|x| x.1).collect()
}

/// Shrink a failing route: cut it at the violation, then drop every step the
/// failure does not need, keeping the violated aspect fixed. Each try is a
/// real run, so the result is a route that really fails.
fn shrink(seed: u64, aspect: Aspect) -> (Vec<Step>, Violation) {
    let same = |steps: &[Step]| {
        run_route(steps, None)
            .violation
            .filter(|v| v.aspect == aspect)
    };
    let mut best = route(seed);
    let mut why = same(&best).expect("the failure must replay from its seed");
    best.truncate(why.step + 1);
    let mut i = best.len().saturating_sub(1);
    while i > 0 {
        i -= 1;
        let mut shorter = best.clone();
        shorter.remove(i);
        if let Some(v) = same(&shorter) {
            best = shorter;
            why = v;
        }
    }
    (best, why)
}

fn env(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}

fn pair(a: Aspect, b: Aspect) -> String {
    let (a, b) = if a <= b { (a, b) } else { (b, a) };
    format!("{a:?} x {b:?}")
}

fn all_pairs() -> BTreeSet<String> {
    let mut s = BTreeSet::new();
    for (i, a) in ASPECTS.iter().enumerate() {
        for b in &ASPECTS[i + 1..] {
            s.insert(pair(*a, *b));
        }
    }
    s
}

/// The walk itself.
#[test]
fn zigzag_random_walks_hold_every_invariant() {
    let first = env("ZIGZAG_SEED", 1);
    let seeds: Vec<u64> = (first..first + env("ZIGZAG_ROUTES", 12)).collect();
    let reports = in_parallel(&seeds, |s| run_route(&route(*s), None));

    let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
    let mut edges: BTreeSet<(String, String)> = BTreeSet::new();
    let mut aspects: BTreeMap<String, usize> = BTreeMap::new();
    let (mut joint, mut adjacent) = (BTreeSet::new(), BTreeSet::new());
    let mut faults: BTreeMap<String, usize> = BTreeMap::new();
    let (mut steps, mut inapplicable) = (0, 0);
    for r in &reports {
        steps += r.ran.len();
        inapplicable += r.inapplicable;
        for k in &r.ran {
            *kinds.entry(k.clone()).or_default() += 1;
        }
        for w in r.ran.windows(2) {
            edges.insert((w[0].clone(), w[1].clone()));
        }
        for a in r.exercised.iter().flatten() {
            *aspects.entry(format!("{a:?}")).or_default() += 1;
        }
        for x in &r.exercised {
            for (i, a) in x.iter().enumerate() {
                for b in &x[i + 1..] {
                    joint.insert(pair(*a, *b));
                }
            }
        }
        for w in r.exercised.windows(2) {
            for a in &w[0] {
                for b in w[1].iter().filter(|b| *b != a) {
                    adjacent.insert(pair(*a, *b));
                }
            }
        }
        for (k, n) in &r.faults {
            *faults.entry(k.clone()).or_default() += n;
        }
    }
    let all = all_pairs();
    let missing = |s: &BTreeSet<String>| all.difference(s).cloned().collect::<Vec<_>>();
    let untested_edges: Vec<String> = KINDS
        .iter()
        .flat_map(|a| KINDS.iter().map(move |b| (a.to_string(), b.to_string())))
        .filter(|e| !edges.contains(e))
        .map(|(a, b)| format!("{a} -> {b}"))
        .collect();
    let failures: Vec<Value> = seeds
        .iter()
        .zip(&reports)
        .filter_map(|(s, r)| {
            r.violation
                .as_ref()
                .map(|v| json!({"seed": s, "violation": v}))
        })
        .collect();
    let report = json!({
        "seeds": seeds,
        "steps_run": steps,
        "steps_inapplicable": inapplicable,
        "aspects": {"declared": ASPECTS, "exercised_by_steps": aspects},
        "transitions": {
            "declared": KINDS.len(), "covered": kinds.len(), "times_run": kinds,
            "ordered_pairs_declared": KINDS.len() * KINDS.len(),
            "ordered_pairs_covered": edges.len(),
            "ordered_pairs_untested": untested_edges,
        },
        "aspect_pairs": {
            "declared": all.len(),
            "joint_covered": joint.len(), "joint_untested": missing(&joint),
            "adjacent_covered": adjacent.len(), "adjacent_untested": missing(&adjacent),
        },
        "faults_met": faults,
        "violations": failures,
    });
    if let Ok(path) = std::env::var("ZIGZAG_REPORT") {
        // JCS plus one LF (JSON-POLICY).
        let mut s = serde_json_canonicalizer::to_string(&report).unwrap();
        s.push('\n');
        std::fs::write(path, s).unwrap();
    }
    eprintln!("{}", serde_json::to_string_pretty(&report).unwrap());

    if let Some((seed, v)) = seeds
        .iter()
        .zip(&reports)
        .find_map(|(s, r)| r.violation.as_ref().map(|v| (*s, v)))
    {
        let (steps, why) = shrink(seed, v.aspect);
        panic!(
            "seed {seed} breaks {:?} at step {}: {}\n\nshrunk to {} steps: {}\nwhere: {}",
            v.aspect,
            v.step,
            v.detail,
            steps.len(),
            serde_json::to_string(&steps).unwrap(),
            why.detail
        );
    }
}

/// Negative controls: break each aspect once, on purpose, and require the
/// harness to blame that aspect. A control nobody catches fails this test.
#[test]
fn zigzag_negative_controls_are_all_caught() {
    let caught = in_parallel(&ASPECTS, |a| {
        (1..=12u64).find_map(|seed| {
            run_route(&route(seed), Some(*a))
                .violation
                .map(|v| (seed, v))
        })
    });
    let mut missed = Vec::new();
    for (a, c) in ASPECTS.iter().zip(caught) {
        match c {
            Some((seed, v)) if v.aspect == *a => {
                eprintln!(
                    "control {a:?}: caught, seed {seed} step {}: {}",
                    v.step, v.detail
                );
            },
            other => missed.push(format!("{a:?}: {other:?}")),
        }
    }
    assert!(missed.is_empty(), "controls not caught: {missed:#?}");
}

#[derive(Deserialize)]
struct Regression {
    name: String,
    /// Where the walk first met it: the seed of the unshrunk route.
    seed: u64,
    aspect: Aspect,
    route: Vec<Step>,
}

/// Shrunk counterexamples of defects the walk found, one per defect. Each
/// failed, blaming `aspect`, on the revision named in the receipt.
#[test]
fn zigzag_regressions_stay_fixed() {
    let cases: Vec<Regression> =
        serde_json::from_str(include_str!("fixtures/zigzag/regressions.json")).unwrap();
    assert!(!cases.is_empty());
    let got = in_parallel(&cases, |c| run_route(&c.route, None).violation);
    let mut back = Vec::new();
    for (c, v) in cases.iter().zip(got) {
        if let Some(v) = v {
            let blame = if v.aspect == c.aspect {
                "same"
            } else {
                "other"
            };
            back.push(format!(
                "{} (seed {}, {:?}, {blame} aspect): {}",
                c.name, c.seed, v.aspect, v.detail
            ));
        }
    }
    assert!(
        back.is_empty(),
        "{} of {} are back: {back:#?}",
        back.len(),
        cases.len()
    );
}

/// OPEN DEFECT, pinned so that a change to it is noticed: Z3 and CVC5 read
/// the same SMT-LIB text in opposite senses. For `(assert F)`, Z3's `check`
/// answers "is F valid?" while CVC5 (and dReal) answer "is F
/// unsatisfiable?". So a Z3 + CVC5 cross-check of one text cannot agree on a
/// proof: a valid F and an unsatisfiable F both end in disagreement. Which
/// reading is right is the owner's ruling. When it is made, this test fails
/// and `expected_outcome` changes with it.
#[tokio::test]
async fn open_defect_smt_backends_read_the_same_text_oppositely() {
    let tmp = tempfile::tempdir().unwrap();
    std::fs::create_dir(tmp.path().join("bin")).unwrap();
    let (p, not_p) = (Expr::Var(0), Expr::Not(Box::new(Expr::Var(0))));
    let valid = Problem(vec![Expr::Or(Box::new(p.clone()), Box::new(not_p.clone()))]);
    let absurd = Problem(vec![Expr::And(Box::new(p), Box::new(not_p))]);
    install_solvers(tmp.path());
    let d = dispatcher(tmp.path(), 0);
    for (f, z3, cvc5) in [(valid, PROVED, NO_PROOF), (absurd, NO_PROOF, PROVED)] {
        let text = f.text();
        let a = d.verify_proof(ProverKind::Z3, &text).await.unwrap();
        let b = d.verify_proof(ProverKind::CVC5, &text).await.unwrap();
        assert_eq!(a.outcome.status_str(), z3, "{text}");
        assert_eq!(b.outcome.status_str(), cvc5, "{text}");
        let both = d
            .verify_proof_cross_checked(ProverKind::Z3, &text, &[ProverKind::CVC5])
            .await
            .unwrap();
        assert!(!both.verified && both.needs_review, "{both:?}");
    }
}

/// Same seed, same route; different seeds, different routes.
#[test]
fn zigzag_routes_replay_from_their_seed() {
    assert_eq!(route(7), route(7));
    assert_ne!(route(7), route(8));
}
