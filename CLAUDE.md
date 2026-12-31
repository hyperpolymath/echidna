# CLAUDE.md

Guidelines and context for working with Claude Code on the ECHIDNA project.

## Project Overview

**ECHIDNA** (Extensible Cognitive Hybrid Intelligence for Deductive Neural Assistance) is a trust-hardened neurosymbolic theorem-proving platform with a polyglot backend surface and a comprehensive verification pipeline.

- **Repository**: https://github.com/hyperpolymath/echidna
- **Version + release history**: [`CHANGELOG.adoc`](CHANGELOG.adoc) (single source of truth; do not duplicate version strings elsewhere)
- **License**: MPL-2.0 (code, `.machine_readable/` specification surface,
  manifests, OCI labels, `echidna-playground/`), CC-BY-SA-4.0 (docs).
  Re-ruled 2026-10-01 (D262) from the 2026-08 AGPL split. See [`NOTICE`](NOTICE)
- **Architecture overview**: [`docs/ARCHITECTURE.adoc`](docs/ARCHITECTURE.adoc)
- **Canonical prover count + tier table**: [`docs/PROVER_COUNT.adoc`](docs/PROVER_COUNT.adoc)
- **Known debt (licence, docs, code)**: [`docs/DEBT.adoc`](docs/DEBT.adoc)
- **Environment variables**: [`docs/ENV-VARS.adoc`](docs/ENV-VARS.adoc)
- **RSR / CCCP compliance statement**: [`RSR_COMPLIANCE.adoc`](RSR_COMPLIANCE.adoc)
- **Proof and verification policy (normative)**: `3-practice/PROOF-POLICY.adoc`
  in [hyperpolymath/standards](https://github.com/hyperpolymath/standards) —
  which prover carries which obligation (Rust→Creusot with Pearlite, and Verus (§1.2); Ada→SPARK,
  APIs/ABIs→Idris 2, theory→Agda rechecked in Rocq and Lean), and the closed
  status vocabulary (`proven`, `proven-with-postulates`, `tested-only`,
  `argued`, `open`). A change to the mapping is an owner ruling and requires
  this pointer to move in the same change.
- **This repo's proof-status ledger**: [`docs/PROOF-STATUS.adoc`](docs/PROOF-STATUS.adoc)
- **Receipts for README claims**: [`EXPLAINME.adoc`](EXPLAINME.adoc)
- **Contributor guide**: [`.github/CONTRIBUTING.md`](.github/CONTRIBUTING.md)

## Repository Structure

```
echidna/
├── src/
│   ├── rust/               # Rust core + ProverKind enum + ProverFactory
│   │   ├── provers/        # Per-backend ProverBackend impls (see docs/PROVER_COUNT.adoc for the tier table)
│   │   ├── verification/   # Trust pipeline (portfolio, certificates, axioms, confidence, mutation, pareto, statistics)
│   │   ├── integrity/      # Solver binary integrity (SHAKE3-512, BLAKE3)
│   │   ├── exchange/       # Cross-prover proof exchange (OpenTheory, Dedukti)
│   │   ├── dispatch.rs     # Full trust-hardening dispatch pipeline
│   │   ├── agent/          # Agentic proof search (actor model)
│   │   ├── gnn/            # GNN integration (graph construction, embeddings, client, guided search)
│   │   ├── neural.rs       # Neural premise selection (text-based, complements GNN)
│   │   ├── aspect.rs       # Aspect tagging
│   │   ├── core.rs         # Core types (Term, ProofState, Tactic, Goal)
│   │   ├── parsers/        # Proof file parsers
│   │   ├── ffi/            # Foreign function interface
│   │   ├── server.rs       # HTTP API server
│   │   ├── repl.rs         # Interactive REPL
│   │   ├── main.rs         # CLI entry point
│   │   └── lib.rs          # Library root
│   ├── interfaces/         # API interfaces (workspace members)
│   │   ├── graphql/        # GraphQL (async-graphql, port 8082)
│   │   ├── grpc/           # gRPC (tonic, port 50051)
│   │   └── rest/           # REST (axum + OpenAPI, port 8000)
│   ├── abi/                # Idris2 formal ABI (EchidnaABI.TacticRecord, …)
│   ├── chapel/             # Optional parallel proof dispatch (--features chapel)
│   ├── julia/              # Julia ML components
│   ├── ui/                 # AffineScript-TEA UI (tea/) + static shell (public/)
│   └── zig_ffi/, ffi/zig/  # Zig FFI bridge (C-ABI surface for backends)
├── .machine_readable/      # A2ML metadata, contractiles (MUST/ADJUST/TRUST/INTENT)
├── .github/workflows/      # CI/CD workflows
├── .containerization/      # Per-prover image tree (Containerfile.wave3)
├── Cargo.toml              # Rust workspace root
├── Justfile                # Primary build system (RSR-H14)
└── Containerfile           # Podman container (RSR-H15; do not use Dockerfile)
```

## Working with Claude Code

### General Guidelines

1. **Code Quality**: Maintain high code quality standards with proper error handling, tests, and documentation
2. **Git Workflow**: Follow conventional commit messages and keep commits atomic
3. **Security**: Be vigilant about security vulnerabilities
4. **Dependencies**: Document all dependencies and their purposes

### Commit Message Format

Follow conventional commit format:
- `feat:` - New features
- `fix:` - Bug fixes
- `docs:` - Documentation changes
- `refactor:` - Code refactoring
- `test:` - Adding or updating tests
- `chore:` - Maintenance tasks

## Project-Specific Context

### Tech Stack

- **Rust**: Core logic, prover backends, trust pipeline, CLI, REPL, API servers
- **Julia**: ML inference (tactic prediction, premise selection)
- **Idris2**: Formal ABI specifications + totality proofs (`src/abi/`); zero `believe_me`, zero postulates, zero admits, enforced by `idris2-abi-ci.yml`
- **Zig**: C-ABI FFI bridge (`ffi/zig/`, `src/zig_ffi/`)
- **Chapel**: Optional parallel proof dispatch (`--features chapel`)
- **AffineScript + Bun**: the UI (`just serve-ui` uses Bun; Deno is retired). ReScript was removed 2026-08 (banned language); the AffineScript-TEA compile pipeline is not wired yet — `just build-ui` fails deliberately rather than pretending (issues #117, #266)

### Prover Support

Backend tiers, member lists, and the canonical answer to "how many provers?" all live in [`docs/PROVER_COUNT.adoc`](docs/PROVER_COUNT.adoc). The Tier-1 _core_ set is exposed by default through `GET /api/provers`; the rest are reachable via `ProverKind` and the dispatch pipeline. Do not duplicate counts in this file — they drift.

### Trust & Safety Pipeline

The trust-hardening pipeline applies the following checks before any proof result leaves the dispatcher:

1. Solver binary integrity verification (SHAKE3-512 + BLAKE3)
2. SMT portfolio solving / cross-checking
3. Proof certificate checking (Alethe, DRAT/LRAT, TSTP, Lean4 kernel, Coq kernel)
4. Axiom usage tracking (4 danger levels: Safe, Noted, Warning, Reject)
5. Solver sandboxing (bubblewrap; `--sandbox none` or `ECHIDNA_SANDBOX=none` turns it off for development)
6. 5-level trust hierarchy for confidence scoring
7. Mutation testing for specifications
8. Prover dispatch pipeline
9. Cross-prover proof exchange (OpenTheory, Dedukti)
10. Pareto frontier computation for multi-objective proof search
11. Statistical confidence tracking with Bayesian timeout estimation

### Key Components

- `src/rust/provers/mod.rs`: `ProverBackend` trait, `ProverKind` enum, `ProverFactory`
- `src/rust/dispatch.rs`: Full trust-hardening dispatch pipeline
- `src/rust/verification/`: Portfolio, certificates, axiom tracker, confidence, mutation, pareto, statistics
- `src/rust/integrity/`: Solver binary integrity (SHAKE3-512, BLAKE3)
- `src/rust/provers/sandbox.rs`: the one `Command` that provers are started with, confined by bubblewrap unless someone opts out
- `src/rust/exchange/`: OpenTheory, Dedukti proof exchange
- `src/rust/core.rs`: Core types (Term, ProofState, Tactic, Goal, Context, Theorem)
- `src/rust/gnn/`: GNN integration (graph construction, embeddings, inference client, guided search)
- `src/rust/agent/`: Agentic proof search (actor model)
- `src/abi/EchidnaABI/`: Idris2 ABI specifications + totality proofs (TacticRecord, AxiomTracker, Gnn, Provers, CapnSchemas)

### Current Status

The authoritative status surface is [`CHANGELOG.adoc`](CHANGELOG.adoc) (released versions) plus the git log + open issues (in-flight work). Do not duplicate version-keyed status here — it drifts.

Shape, by area:

- **Trust pipeline**: solver integrity, certificate checking, axiom tracking, sandboxing, mutation testing, Pareto ranking, Bayesian confidence — wired into `dispatch.rs`.
- **Idris2 ABI**: `EchidnaABI.TacticRecord` (fixed-point confidence, total-order proofs, in-range round-trip lemmas) + sibling modules; type-checked on every push by `idris2-abi-ci.yml`.
- **GNN integration**: graph construction (7 node kinds, 8 edge kinds), 32-dim local term embeddings, GNN inference client, hybrid GNN + symbolic scoring, Julia `/gnn/rank` with cosine fallback.
- **Corpus identity**: `src/rust/corpus/canonical.rs` hashes a declaration's canonical type shape (`dk-shape-v1`) so the same theorem matches across provers without a synonym table — tier 1 keeps binders and sorts, tier 2 (`skeleton`) erases them for Isabelle/Why3. The Vector octad defaults to a 256-dim structural n-gram embedder (`echidna-corpus-structural-v2`); the 32-dim `HashEmbedder` is legacy/GNN-parity only. See `docs/CORPUS.adoc`.
- **Chapel parallel layer (`--features chapel`)**: `ChapelParallelSearch` invoked by `dispatch.rs::verify_proof_parallel`; per-prover cwd/filename hooks in `tryProver`; L2.3 cancel-token preemption shipped; `parallelProofSearchSpeculative` (first-success-wins atomic-CAS) alongside best-of `parallelProofSearch`; `meta-checker/src/Echidna/ParallelSoundness.agda` (theory, PROOF-STATUS R13, inside the pinned `agda-meta-checker` gate) models the speculative CAS + cancel-token protocol over every interleaving and proves the winner is stable, really succeeded and is the first successful prover to reach the CAS, that preempted losers are inert and that a success always yields a winner (zero postulate / admit / believe_me; assumes sequentially consistent atomics). L2.4+ (mutation parallelism, multi-locale, numeric hot paths, bench) gated on L1 Cap'n Proto and (for L2.5) a cluster runtime — see [`docs/handover/TODO.adoc`](docs/handover/TODO.adoc).
- **Wave-3 container infrastructure**: per-prover images in `.containerization/Containerfile.wave3`; weekly cron in `container-ci.yml` runs stub-sentinel detection across all 8 Tier-3 cells.
- **Julia ML layer**: logistic-regression tactic prediction shipped; Flux.jl scaffolds for GNN/Transformer training present but not yet trained on real data — corpus ready under `training_data/`.
- **Migrations in flight**: AffineScript → AffineScript-TEA (UI); npm → Bun (`echidna-playground`); CI workflow consolidation under the governance ruleset.

## Useful Commands

```bash
# Build System (Justfile is PRIMARY — RSR-H14)
just build              # Build the project
just test               # Run tests
just check              # Roll-up: fmt-check + lint + test
just lint               # REUSE + rustfmt + clippy
just pre-commit         # fmt-check + lint + test (use in git hooks)
just doctor             # Verify toolchain
just heal               # Offer to install missing tools
just tour               # Codebase tour
just help-me            # Onboarding subset of recipes
just --list             # Every recipe in the Justfile

# Cargo
cargo build             # Build Rust code
cargo test              # Run all tests
cargo test --lib        # Unit tests only
cargo test --tests      # Integration suites
cargo bench             # Criterion benchmarks
cargo clippy            # Rust lints
cargo fmt --check       # Format check

# CLI entry points (clap-routed in src/rust/main.rs)
cargo run -- interactive          # Launch interactive REPL
cargo run -- server --cors        # Launch HTTP API server (port 8081)
cargo run -- list-provers         # List ProverKind variants on this build
cargo run -- info <PROVER>        # Show backend metadata
cargo run -- prove <file>         # Prove a theorem from file
cargo run -- verify <file>        # Verify an existing proof
cargo run -- search <pattern>     # Search theorem libraries
cargo run -- diagnostics          # Interactive diagnostics REPL

# Idris2 ABI
idris2 --build src/abi/echidnaabi.ipkg   # Type-check the ABI package

# Container Management (Podman, not Docker — RSR-H15)
podman build -f Containerfile .          # Minimal image
podman run --security-opt 'unmask=/proc/*' echidna  # Run minimal image; the option is for the sandbox
# Per-prover images live under .containerization/Containerfile.wave3
```

## Governance gates

CI enforces estate-wide governance through reusable workflows pinned
in `.github/workflows/`:

- **R5a** (echidna-local, post-#174): doc canonical-reference drift
  for prover counts; canonical refs live under
  `.github/canonical-references/`.
- **R5b** (estate-wide, consumed via standards SHA pin per #172):
  `Version: x.y.z` strings in docs are scanned for drift against
  `Cargo.toml`. **`CHANGELOG.adoc` and `Cargo.toml` are exempt;
  everything else is not.** Keep this file (and any new doc) prose
  count-free and version-free unless the number is sourced
  authoritatively elsewhere.
- **MVP smoke** (#167): just-pinned smoke harness on every PR;
  reports missing prover binaries non-fatally.
- **Idris2 ABI type-check**: `idris2-abi-ci.yml` enforces zero
  `believe_me` / `assert_total` / `postulate` in `src/abi/`.
- **Chapel CI**: `chapel-ci.yml` builds the static lib + Zig FFI
  strict on every PR.
- **Container CI**: `container-ci.yml` weekly cron builds each
  Tier-3 cell with stub-sentinel detection.

## Critical Constraints

- **No Python** outside `salt/` (RSR-H4) — Julia for ML, Rust for systems, AffineScript/AffineScript for UI.
- **RSR / CCCP compliance** — see [`RSR_COMPLIANCE.adoc`](RSR_COMPLIANCE.adoc) for the full hard-rule list and out-of-template adaptations.
- **Justfile primary** (RSR-H14) — Just is the build entry point; no Make.
- **Podman not Docker** (RSR-H15) — always Podman; `Containerfile` (not `Dockerfile`); `.containerization/Containerfile.wave3` for per-prover images.
- **License**: re-ruled 2026-10-01 (D262), superseding the 2026-08 AGPL
  split — **code and the machine-readable specification surface**
  (`.machine_readable/`, package/container manifests, OCI image labels)
  MPL-2.0, matching `LICENSE` and `Cargo.toml`; **documentation**
  CC-BY-SA-4.0; **`echidna-playground/`** MPL-2.0 (Coq-Jr contributions,
  never relicensed). Never AGPL. Per-file SPDX headers are authoritative.
  When adding a file, use MPL-2.0 for code/config and CC-BY-SA-4.0 for
  prose — do not copy a header from elsewhere (a few `.a2ml` files still
  carry a stale AGPL header until their `.deed` conversion). See
  [`NOTICE`](NOTICE).
- **Author**: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>.

---

**Maintained by**: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>.
This file is kept count-free and date-free in prose; CHANGELOG.adoc and the git log carry the live timeline.
