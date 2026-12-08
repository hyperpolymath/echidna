// SPDX-License-Identifier: MPL-2.0

//! Solver binary integrity verification using SHAKE3-512 and BLAKE3
//!
//! Verifies a solver binary against its SHAKE3-512 (FIPS 202) manifest hash
//! before dispatch runs it. A BLAKE3 hash is recorded in the report alongside;
//! nothing gates on it.

use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use tiny_keccak::Xof;
use tokio::sync::RwLock;
use tracing::{error, info, warn};

/// Status of a solver's integrity check
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum IntegrityStatus {
    /// Binary matches the manifest hash
    Verified,
    /// Binary hash does not match the manifest
    Tampered,
    /// Binary was not found at any expected path
    Missing,
    /// Hash in manifest is a placeholder (first run)
    Uninitialized,
    /// Integrity check has not been performed yet
    Unchecked,
}

/// A single solver entry in the manifest
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SolverManifestEntry {
    /// Solver version
    pub version: String,
    /// SHAKE3-512 pin (hex-encoded): of the binary alone when
    /// `components` is empty, otherwise of the binary and every component
    /// together (`IntegrityChecker::compute_pin_hash`).
    pub shake3_512: String,
    /// Primary path to the solver binary
    pub path: String,
    /// Fallback paths if primary path is not found
    #[serde(default)]
    pub fallback_paths: Vec<String>,
    /// Further files the binary loads to run the proof, hashed into the pin
    /// with it: a launcher's core image, a helper the backend runs beside
    /// the binary. An absolute (or `~`) path is used as written; a relative
    /// one is resolved in the directory of the binary that was found, as
    /// the Lean backend finds `lake` and the Mizar backend `verifier`.
    /// A listed component that is absent fails the check.
    #[serde(default)]
    pub components: Vec<String>,
}

/// Solver manifest containing known-good hashes
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SolverManifest {
    /// Map of solver name to manifest entry
    pub solvers: HashMap<String, SolverManifestEntry>,
}

/// Report for a single solver's integrity check
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SolverIntegrityReport {
    /// Solver name
    pub name: String,
    /// Integrity status
    pub status: IntegrityStatus,
    /// Actual path used (if found)
    pub actual_path: Option<PathBuf>,
    /// Computed SHAKE3-512 hash (if binary was found)
    pub computed_shake3_512: Option<String>,
    /// Computed BLAKE3 hash, recorded for audit. The gate uses SHAKE3-512 only.
    pub computed_blake3: Option<String>,
    /// Expected hash from manifest
    pub expected_shake3_512: Option<String>,
    /// Timestamp of last check
    #[serde(with = "time::serde::rfc3339")]
    pub last_checked: time::OffsetDateTime,
}

/// Integrity checker for solver binaries
pub struct IntegrityChecker {
    /// Solver manifest
    manifest: SolverManifest,
    /// Cached integrity reports (protected by RwLock for periodic re-checks)
    reports: Arc<RwLock<HashMap<String, SolverIntegrityReport>>>,
    /// The echidna binary the `SELF_MANIFEST_KEY` entry is checked against:
    /// the running executable unless a test sets another.
    self_exe: Option<PathBuf>,
    /// The check of the running binary, made once: the code that runs was
    /// loaded at start, so hashing its file again on each dispatch would
    /// not check anything more.
    self_reports: tokio::sync::OnceCell<Vec<SolverIntegrityReport>>,
}

impl IntegrityChecker {
    /// Create a new integrity checker from a manifest file
    pub fn from_manifest_file(path: &Path) -> Result<Self> {
        let content = super::io::bounded_read_config(path)
            .with_context(|| format!("Failed to read solver manifest: {}", path.display()))?;
        let manifest: SolverManifest =
            toml::from_str(&content).with_context(|| "Failed to parse solver manifest TOML")?;

        Ok(Self::new(manifest))
    }

    /// Create a new integrity checker from a manifest struct
    pub fn new(manifest: SolverManifest) -> Self {
        Self {
            manifest,
            reports: Arc::new(RwLock::new(HashMap::new())),
            self_exe: None,
            self_reports: tokio::sync::OnceCell::new(),
        }
    }

    /// Check the `SELF_MANIFEST_KEY` entry against `exe` instead of the
    /// running executable (for tests).
    pub fn with_self_exe(mut self, exe: PathBuf) -> Self {
        self.self_exe = Some(exe);
        self
    }

    /// The file a manifest entry is checked against. For
    /// `SELF_MANIFEST_KEY` that is the running echidna binary, whatever the
    /// entry's paths say; for a solver, the first of its paths that exists.
    fn locate(&self, name: &str, entry: &SolverManifestEntry) -> Option<PathBuf> {
        if name == SELF_MANIFEST_KEY {
            return self
                .self_exe
                .clone()
                .or_else(|| std::env::current_exe().ok());
        }
        Self::find_solver_binary(entry)
    }

    /// Compute SHAKE3-512 hash of a file (64-byte output, hex-encoded)
    pub fn compute_shake3_512(path: &Path) -> Result<String> {
        Ok(hex_encode(&shake3_512_bytes(path)?))
    }

    /// The pin of a binary and its components.
    ///
    /// With no components this is `compute_shake3_512(exe)`, so a manifest
    /// pinned before components existed stays valid. Otherwise it is the
    /// SHAKE3-512 of the tag `PIN_TAG_V2`, the number of files as a
    /// little-endian `u64`, then the 64-byte SHAKE3-512 of the binary and of
    /// each component in order. The digests have a fixed length, so the
    /// encoding is unambiguous, and the tag keeps it apart from the hash of
    /// any one file. A change to any listed file, or to their order,
    /// changes the pin.
    pub fn compute_pin_hash(exe: &Path, components: &[PathBuf]) -> Result<String> {
        use tiny_keccak::{Hasher, Shake};

        if components.is_empty() {
            return Self::compute_shake3_512(exe);
        }
        let mut hasher = Shake::v256();
        hasher.update(PIN_TAG_V2);
        hasher.update(&(1 + components.len() as u64).to_le_bytes());
        for file in std::iter::once(exe).chain(components.iter().map(PathBuf::as_path)) {
            hasher.update(&shake3_512_bytes(file)?);
        }
        let mut output = [0u8; 64];
        hasher.squeeze(&mut output);
        Ok(hex_encode(&output))
    }

    /// The component paths of `entry` for the binary found at `exe`, or the
    /// first listed component that does not exist.
    fn resolve_components(
        exe: &Path,
        entry: &SolverManifestEntry,
    ) -> std::result::Result<Vec<PathBuf>, PathBuf> {
        let dir = exe.parent().unwrap_or_else(|| Path::new(""));
        entry
            .components
            .iter()
            .map(|c| {
                let p = expand_tilde(c);
                let p = if p.is_absolute() { p } else { dir.join(p) };
                if p.exists() {
                    Ok(p)
                } else {
                    Err(p)
                }
            })
            .collect()
    }

    /// Compute BLAKE3 hash of a file (32-byte output, hex-encoded)
    pub fn compute_blake3(path: &Path) -> Result<String> {
        let data = std::fs::read(path)
            .with_context(|| format!("Failed to read file for hashing: {}", path.display()))?;

        let hash = blake3::hash(&data);
        Ok(hash.to_hex().to_string())
    }

    /// Find the actual path of a solver binary
    fn find_solver_binary(entry: &SolverManifestEntry) -> Option<PathBuf> {
        let primary = expand_tilde(&entry.path);
        if primary.exists() {
            return Some(primary);
        }

        for fallback in &entry.fallback_paths {
            let path = expand_tilde(fallback);
            if path.exists() {
                return Some(path);
            }
        }

        // Try PATH lookup
        if let Ok(output) = std::process::Command::new("which")
            .arg(Path::new(&entry.path).file_name().unwrap_or_default())
            .output()
        {
            if output.status.success() {
                let path_str = String::from_utf8_lossy(&output.stdout).trim().to_string();
                let path = PathBuf::from(&path_str);
                if path.exists() {
                    return Some(path);
                }
            }
        }

        None
    }

    /// Verify all solver binaries against the manifest
    pub async fn verify_all(&self) -> Result<Vec<SolverIntegrityReport>> {
        let mut results = Vec::new();

        for (name, entry) in &self.manifest.solvers {
            let report = self.verify_solver(name, entry).await;
            results.push(report);
        }

        // Cache results
        let mut reports = self.reports.write().await;
        for report in &results {
            reports.insert(report.name.clone(), report.clone());
        }

        // Summary
        let verified = results
            .iter()
            .filter(|r| r.status == IntegrityStatus::Verified)
            .count();
        let tampered = results
            .iter()
            .filter(|r| r.status == IntegrityStatus::Tampered)
            .count();
        let missing = results
            .iter()
            .filter(|r| r.status == IntegrityStatus::Missing)
            .count();
        let uninitialized = results
            .iter()
            .filter(|r| r.status == IntegrityStatus::Uninitialized)
            .count();

        info!(
            "Solver integrity check: {} verified, {} tampered, {} missing, {} uninitialized",
            verified, tampered, missing, uninitialized
        );

        if tampered > 0 {
            error!(
                "CRITICAL: {} solver binaries have been tampered with!",
                tampered
            );
        }

        Ok(results)
    }

    /// Verify a single solver binary
    async fn verify_solver(
        &self,
        name: &str,
        entry: &SolverManifestEntry,
    ) -> SolverIntegrityReport {
        let now = crate::clock::now();

        // Find the binary
        let actual_path = match self.locate(name, entry) {
            Some(path) => path,
            None => {
                warn!(
                    "Solver binary not found: {} (expected at {})",
                    name, entry.path
                );
                return SolverIntegrityReport {
                    name: name.to_string(),
                    status: IntegrityStatus::Missing,
                    actual_path: None,
                    computed_shake3_512: None,
                    computed_blake3: None,
                    expected_shake3_512: Some(entry.shake3_512.clone()),
                    last_checked: now,
                };
            },
        };
        self.verify_at(name, entry, actual_path)
    }

    /// Verify a manifest entry against the binary at `actual_path`, with its
    /// components resolved beside that binary.
    fn verify_at(
        &self,
        name: &str,
        entry: &SolverManifestEntry,
        actual_path: PathBuf,
    ) -> SolverIntegrityReport {
        let now = crate::clock::now();
        let components = match Self::resolve_components(&actual_path, entry) {
            Ok(c) => c,
            Err(missing) => {
                warn!(
                    "Solver {} component not found: {} (binary at {})",
                    name,
                    missing.display(),
                    actual_path.display()
                );
                return SolverIntegrityReport {
                    name: name.to_string(),
                    status: IntegrityStatus::Missing,
                    actual_path: Some(actual_path),
                    computed_shake3_512: None,
                    computed_blake3: None,
                    expected_shake3_512: Some(entry.shake3_512.clone()),
                    last_checked: now,
                };
            },
        };

        // Check if manifest hash is a placeholder
        if entry.shake3_512.starts_with(PLACEHOLDER_PREFIX) {
            info!(
                "Solver {} has placeholder hash, computing initial hash",
                name
            );

            let shake3 = Self::compute_pin_hash(&actual_path, &components).ok();
            let blake3 = Self::compute_blake3(&actual_path).ok();

            return SolverIntegrityReport {
                name: name.to_string(),
                status: IntegrityStatus::Uninitialized,
                actual_path: Some(actual_path),
                computed_shake3_512: shake3,
                computed_blake3: blake3,
                expected_shake3_512: Some(entry.shake3_512.clone()),
                last_checked: now,
            };
        }

        // Compute hash and compare
        match Self::compute_pin_hash(&actual_path, &components) {
            Ok(computed) => {
                let blake3_hash = Self::compute_blake3(&actual_path).ok();

                let status = if computed == entry.shake3_512 {
                    info!("Solver {} integrity verified", name);
                    IntegrityStatus::Verified
                } else {
                    error!(
                        "CRITICAL: Solver {} integrity FAILED! Expected: {}, Got: {}",
                        name, entry.shake3_512, computed
                    );
                    IntegrityStatus::Tampered
                };

                SolverIntegrityReport {
                    name: name.to_string(),
                    status,
                    actual_path: Some(actual_path),
                    computed_shake3_512: Some(computed),
                    computed_blake3: blake3_hash,
                    expected_shake3_512: Some(entry.shake3_512.clone()),
                    last_checked: now,
                }
            },
            Err(e) => {
                error!("Failed to compute hash for solver {}: {}", name, e);
                SolverIntegrityReport {
                    name: name.to_string(),
                    status: IntegrityStatus::Missing,
                    actual_path: Some(actual_path),
                    computed_shake3_512: None,
                    computed_blake3: None,
                    expected_shake3_512: Some(entry.shake3_512.clone()),
                    last_checked: now,
                }
            },
        }
    }

    /// Get the current integrity status of a solver
    pub async fn get_status(&self, solver_name: &str) -> IntegrityStatus {
        let reports = self.reports.read().await;
        reports
            .get(solver_name)
            .map(|r| r.status.clone())
            .unwrap_or(IntegrityStatus::Unchecked)
    }

    /// Get all integrity reports
    pub async fn get_all_reports(&self) -> Vec<SolverIntegrityReport> {
        let reports = self.reports.read().await;
        reports.values().cloned().collect()
    }

    /// Get the number of verified solvers
    pub async fn verified_count(&self) -> usize {
        let reports = self.reports.read().await;
        reports
            .values()
            .filter(|r| r.status == IntegrityStatus::Verified)
            .count()
    }
}

/// Expand ~ to home directory in paths
fn expand_tilde(path: &str) -> PathBuf {
    if let Some(rest) = path.strip_prefix("~/") {
        if let Some(home) = std::env::var_os("HOME") {
            return PathBuf::from(home).join(rest);
        }
    }
    PathBuf::from(path)
}

/// SHAKE3-512 of a file's contents (64-byte output).
fn shake3_512_bytes(path: &Path) -> Result<[u8; 64]> {
    use tiny_keccak::{Hasher, Shake};

    let data = std::fs::read(path)
        .with_context(|| format!("Failed to read file for hashing: {}", path.display()))?;

    let mut hasher = Shake::v256();
    hasher.update(&data);

    let mut output = [0u8; 64]; // 512 bits = 64 bytes
    hasher.squeeze(&mut output);
    Ok(output)
}

/// Hex-encode a byte slice
fn hex_encode(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{:02x}", b)).collect()
}

/// The prover a solver-manifest key names, through the canonical
/// `ProverKind` parser. `None` when the key names no prover.
pub fn manifest_key_prover(key: &str) -> Option<crate::provers::ProverKind> {
    key.parse().ok()
}

/// The dispatch pipeline's solver-integrity gate.
///
/// A report counts for `prover` when its manifest key parses to that
/// `ProverKind` (so `lean4` counts for `Lean` and `hol_light` for
/// `HOLLight`, and `mizar` does not count for `MizAR`). The gate fails when
/// any counting report is not `Verified`, whatever order the reports come
/// in. `Uninitialized` (a placeholder manifest hash) fails: it pins nothing
/// (owner decision D9, 2026-11-30).
///
/// With a checker attached, a prover with no counting report fails: no
/// binary is pinned for it (D9).
///
/// With no checker (`reports` is `None`) every prover fails: nothing is
/// pinned (owner ruling 2026-11-30: wire a checker in first, then close
/// this path).
pub fn integrity_gate(
    reports: Option<&[SolverIntegrityReport]>,
    prover: crate::provers::ProverKind,
) -> bool {
    let Some(reports) = reports else {
        return false;
    };
    let mut counting = reports
        .iter()
        .filter(|r| manifest_key_prover(&r.name) == Some(prover))
        .peekable();
    counting.peek().is_some() && counting.all(|r| r.status == IntegrityStatus::Verified)
}

/// The binary dispatch may run for `prover`: the path of a `Verified`
/// report whose file name is the prover's `default_executable()`, provided
/// the gate passes. `None` when the gate fails or no verified report names
/// that binary; dispatch then treats the prover as unverified.
///
/// Running exactly this path makes the hashed binary the one that runs
/// (owner ruling 2026-12-07: check first, then run the verified path).
pub fn verified_executable(
    reports: Option<&[SolverIntegrityReport]>,
    prover: crate::provers::ProverKind,
) -> Option<PathBuf> {
    if !integrity_gate(reports, prover) {
        return None;
    }
    let wanted = prover.default_executable();
    reports?
        .iter()
        .filter(|r| manifest_key_prover(&r.name) == Some(prover))
        .filter_map(|r| r.actual_path.as_ref())
        .find(|p| p.file_name().and_then(std::ffi::OsStr::to_str) == Some(wanted))
        .cloned()
}

/// The domain tag of a pin over a binary and its components
/// (`IntegrityChecker::compute_pin_hash`).
pub const PIN_TAG_V2: &[u8] = b"echidna-solver-pin/v2";

/// The manifest key of echidna itself. Its entry is checked against the
/// running echidna binary. Dispatch gates a backend that runs no external
/// binary on it (`self_integrity_gate`). The key names no prover, so it
/// never counts for an external prover's gate.
pub const SELF_MANIFEST_KEY: &str = "echidna";

/// The gate for a backend that runs in echidna's own process: it passes
/// when the reports hold the `SELF_MANIFEST_KEY` entry and every such
/// report is `Verified`. No checker, no entry, a placeholder or a
/// mismatch fails it (owner ruling 2026-12-07; D9).
pub fn self_integrity_gate(reports: Option<&[SolverIntegrityReport]>) -> bool {
    let Some(reports) = reports else {
        return false;
    };
    let mut own = reports
        .iter()
        .filter(|r| r.name == SELF_MANIFEST_KEY)
        .peekable();
    own.peek().is_some() && own.all(|r| r.status == IntegrityStatus::Verified)
}

/// A manifest hash that starts with this is a placeholder: it pins nothing.
pub const PLACEHOLDER_PREFIX: &str = "PLACEHOLDER";

/// The environment variable that names the solver manifest.
pub const SOLVER_MANIFEST_ENV: &str = "ECHIDNA_SOLVER_MANIFEST";

/// The solver manifest path: `$ECHIDNA_SOLVER_MANIFEST` when set and not
/// empty, otherwise `config/solver-manifest.toml` relative to the working
/// directory.
pub fn default_manifest_path() -> PathBuf {
    match std::env::var_os(SOLVER_MANIFEST_ENV) {
        Some(p) if !p.is_empty() => PathBuf::from(p),
        _ => PathBuf::from("config/solver-manifest.toml"),
    }
}

/// What `IntegrityChecker::pin_entries` found for one manifest entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PinOutcome {
    /// The placeholder is to be replaced by the computed hash.
    Pinned { hash: String, path: PathBuf },
    /// The manifest already holds the computed hash.
    Unchanged { path: PathBuf },
    /// A real manifest hash differs from the binary and `force` was given:
    /// the computed hash replaces it.
    Repinned {
        old: String,
        hash: String,
        path: PathBuf,
    },
    /// A real manifest hash differs from the binary and `force` was not
    /// given: the manifest is left as it is. This can mean tampering.
    Refused {
        old: String,
        computed: String,
        path: PathBuf,
    },
    /// No binary was found; the manifest entry is left as it is.
    NotFound,
    /// The binary was found but a listed component was not; the manifest
    /// entry is left as it is.
    ComponentNotFound { path: PathBuf, component: PathBuf },
    /// A binary was found but could not be read.
    Unreadable { path: PathBuf, error: String },
}

impl PinOutcome {
    /// The hash to write into the manifest, if any.
    pub fn new_hash(&self) -> Option<&str> {
        match self {
            PinOutcome::Pinned { hash, .. } | PinOutcome::Repinned { hash, .. } => Some(hash),
            _ => None,
        }
    }
}

impl IntegrityChecker {
    /// Compute what pinning would do for each manifest entry, or for the
    /// entries named in `only` when it is not empty. Writes nothing.
    ///
    /// A placeholder is pinned to the SHAKE3-512 of the binary found now.
    /// A real hash that differs is replaced only with `force`. This is an
    /// explicit operator step; dispatch never pins.
    pub fn pin_entries(
        &self,
        only: &[String],
        force: bool,
    ) -> Result<std::collections::BTreeMap<String, PinOutcome>> {
        for name in only {
            if !self.manifest.solvers.contains_key(name) {
                anyhow::bail!("solver {name:?} is not in the manifest");
            }
        }
        let mut out = std::collections::BTreeMap::new();
        for (name, entry) in &self.manifest.solvers {
            if !only.is_empty() && !only.contains(name) {
                continue;
            }
            let outcome = match self.locate(name, entry) {
                None => PinOutcome::NotFound,
                Some(path) => match Self::resolve_components(&path, entry)
                    .map(|c| Self::compute_pin_hash(&path, &c))
                {
                    Err(component) => PinOutcome::ComponentNotFound { path, component },
                    Ok(Err(e)) => PinOutcome::Unreadable {
                        path,
                        error: format!("{e:#}"),
                    },
                    Ok(Ok(hash)) if entry.shake3_512.starts_with(PLACEHOLDER_PREFIX) => {
                        PinOutcome::Pinned { hash, path }
                    },
                    Ok(Ok(hash)) if hash == entry.shake3_512 => PinOutcome::Unchanged { path },
                    Ok(Ok(hash)) if force => PinOutcome::Repinned {
                        old: entry.shake3_512.clone(),
                        hash,
                        path,
                    },
                    Ok(Ok(computed)) => PinOutcome::Refused {
                        old: entry.shake3_512.clone(),
                        computed,
                        path,
                    },
                },
            };
            out.insert(name.clone(), outcome);
        }
        Ok(out)
    }
}

/// Rewrite the `shake3_512` value of each solver named in `pins`, keeping
/// every comment, every other field and the order of the file. Fails when a
/// named solver has no `[solvers.<name>]` table in `text`.
pub fn apply_pins(text: &str, pins: &std::collections::BTreeMap<String, String>) -> Result<String> {
    let mut doc: toml_edit::DocumentMut = text
        .parse()
        .context("Failed to parse solver manifest TOML")?;
    for (name, hash) in pins {
        let item = doc
            .get_mut("solvers")
            .and_then(|s| s.as_table_like_mut())
            .and_then(|s| s.get_mut(name))
            .and_then(|e| e.as_table_like_mut())
            .and_then(|e| e.get_mut("shake3_512"))
            .with_context(|| format!("solver {name:?} has no shake3_512 in the manifest"))?;
        let decor = item.as_value().map(|v| v.decor().clone());
        *item = toml_edit::value(hash.as_str());
        if let (Some(decor), Some(v)) = (decor, item.as_value_mut()) {
            *v.decor_mut() = decor;
        }
    }
    Ok(doc.to_string())
}

impl IntegrityChecker {
    /// Verify only the manifest entries whose key names `prover` (through
    /// `manifest_key_prover`), and cache their reports. This is what the
    /// dispatch gate needs: hashing every listed binary on each dispatch
    /// costs a full read of each one. The result is empty when no entry
    /// names the prover, which the gate treats as a failure (D9).
    pub async fn verify_for(
        &self,
        prover: crate::provers::ProverKind,
    ) -> Vec<SolverIntegrityReport> {
        let mut results = Vec::new();
        for (name, entry) in &self.manifest.solvers {
            if manifest_key_prover(name) == Some(prover) {
                results.push(self.verify_solver(name, entry).await);
            }
        }
        let mut reports = self.reports.write().await;
        for report in &results {
            reports.insert(report.name.clone(), report.clone());
        }
        results
    }

    /// Verify the entries that name `prover` against the binary at `exe`,
    /// a path the caller chose, instead of the paths the entries name. A
    /// report is `Verified` only when `exe` (with the entry's components
    /// beside it) matches that entry's pin. Nothing is cached: the reports
    /// describe the caller's binary, not the installed one.
    pub fn verify_path_for(
        &self,
        prover: crate::provers::ProverKind,
        exe: &Path,
    ) -> Vec<SolverIntegrityReport> {
        self.manifest
            .solvers
            .iter()
            .filter(|(name, _)| manifest_key_prover(name) == Some(prover))
            .map(|(name, entry)| self.verify_at(name, entry, exe.to_path_buf()))
            .collect()
    }

    /// Verify the `SELF_MANIFEST_KEY` entry against the running echidna
    /// binary, once per checker. Empty when the manifest has no such entry,
    /// which `self_integrity_gate` treats as a failure.
    pub async fn verify_self(&self) -> Vec<SolverIntegrityReport> {
        self.self_reports
            .get_or_init(|| async {
                match self.manifest.solvers.get(SELF_MANIFEST_KEY) {
                    Some(entry) => vec![self.verify_solver(SELF_MANIFEST_KEY, entry).await],
                    None => Vec::new(),
                }
            })
            .await
            .clone()
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;
    use tempfile::NamedTempFile;

    #[test]
    fn test_hex_encode() {
        assert_eq!(hex_encode(&[0x00, 0xff, 0xab]), "00ffab");
    }

    #[test]
    fn test_compute_blake3() -> Result<()> {
        let mut tmp = NamedTempFile::new()?;
        write!(tmp, "test content for hashing")?;

        let hash = IntegrityChecker::compute_blake3(tmp.path())?;
        assert_eq!(hash.len(), 64); // 32 bytes = 64 hex chars

        // Same content should give same hash
        let hash2 = IntegrityChecker::compute_blake3(tmp.path())?;
        assert_eq!(hash, hash2);
        Ok(())
    }

    #[test]
    fn test_compute_shake3_512() -> Result<()> {
        let mut tmp = NamedTempFile::new()?;
        write!(tmp, "test content for SHAKE3-512")?;

        let hash = IntegrityChecker::compute_shake3_512(tmp.path())?;
        assert_eq!(hash.len(), 128); // 64 bytes = 128 hex chars

        // Same content should give same hash
        let hash2 = IntegrityChecker::compute_shake3_512(tmp.path())?;
        assert_eq!(hash, hash2);
        Ok(())
    }

    #[test]
    fn test_tampered_binary_detected() -> Result<()> {
        let mut tmp = NamedTempFile::new()?;
        write!(tmp, "original content")?;

        let original_hash = IntegrityChecker::compute_blake3(tmp.path())?;

        // Modify the file
        write!(tmp, "tampered content!")?;

        let tampered_hash = IntegrityChecker::compute_blake3(tmp.path())?;

        assert_ne!(
            original_hash, tampered_hash,
            "Tampered binary should have different hash"
        );
        Ok(())
    }

    #[test]
    fn test_missing_binary_handled() {
        let result = IntegrityChecker::compute_blake3(Path::new("/nonexistent/binary"));
        assert!(result.is_err());
    }

    #[tokio::test]
    async fn test_integrity_checker_verify_all() -> Result<()> {
        let manifest = SolverManifest {
            solvers: HashMap::from([(
                "test_solver".to_string(),
                SolverManifestEntry {
                    version: "1.0".to_string(),
                    shake3_512: "PLACEHOLDER_COMPUTE_ON_FIRST_RUN".to_string(),
                    path: "/nonexistent/solver".to_string(),
                    fallback_paths: vec![],
                    components: vec![],
                },
            )]),
        };

        let checker = IntegrityChecker::new(manifest);
        let reports = checker.verify_all().await?;

        assert_eq!(reports.len(), 1);
        assert_eq!(reports[0].status, IntegrityStatus::Missing);
        Ok(())
    }

    #[tokio::test]
    async fn test_health_check_reports_status() -> Result<()> {
        let manifest = SolverManifest {
            solvers: HashMap::new(),
        };

        let checker = IntegrityChecker::new(manifest);
        let reports = checker.verify_all().await?;
        assert!(reports.is_empty());

        let status = checker.get_status("nonexistent").await;
        assert_eq!(status, IntegrityStatus::Unchecked);
        Ok(())
    }
}

#[cfg(test)]
mod gate_tests {
    use super::*;
    use crate::provers::ProverKind;

    fn report(name: &str, status: IntegrityStatus) -> SolverIntegrityReport {
        SolverIntegrityReport {
            name: name.to_string(),
            status,
            actual_path: None,
            computed_shake3_512: None,
            computed_blake3: None,
            expected_shake3_512: None,
            last_checked: crate::clock::now(),
        }
    }

    fn report_at(name: &str, status: IntegrityStatus, path: &str) -> SolverIntegrityReport {
        SolverIntegrityReport {
            actual_path: Some(PathBuf::from(path)),
            ..report(name, status)
        }
    }

    /// A verified report gives the exact path that was hashed.
    #[test]
    fn verified_executable_is_the_hashed_path() {
        let reports = vec![report_at("z3", IntegrityStatus::Verified, "/opt/z3/bin/z3")];
        assert_eq!(
            verified_executable(Some(&reports), ProverKind::Z3),
            Some(PathBuf::from("/opt/z3/bin/z3"))
        );
    }

    /// No path when the gate fails, when there is no checker, or when the
    /// verified binary is not the one the backend runs.
    #[test]
    fn verified_executable_needs_the_gate_and_the_run_binary() {
        let tampered = vec![report_at("z3", IntegrityStatus::Tampered, "/usr/bin/z3")];
        assert_eq!(verified_executable(Some(&tampered), ProverKind::Z3), None);
        assert_eq!(verified_executable(None, ProverKind::Z3), None);
        let other = vec![report_at(
            "coq",
            IntegrityStatus::Verified,
            "/usr/bin/coqtop",
        )];
        assert_eq!(verified_executable(Some(&other), ProverKind::Coq), None);
        let no_path = vec![report("z3", IntegrityStatus::Verified)];
        assert_eq!(verified_executable(Some(&no_path), ProverKind::Z3), None);
    }

    /// The shipped manifest names Lean 4 `lean4` and HOL Light `hol_light`.
    /// A tampered binary under either key must fail the gate for its prover.
    #[test]
    fn tampered_lean4_entry_fails_lean() {
        let reports = vec![report("lean4", IntegrityStatus::Tampered)];
        assert!(!integrity_gate(Some(&reports), ProverKind::Lean));
    }

    #[test]
    fn tampered_hol_light_entry_fails_hol_light() {
        let reports = vec![report("hol_light", IntegrityStatus::Tampered)];
        assert!(!integrity_gate(Some(&reports), ProverKind::HOLLight));
    }

    #[test]
    fn missing_lean4_entry_fails_lean() {
        let reports = vec![report("lean4", IntegrityStatus::Missing)];
        assert!(!integrity_gate(Some(&reports), ProverKind::Lean));
    }

    /// MizAR lower-cases to `mizar`; it must not read the Mizar entry.
    #[test]
    fn mizar_entry_is_not_mizar_ar() {
        let reports = vec![report("mizar", IntegrityStatus::Verified)];
        assert!(integrity_gate(Some(&reports), ProverKind::Mizar));
        let tampered = vec![report("mizar", IntegrityStatus::Tampered)];
        assert!(!integrity_gate(Some(&tampered), ProverKind::Mizar));
        // MizAR has no entry, so the Mizar report says nothing about it.
        assert_eq!(
            integrity_gate(Some(&tampered), ProverKind::MizAR),
            integrity_gate(Some(&[]), ProverKind::MizAR)
        );
    }

    /// Two keys that name the same prover: one bad report fails the gate,
    /// whatever order the manifest map yields them in.
    #[test]
    fn any_bad_matching_report_fails() {
        for reports in [
            vec![
                report("lean", IntegrityStatus::Verified),
                report("lean4", IntegrityStatus::Tampered),
            ],
            vec![
                report("lean4", IntegrityStatus::Tampered),
                report("lean", IntegrityStatus::Verified),
            ],
        ] {
            assert!(!integrity_gate(Some(&reports), ProverKind::Lean));
        }
    }

    /// D9 (owner, 2026-11-30): a placeholder manifest hash pins nothing, so an
    /// Uninitialized report does not pass the gate.
    #[test]
    fn uninitialized_entry_fails() {
        let reports = vec![report("lean4", IntegrityStatus::Uninitialized)];
        assert!(!integrity_gate(Some(&reports), ProverKind::Lean));
    }

    /// D9 (owner, 2026-11-30): with a checker attached, a prover that has no
    /// manifest entry has no pinned binary, so it does not pass the gate.
    #[test]
    fn unlisted_prover_fails() {
        let reports = vec![report("z3", IntegrityStatus::Verified)];
        assert!(!integrity_gate(Some(&reports), ProverKind::Lean));
        assert!(!integrity_gate(Some(&[]), ProverKind::Lean));
    }

    /// Owner ruling 2026-11-30 (wire a checker in first, then close the
    /// no-checker path): a dispatcher with no checker pins nothing, so no
    /// prover passes the gate.
    #[test]
    fn no_checker_fails() {
        for prover in [ProverKind::Z3, ProverKind::Lean, ProverKind::Mizar] {
            assert!(!integrity_gate(None, prover), "{prover:?}");
        }
    }

    #[test]
    fn verified_entry_passes() {
        let reports = vec![report("lean4", IntegrityStatus::Verified)];
        assert!(integrity_gate(Some(&reports), ProverKind::Lean));
    }

    /// Every key in the shipped manifest names a prover, so no entry is
    /// silently ignored by the gate. The one exception is
    /// `SELF_MANIFEST_KEY`, which the in-process gate reads.
    #[test]
    fn every_shipped_manifest_key_names_a_prover() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("config/solver-manifest.toml");
        let text = std::fs::read_to_string(&path).expect("read shipped manifest");
        let manifest: SolverManifest = toml::from_str(&text).expect("parse shipped manifest");
        assert!(!manifest.solvers.is_empty());
        assert!(manifest.solvers.contains_key(SELF_MANIFEST_KEY));
        for key in manifest.solvers.keys().filter(|k| *k != SELF_MANIFEST_KEY) {
            assert!(
                manifest_key_prover(key).is_some(),
                "manifest key {key:?} names no ProverKind"
            );
        }
    }

    /// Each shipped manifest entry pins the binary its backend runs: the
    /// entry path's file name is the prover's `default_executable()`.
    /// Otherwise the checker hashes one program and dispatch runs another.
    #[test]
    fn every_shipped_manifest_entry_pins_the_executed_binary() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("config/solver-manifest.toml");
        let text = std::fs::read_to_string(&path).expect("read shipped manifest");
        let manifest: SolverManifest = toml::from_str(&text).expect("parse shipped manifest");
        let mut wrong = Vec::new();
        for (key, entry) in &manifest.solvers {
            let Some(prover) = manifest_key_prover(key) else {
                continue;
            };
            let expected = prover.default_executable();
            let pinned = Path::new(&entry.path)
                .file_name()
                .and_then(|n| n.to_str())
                .unwrap_or_default();
            if pinned != expected {
                wrong.push(format!("{key}: pins {pinned:?}, backend runs {expected:?}"));
            }
            for fallback in &entry.fallback_paths {
                let name = Path::new(fallback)
                    .file_name()
                    .and_then(|n| n.to_str())
                    .unwrap_or_default();
                if name != expected {
                    wrong.push(format!("{key}: fallback {fallback:?} is not {expected:?}"));
                }
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }
}

#[cfg(test)]
mod pin_tests {
    use super::*;
    use std::io::Write;
    use tempfile::NamedTempFile;

    fn entry(path: &Path, hash: &str) -> SolverManifestEntry {
        SolverManifestEntry {
            version: "1".to_string(),
            shake3_512: hash.to_string(),
            path: path.display().to_string(),
            fallback_paths: vec![],
            components: vec![],
        }
    }

    fn binary(bytes: &[u8]) -> NamedTempFile {
        let mut f = NamedTempFile::new().expect("temp file");
        f.write_all(bytes).expect("write");
        f
    }

    fn checker(entries: Vec<(&str, SolverManifestEntry)>) -> IntegrityChecker {
        IntegrityChecker::new(SolverManifest {
            solvers: entries
                .into_iter()
                .map(|(k, e)| (k.to_string(), e))
                .collect(),
        })
    }

    #[test]
    fn placeholder_is_pinned_to_the_computed_hash() {
        let bin = binary(b"solver one");
        let want = IntegrityChecker::compute_shake3_512(bin.path()).unwrap();
        let c = checker(vec![("z3", entry(bin.path(), PLACEHOLDER_PREFIX))]);
        let out = c.pin_entries(&[], false).unwrap();
        assert_eq!(
            out["z3"],
            PinOutcome::Pinned {
                hash: want,
                path: bin.path().to_path_buf()
            }
        );
    }

    #[test]
    fn matching_real_hash_is_unchanged() {
        let bin = binary(b"solver two");
        let h = IntegrityChecker::compute_shake3_512(bin.path()).unwrap();
        let c = checker(vec![("z3", entry(bin.path(), &h))]);
        let out = c.pin_entries(&[], false).unwrap();
        assert_eq!(
            out["z3"],
            PinOutcome::Unchanged {
                path: bin.path().to_path_buf()
            }
        );
    }

    /// A real hash that no longer matches is a possible tamper: never
    /// overwritten silently.
    #[test]
    fn differing_real_hash_is_refused_without_force() {
        let bin = binary(b"solver three");
        let h = IntegrityChecker::compute_shake3_512(bin.path()).unwrap();
        let c = checker(vec![("z3", entry(bin.path(), "00"))]);
        let out = c.pin_entries(&[], false).unwrap();
        assert_eq!(
            out["z3"],
            PinOutcome::Refused {
                old: "00".to_string(),
                computed: h.clone(),
                path: bin.path().to_path_buf()
            }
        );
        let forced = c.pin_entries(&[], true).unwrap();
        assert_eq!(
            forced["z3"],
            PinOutcome::Repinned {
                old: "00".to_string(),
                hash: h,
                path: bin.path().to_path_buf()
            }
        );
    }

    #[test]
    fn absent_binary_is_not_found() {
        let c = checker(vec![(
            "z3",
            entry(
                Path::new("/nonexistent/echidna-pin-test-z3"),
                PLACEHOLDER_PREFIX,
            ),
        )]);
        let out = c.pin_entries(&[], false).unwrap();
        assert_eq!(out["z3"], PinOutcome::NotFound);
    }

    #[test]
    fn unknown_solver_name_is_an_error() {
        let c = checker(vec![]);
        assert!(c.pin_entries(&["nosuch".to_string()], false).is_err());
    }

    #[test]
    fn only_named_solvers_are_pinned() {
        let a = binary(b"a");
        let b = binary(b"b");
        let c = checker(vec![
            ("z3", entry(a.path(), PLACEHOLDER_PREFIX)),
            ("cvc5", entry(b.path(), PLACEHOLDER_PREFIX)),
        ]);
        let out = c.pin_entries(&["cvc5".to_string()], false).unwrap();
        assert_eq!(out.len(), 1);
        assert!(out.contains_key("cvc5"));
    }

    /// apply_pins rewrites only the hashes it is given, and keeps comments,
    /// order and every other field.
    #[test]
    fn apply_pins_keeps_the_rest_of_the_file() {
        let text = "# header comment\n\n[solvers.z3]\nversion = \"4\"\nshake3_512 = \"PLACEHOLDER_COMPUTE_ON_FIRST_RUN\"\npath = \"/usr/bin/z3\"\n\n# cvc5 note\n[solvers.cvc5]\nversion = \"1\"\nshake3_512 = \"PLACEHOLDER_COMPUTE_ON_FIRST_RUN\"\npath = \"/usr/bin/cvc5\"\n";
        let mut pins = std::collections::BTreeMap::new();
        pins.insert("z3".to_string(), "abcd".to_string());
        let out = apply_pins(text, &pins).unwrap();
        assert_eq!(
            out,
            text.replacen("PLACEHOLDER_COMPUTE_ON_FIRST_RUN", "abcd", 1)
        );
        let parsed: SolverManifest = toml::from_str(&out).unwrap();
        assert_eq!(parsed.solvers["z3"].shake3_512, "abcd");
        assert!(parsed.solvers["cvc5"]
            .shake3_512
            .starts_with(PLACEHOLDER_PREFIX));
    }

    #[test]
    fn apply_pins_rejects_an_unknown_solver() {
        let text = "[solvers.z3]\nversion = \"4\"\nshake3_512 = \"x\"\npath = \"/usr/bin/z3\"\n";
        let mut pins = std::collections::BTreeMap::new();
        pins.insert("cvc5".to_string(), "abcd".to_string());
        assert!(apply_pins(text, &pins).is_err());
    }
}

#[cfg(test)]
mod verify_for_tests {
    use super::*;
    use crate::provers::ProverKind;
    use std::io::Write;
    use tempfile::NamedTempFile;

    /// Per dispatch only the dispatching prover's binaries are hashed:
    /// verify_for returns reports for the entries that name that prover and
    /// for no other.
    #[tokio::test]
    async fn verify_for_checks_only_the_named_prover() {
        let mut bin = NamedTempFile::new().unwrap();
        bin.write_all(b"z3 binary").unwrap();
        let hash = IntegrityChecker::compute_shake3_512(bin.path()).unwrap();
        let entry = |path: &str, hash: &str| SolverManifestEntry {
            version: "1".into(),
            shake3_512: hash.into(),
            path: path.into(),
            fallback_paths: vec![],
            components: vec![],
        };
        let checker = IntegrityChecker::new(SolverManifest {
            solvers: [
                (
                    "z3".to_string(),
                    entry(&bin.path().display().to_string(), &hash),
                ),
                ("cvc5".to_string(), entry("/nonexistent/echidna-cvc5", "00")),
            ]
            .into_iter()
            .collect(),
        });

        let z3 = checker.verify_for(ProverKind::Z3).await;
        assert_eq!(z3.len(), 1);
        assert_eq!(z3[0].name, "z3");
        assert_eq!(z3[0].status, IntegrityStatus::Verified);
        assert!(integrity_gate(Some(&z3), ProverKind::Z3));

        let lean = checker.verify_for(ProverKind::Lean).await;
        assert!(lean.is_empty());
        assert!(!integrity_gate(Some(&lean), ProverKind::Lean));
    }
}

#[cfg(test)]
mod component_tests {
    use super::*;
    use std::io::Write;
    use tempfile::TempDir;

    fn write(dir: &TempDir, name: &str, bytes: &[u8]) -> PathBuf {
        let p = dir.path().join(name);
        let mut f = std::fs::File::create(&p).expect("create");
        f.write_all(bytes).expect("write");
        p
    }

    fn entry(exe: &Path, hash: &str, components: &[&str]) -> SolverManifestEntry {
        SolverManifestEntry {
            version: "1".to_string(),
            shake3_512: hash.to_string(),
            path: exe.display().to_string(),
            fallback_paths: vec![],
            components: components.iter().map(|c| (*c).to_string()).collect(),
        }
    }

    fn checker(e: SolverManifestEntry) -> IntegrityChecker {
        IntegrityChecker::new(SolverManifest {
            solvers: [("acl2".to_string(), e)].into_iter().collect(),
        })
    }

    /// With no components the pin is the plain SHAKE3-512 of the
    /// executable, so manifests pinned before components existed stay valid.
    #[test]
    fn no_components_pins_the_executable_alone() {
        let d = TempDir::new().unwrap();
        let exe = write(&d, "acl2", b"#!/bin/sh\nexec saved_acl2\n");
        assert_eq!(
            IntegrityChecker::compute_pin_hash(&exe, &[]).unwrap(),
            IntegrityChecker::compute_shake3_512(&exe).unwrap()
        );
    }

    /// A pin with components differs from the executable's own hash, so a
    /// manifest pinned without them cannot pass once they are listed.
    #[test]
    fn components_change_the_pin() {
        let d = TempDir::new().unwrap();
        let exe = write(&d, "acl2", b"launcher");
        let core = write(&d, "saved_acl2.core", b"core image");
        assert_ne!(
            IntegrityChecker::compute_pin_hash(&exe, &[core]).unwrap(),
            IntegrityChecker::compute_shake3_512(&exe).unwrap()
        );
    }

    /// Changing a listed component, with the executable untouched, fails
    /// verification: the launcher alone no longer stands for what runs.
    #[tokio::test]
    async fn a_changed_component_fails_verification() {
        let d = TempDir::new().unwrap();
        let exe = write(&d, "acl2", b"launcher");
        let core = write(&d, "saved_acl2.core", b"core image");
        let pin = IntegrityChecker::compute_pin_hash(&exe, std::slice::from_ref(&core)).unwrap();
        let core_str = core.display().to_string();
        let c = checker(entry(&exe, &pin, &[&core_str]));
        let r = c.verify_all().await.unwrap();
        assert_eq!(r[0].status, IntegrityStatus::Verified);

        std::fs::write(&core, b"another core image").unwrap();
        let r = c.verify_all().await.unwrap();
        assert_eq!(r[0].status, IntegrityStatus::Tampered);
        assert_eq!(r[0].actual_path.as_deref(), Some(exe.as_path()));
        assert!(matches!(
            c.pin_entries(&[], false).unwrap()["acl2"],
            PinOutcome::Refused { .. }
        ));
    }

    /// A relative component is resolved beside the resolved executable, as
    /// the Lean backend finds `lake` and the Mizar backend `verifier`.
    #[tokio::test]
    async fn relative_component_is_beside_the_executable() {
        let d = TempDir::new().unwrap();
        let exe = write(&d, "lean", b"lean");
        let lake = write(&d, "lake", b"lake");
        let pin = IntegrityChecker::compute_pin_hash(&exe, std::slice::from_ref(&lake)).unwrap();
        let c = checker(entry(&exe, &pin, &["lake"]));
        assert_eq!(
            c.verify_all().await.unwrap()[0].status,
            IntegrityStatus::Verified
        );
        std::fs::write(&lake, b"other lake").unwrap();
        assert_eq!(
            c.verify_all().await.unwrap()[0].status,
            IntegrityStatus::Tampered
        );
    }

    /// A listed component that is absent fails closed: verification reports
    /// it missing, and pinning names it without writing a hash.
    #[tokio::test]
    async fn a_missing_component_fails_closed() {
        let d = TempDir::new().unwrap();
        let exe = write(&d, "acl2", b"launcher");
        let gone = d.path().join("saved_acl2.core");
        let gone_str = gone.display().to_string();
        let c = checker(entry(&exe, PLACEHOLDER_PREFIX, &[&gone_str]));
        let r = c.verify_all().await.unwrap();
        assert_eq!(r[0].status, IntegrityStatus::Missing);
        let out = c.pin_entries(&[], false).unwrap();
        assert_eq!(
            out["acl2"],
            PinOutcome::ComponentNotFound {
                path: exe.clone(),
                component: gone
            }
        );
        assert_eq!(out["acl2"].new_hash(), None);
    }

    /// The order of the components is part of the pin.
    #[test]
    fn component_order_is_part_of_the_pin() {
        let d = TempDir::new().unwrap();
        let exe = write(&d, "x", b"x");
        let a = write(&d, "a", b"a");
        let b = write(&d, "b", b"b");
        assert_ne!(
            IntegrityChecker::compute_pin_hash(&exe, &[a.clone(), b.clone()]).unwrap(),
            IntegrityChecker::compute_pin_hash(&exe, &[b, a]).unwrap()
        );
    }
}

#[cfg(test)]
mod self_tests {
    use super::*;
    use std::io::Write;
    use tempfile::NamedTempFile;

    fn exe(bytes: &[u8]) -> NamedTempFile {
        let mut f = NamedTempFile::new().unwrap();
        f.write_all(bytes).unwrap();
        f
    }

    fn checker_with(hash: &str, running: &Path) -> IntegrityChecker {
        IntegrityChecker::new(SolverManifest {
            solvers: [(
                SELF_MANIFEST_KEY.to_string(),
                SolverManifestEntry {
                    version: "test".to_string(),
                    shake3_512: hash.to_string(),
                    // The running binary is checked, wherever the entry
                    // points.
                    path: "/nonexistent/echidna".to_string(),
                    fallback_paths: vec![],
                    components: vec![],
                },
            )]
            .into_iter()
            .collect(),
        })
        .with_self_exe(running.to_path_buf())
    }

    #[tokio::test]
    async fn the_running_binary_is_checked_against_its_pin() {
        let bin = exe(b"echidna build");
        let pin = IntegrityChecker::compute_shake3_512(bin.path()).unwrap();
        let c = checker_with(&pin, bin.path());
        let r = c.verify_self().await;
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].status, IntegrityStatus::Verified);
        assert_eq!(r[0].actual_path.as_deref(), Some(bin.path()));
        assert!(self_integrity_gate(Some(&r)));
    }

    #[tokio::test]
    async fn a_different_running_binary_fails() {
        let bin = exe(b"echidna build");
        let c = checker_with("00", bin.path());
        let r = c.verify_self().await;
        assert_eq!(r[0].status, IntegrityStatus::Tampered);
        assert!(!self_integrity_gate(Some(&r)));
    }

    #[tokio::test]
    async fn a_placeholder_or_absent_entry_fails() {
        let bin = exe(b"echidna build");
        let c = checker_with(PLACEHOLDER_PREFIX, bin.path());
        assert!(!self_integrity_gate(Some(&c.verify_self().await)));

        let none = IntegrityChecker::new(SolverManifest {
            solvers: HashMap::new(),
        })
        .with_self_exe(bin.path().to_path_buf());
        assert!(none.verify_self().await.is_empty());
        assert!(!self_integrity_gate(Some(&none.verify_self().await)));
        assert!(!self_integrity_gate(None));
    }

    /// `integrity pin --solver echidna` pins the running binary.
    #[test]
    fn pinning_echidna_hashes_the_running_binary() {
        let bin = exe(b"echidna build");
        let want = IntegrityChecker::compute_shake3_512(bin.path()).unwrap();
        let c = checker_with(PLACEHOLDER_PREFIX, bin.path());
        let out = c
            .pin_entries(&[SELF_MANIFEST_KEY.to_string()], false)
            .unwrap();
        assert_eq!(
            out[SELF_MANIFEST_KEY],
            PinOutcome::Pinned {
                hash: want,
                path: bin.path().to_path_buf()
            }
        );
    }

    /// The self entry names no prover, so it never counts for an external
    /// prover's gate.
    #[test]
    fn the_self_entry_is_no_prover() {
        assert_eq!(manifest_key_prover(SELF_MANIFEST_KEY), None);
    }
}
