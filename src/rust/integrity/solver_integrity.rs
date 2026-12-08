// SPDX-License-Identifier: MPL-2.0

//! Solver binary integrity verification using SHAKE3-512 and BLAKE3
//!
//! Verifies solver binaries at startup and periodically during runtime
//! to detect tampering. Uses SHAKE3-512 (FIPS 202) for provenance hashing
//! and BLAKE3 for fast runtime re-verification.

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
    /// SHAKE3-512 hash of the binary (hex-encoded)
    pub shake3_512: String,
    /// Primary path to the solver binary
    pub path: String,
    /// Fallback paths if primary path is not found
    #[serde(default)]
    pub fallback_paths: Vec<String>,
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
    /// Computed BLAKE3 hash (for fast re-verification)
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
    /// BLAKE3 hashes for fast runtime re-verification
    blake3_cache: Arc<RwLock<HashMap<String, String>>>,
}

impl IntegrityChecker {
    /// Create a new integrity checker from a manifest file
    pub fn from_manifest_file(path: &Path) -> Result<Self> {
        let content = super::io::bounded_read_config(path)
            .with_context(|| format!("Failed to read solver manifest: {}", path.display()))?;
        let manifest: SolverManifest =
            toml::from_str(&content).with_context(|| "Failed to parse solver manifest TOML")?;

        Ok(Self {
            manifest,
            reports: Arc::new(RwLock::new(HashMap::new())),
            blake3_cache: Arc::new(RwLock::new(HashMap::new())),
        })
    }

    /// Create a new integrity checker from a manifest struct
    pub fn new(manifest: SolverManifest) -> Self {
        Self {
            manifest,
            reports: Arc::new(RwLock::new(HashMap::new())),
            blake3_cache: Arc::new(RwLock::new(HashMap::new())),
        }
    }

    /// Compute SHAKE3-512 hash of a file (64-byte output, hex-encoded)
    pub fn compute_shake3_512(path: &Path) -> Result<String> {
        use tiny_keccak::{Hasher, Shake};

        let data = std::fs::read(path)
            .with_context(|| format!("Failed to read file for hashing: {}", path.display()))?;

        let mut hasher = Shake::v256();
        hasher.update(&data);

        let mut output = [0u8; 64]; // 512 bits = 64 bytes
        hasher.squeeze(&mut output);

        Ok(hex_encode(&output))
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
        let actual_path = match Self::find_solver_binary(entry) {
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

        // Check if manifest hash is a placeholder
        if entry.shake3_512.starts_with(PLACEHOLDER_PREFIX) {
            info!(
                "Solver {} has placeholder hash, computing initial hash",
                name
            );

            let shake3 = Self::compute_shake3_512(&actual_path).ok();
            let blake3 = Self::compute_blake3(&actual_path).ok();

            // Cache BLAKE3 for fast re-verification
            if let Some(ref b3) = blake3 {
                let mut cache = self.blake3_cache.write().await;
                cache.insert(name.to_string(), b3.clone());
            }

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
        match Self::compute_shake3_512(&actual_path) {
            Ok(computed) => {
                let blake3_hash = Self::compute_blake3(&actual_path).ok();

                // Cache BLAKE3 for fast re-verification
                if let Some(ref b3) = blake3_hash {
                    let mut cache = self.blake3_cache.write().await;
                    cache.insert(name.to_string(), b3.clone());
                }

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

    /// Fast runtime re-verification using BLAKE3
    /// Returns true if the binary has not changed since last full verification
    pub async fn quick_reverify(&self, solver_name: &str) -> Result<bool> {
        let cache = self.blake3_cache.read().await;
        let cached_hash = cache
            .get(solver_name)
            .ok_or_else(|| anyhow::anyhow!("No cached BLAKE3 hash for solver: {}", solver_name))?
            .clone();
        drop(cache);

        let entry = self
            .manifest
            .solvers
            .get(solver_name)
            .ok_or_else(|| anyhow::anyhow!("Unknown solver: {}", solver_name))?;

        let actual_path = Self::find_solver_binary(entry)
            .ok_or_else(|| anyhow::anyhow!("Solver binary not found: {}", solver_name))?;

        let current_hash = Self::compute_blake3(&actual_path)?;

        if current_hash != cached_hash {
            error!(
                "ALERT: Solver {} binary changed during runtime!",
                solver_name
            );
            Ok(false)
        } else {
            Ok(true)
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

    /// Check if a solver is safe to use (verified or uninitialized)
    pub async fn is_solver_safe(&self, solver_name: &str) -> bool {
        let status = self.get_status(solver_name).await;
        matches!(
            status,
            IntegrityStatus::Verified | IntegrityStatus::Uninitialized | IntegrityStatus::Unchecked
        )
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
            let outcome = match Self::find_solver_binary(entry) {
                None => PinOutcome::NotFound,
                Some(path) => match Self::compute_shake3_512(&path) {
                    Err(e) => PinOutcome::Unreadable {
                        path,
                        error: format!("{e:#}"),
                    },
                    Ok(hash) if entry.shake3_512.starts_with(PLACEHOLDER_PREFIX) => {
                        PinOutcome::Pinned { hash, path }
                    },
                    Ok(hash) if hash == entry.shake3_512 => PinOutcome::Unchanged { path },
                    Ok(hash) if force => PinOutcome::Repinned {
                        old: entry.shake3_512.clone(),
                        hash,
                        path,
                    },
                    Ok(computed) => PinOutcome::Refused {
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
    /// silently ignored by the gate.
    #[test]
    fn every_shipped_manifest_key_names_a_prover() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("config/solver-manifest.toml");
        let text = std::fs::read_to_string(&path).expect("read shipped manifest");
        let manifest: SolverManifest = toml::from_str(&text).expect("parse shipped manifest");
        assert!(!manifest.solvers.is_empty());
        for key in manifest.solvers.keys() {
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
