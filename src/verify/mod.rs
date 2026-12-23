//! Portable verification evidence packaging (`barchan evidence`) and independent multi-claim
//! verification (`barchan verify`) for RFC 0026.
//!
//! A reviewer starts from committed project sources and a portable evidence bundle (or raw artifact
//! directory) and independently checks seven distinct claims without trusting manifest assertions or
//! matching file hashes alone:
//!
//! 1. `artifact_integrity`: manifest schema, file set, SHA-256 digests, known profile, and bundle identity match.
//! 2. `source_proof`: fresh Rattle proof in an isolated Bazel workspace (honoring `--no-cache`) and
//!    committed source input correspondence.
//! 3. `verdict_mir_correspondence`: byte-for-byte agreement between fresh Rattle verdict `verified_mir` / `mir.txt`
//!    and claimed artifacts, plus the explicit op-by-op mapping from `mir.txt` to Lean `AutoMir.Stmt` terms.
//! 4. `guard_proof`: freshly generated and Rattle-proved EVM guard crate matching claimed `proof.guard`.
//! 5. `artifact_reproduction`: independent ABI, wrapper/config, Yul, and pinned `solc` recompilation under the
//!    declared profile, distinguishing `PROFILE_MISMATCH` from runtime/creation/Yul/ABI/config mismatches.
//! 6. `lean_runtime_proof`: execution of `verification/check.sh` with kernel replay and standard-axiom auditing.
//! 7. `deployment_check`: byte-for-byte comparison against live `eth_getCode` bytecode on Anvil (or hex file).
//!
//! For a program (RFC 0033), claims 2 to 4 are about the Rattle items it imports, and `lean_runtime_proof` runs
//! `verification/spec.sh` with the reviewer's own `SPEC`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use serde_json::Value;

use crate::artifacts::{self, sha256_hex};
pub use crate::tools::ScratchDir;
use crate::tools::solc::Profile;
use crate::wrapper;

mod bundle;
mod claims;
mod identities;

pub use bundle::{
    EVIDENCE_SCHEMA, EvidenceOptions, EvidenceResult, PROGRAM_EVIDENCE_SCHEMA, SPEC_FILE, package_evidence,
};
pub use claims::{
    CLAIM_NAMES, ClaimOutcome, ClaimStatus, DeploymentTarget, VERIFICATION_SCHEMA, VerifyOptions, VerifyReport,
    first_diff_offset, format_human_summary, parse_check_sh_mismatch, remove_old_report, verify,
};
pub use identities::{
    AbiEndpointIdentity, AbiIdentity, CanonicalIdentities, ConfigurationIdentity, LeanMirTranslation, MirLeanMapping,
    ProfileIdentity, ProgramIdentity, RuntimeIdentity, compute_identities, hash_source_inputs, render_lean_mir_term,
};

/// Typed read-only accessor over a strictly parsed `build.json` manifest.
#[derive(Clone, Copy)]
pub(crate) struct ClaimedManifest<'a>(pub(crate) &'a Value);

impl<'a> ClaimedManifest<'a> {
    pub(crate) fn value(self) -> &'a Value {
        self.0
    }

    pub(crate) fn str(self, pointer: &str) -> Option<&'a str> {
        self.0.pointer(pointer).and_then(Value::as_str)
    }

    pub(crate) fn get(self, pointer: &str) -> Option<&'a Value> {
        self.0.pointer(pointer)
    }

    pub(crate) fn outputs(self) -> Option<&'a serde_json::Map<String, Value>> {
        self.0.get("outputs").and_then(Value::as_object)
    }

    pub(crate) fn profile(self) -> Result<Profile> {
        artifacts::profile_of(self.0)
    }
}

/// One regular file loaded from an artifact directory with its precomputed SHA-256 digest.
pub(crate) struct LoadedFile {
    pub(crate) bytes: Vec<u8>,
    pub(crate) sha256: String,
}

/// Single-pass snapshot of an artifact directory: regular-file check, raw bytes, SHA-256 digests,
/// strictly parsed `build.json`, and decoded `mir.txt`/`runtime.hex`/`creation.hex`.
pub(crate) struct LoadedArtifactDir {
    pub(crate) dir: PathBuf,
    pub(crate) files: BTreeMap<String, LoadedFile>,
    pub(crate) non_regular: Vec<String>,
    pub(crate) manifest: Option<Value>,
    pub(crate) manifest_err: Option<String>,
    pub(crate) mir_text: Option<String>,
    pub(crate) runtime_bytes: Option<Vec<u8>>,
    pub(crate) runtime_bytes_sha256: Option<String>,
    pub(crate) creation_bytes: Option<Vec<u8>>,
    pub(crate) creation_bytes_sha256: Option<String>,
}

impl LoadedArtifactDir {
    /// Reads every regular file in `dir` once, recording any non-regular entries (symlinks or subdirectories)
    /// without following symlinks, strictly parsing `build.json`, and hex-decoding bytecode files.
    pub(crate) fn load(dir: &Path) -> Result<Self> {
        let (files, non_regular) = read_flat_dir(dir)?;

        let (manifest, manifest_err) = match files.get("build.json") {
            Some(f) => match wrapper::parse_strict_json(&f.bytes) {
                Ok(v) => (Some(v), None),
                Err(e) => (None, Some(format!("{}/build.json is not valid JSON: {e:#}", dir.display()))),
            },
            None => {
                let reason = if non_regular.iter().any(|n| n == "build.json") {
                    format!("{}/build.json must be a regular file, not a symlink or directory", dir.display())
                } else {
                    format!("missing {}/build.json", dir.display())
                };
                (None, Some(reason))
            }
        };

        let mir_text = files.get("mir.txt").and_then(|f| std::str::from_utf8(&f.bytes).ok()).map(ToOwned::to_owned);
        let runtime_bytes =
            files.get("runtime.hex").and_then(|f| decode_hex_file(&f.bytes, &dir.join("runtime.hex")).ok());
        let runtime_bytes_sha256 = runtime_bytes.as_deref().map(sha256_hex);
        let creation_bytes =
            files.get("creation.hex").and_then(|f| decode_hex_file(&f.bytes, &dir.join("creation.hex")).ok());
        let creation_bytes_sha256 = creation_bytes.as_deref().map(sha256_hex);

        Ok(Self {
            dir: dir.to_path_buf(),
            files,
            non_regular,
            manifest,
            manifest_err,
            mir_text,
            runtime_bytes,
            runtime_bytes_sha256,
            creation_bytes,
            creation_bytes_sha256,
        })
    }

    pub(crate) fn manifest(&self) -> Option<ClaimedManifest<'_>> {
        self.manifest.as_ref().map(ClaimedManifest)
    }

    pub(crate) fn file(&self, name: &str) -> Option<&LoadedFile> {
        self.files.get(name)
    }

    pub(crate) fn file_bytes(&self, name: &str) -> Option<&[u8]> {
        self.files.get(name).map(|f| f.bytes.as_slice())
    }

    pub(crate) fn file_sha256(&self, name: &str) -> Option<&str> {
        self.files.get(name).map(|f| f.sha256.as_str())
    }

    pub(crate) fn file_text(&self, name: &str) -> Option<&str> {
        self.files.get(name).and_then(|f| std::str::from_utf8(&f.bytes).ok())
    }
}

/// Reads every regular file in `dir` once, and names its other entries, without following symlinks.
pub(crate) fn read_flat_dir(dir: &Path) -> Result<(BTreeMap<String, LoadedFile>, Vec<String>)> {
    let mut files = BTreeMap::new();
    let mut non_regular = Vec::new();
    for entry in fs::read_dir(dir).with_context(|| format!("could not read {}", dir.display()))? {
        let entry = entry.with_context(|| format!("could not read entry in {}", dir.display()))?;
        let name = entry.file_name().to_string_lossy().into_owned();
        let ft = entry.file_type().with_context(|| format!("could not inspect {}", entry.path().display()))?;
        if !ft.is_file() {
            non_regular.push(name);
            continue;
        }
        let path = entry.path();
        let bytes = fs::read(&path).with_context(|| format!("could not read {}", path.display()))?;
        let sha256 = sha256_hex(&bytes);
        files.insert(name, LoadedFile { bytes, sha256 });
    }
    non_regular.sort();
    Ok((files, non_regular))
}

pub(crate) fn decode_hex_file(bytes: &[u8], path: &Path) -> Result<Vec<u8>> {
    let text = std::str::from_utf8(bytes).with_context(|| format!("{} is not UTF-8", path.display()))?;
    let trimmed = text.trim();
    let hex_body = trimmed.strip_prefix("0x").unwrap_or(trimmed);
    ensure!(
        !hex_body.starts_with("0x") && !hex_body.starts_with("0X"),
        "{} has a duplicate `0x` prefix",
        path.display()
    );
    hex::decode(hex_body).with_context(|| format!("{} is not valid hex", path.display()))
}

pub(crate) fn ensure_outside_dir(target: &Path, forbidden_dir: &Path, label: &str) -> Result<()> {
    let forbidden =
        forbidden_dir.canonicalize().with_context(|| format!("could not resolve {}", forbidden_dir.display()))?;
    let resolved = resolve_nonexistent(target)?;
    if resolved.starts_with(&forbidden) {
        bail!("{} lies inside the {label} {}; choose a path outside it", target.display(), forbidden.display());
    }
    Ok(())
}

fn resolve_nonexistent(path: &Path) -> Result<PathBuf> {
    if path.exists() {
        return path.canonicalize().with_context(|| format!("could not resolve {}", path.display()));
    }
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir().context("could not determine current working directory")?.join(path)
    };
    let mut parts = Vec::new();
    let mut cur = abs.as_path();
    while !cur.exists() {
        let Some(name) = cur.file_name() else { break };
        parts.push(name.to_os_string());
        let Some(parent) = cur.parent() else { break };
        cur = parent;
    }
    let mut base = cur.canonicalize().unwrap_or_else(|_| cur.to_path_buf());
    for part in parts.into_iter().rev() {
        base.push(part);
    }
    Ok(base)
}
