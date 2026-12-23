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

use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};

use crate::diagnostics::KnownFailure;

pub use crate::tools::ScratchDir;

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
    ProfileIdentity, ProgramIdentity, RuntimeIdentity, compute_identities, render_lean_mir_term,
};

pub(crate) fn ensure_outside_dir(target: &Path, forbidden_dir: &Path, label: &str) -> Result<()> {
    let forbidden =
        forbidden_dir.canonicalize().with_context(|| format!("could not resolve {}", forbidden_dir.display()))?;
    let resolved = resolve_nonexistent(target)?;
    if resolved.starts_with(&forbidden) {
        bail!(KnownFailure::conflict(
            format!("{} lies inside the {label} {}", target.display(), forbidden.display()),
            "Choose a path outside it.",
        ));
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
