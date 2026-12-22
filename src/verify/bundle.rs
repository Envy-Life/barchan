//! Portable evidence bundle packaging (`barchan evidence`) and bundle path/layout validation.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};

use super::identities::{CanonicalIdentities, compute_identities_from_loaded};
use super::{LoadedArtifactDir, ensure_outside_dir};
use crate::artifacts::{self, PROVED};
use crate::diagnostics::Stage;
use crate::lang::publish;
use crate::project::{self, Freshness};
use crate::tools::solc::Profile;
use crate::wrapper;

/// JSON schema identifier for portable evidence bundles produced by `barchan evidence`.
pub const EVIDENCE_SCHEMA: &str = "barchan.portable-evidence/1";

/// Inputs for packaging a portable evidence bundle (`barchan evidence`).
pub struct EvidenceOptions<'a> {
    /// Source project directory (standalone `barchan.json` project or in-repo crate).
    pub project_dir: &'a Path,
    /// Optional override for the artifact output root (`--out` on build).
    pub build_out_root: Option<&'a Path>,
    /// Target directory where the new portable evidence bundle will be written.
    pub bundle_dir: &'a Path,
    /// Expected `solc` profile (`default` or `optimized`).
    pub profile: Profile,
    /// Path to pinned `solc` for verifying bytecode reproduction before packaging.
    pub solc: &'a Path,
}

/// Output summary of a packaged portable evidence bundle.
#[derive(Debug, Clone)]
pub struct EvidenceResult {
    /// Path to the created bundle directory.
    pub bundle_dir: PathBuf,
    /// Path to `<bundle_dir>/evidence.json`.
    pub evidence_json_path: PathBuf,
    /// Relative path to copied artifacts inside `bundle_dir` (`artifacts/<crate>`).
    pub artifacts_rel: String,
    /// Computed canonical identities stored in `evidence.json`.
    pub identities: CanonicalIdentities,
    /// Full JSON payload written to `evidence.json`.
    pub evidence_json: Value,
}

/// Packages a current, proved build of `opts.project_dir` into a self-contained portable evidence bundle
/// at `opts.bundle_dir` containing zero absolute paths.
pub fn package_evidence(opts: &EvidenceOptions<'_>) -> Result<EvidenceResult> {
    publish::refuse_program(Stage::Evidence, "evidence", opts.project_dir)?;
    let inspected = project::inspect_target(opts.project_dir, opts.build_out_root, Some(opts.profile), false)?;
    let crate_name = inspected.name;
    let artifact_dir = inspected.artifact_dir;
    let status = inspected.status;
    publish::refuse_program(Stage::Evidence, "evidence", &artifact_dir)?;

    match status.status {
        Freshness::Absent => {
            bail!(
                "no published artifacts at {}; run `barchan build --profile {}` before packaging evidence",
                artifact_dir.display(),
                opts.profile.name()
            );
        }
        Freshness::Stale => {
            let changed = if status.changed_inputs.is_empty() {
                "build.json".to_owned()
            } else {
                status.changed_inputs.join(", ")
            };
            bail!(
                "artifacts at {} are stale (changed: {changed}); run `barchan build --profile {}` before packaging evidence",
                artifact_dir.display(),
                opts.profile.name()
            );
        }
        Freshness::Current => {}
    }

    if status.proof_status.as_deref() != Some(PROVED) {
        bail!(
            "artifacts at {} have proof.status `{}`; only `{PROVED}` builds can be packaged as evidence",
            artifact_dir.display(),
            status.proof_status.as_deref().unwrap_or("unknown")
        );
    }

    let published = artifacts::published(&artifact_dir)?;
    artifacts::require_profile(&artifact_dir, published.profile, opts.profile)?;
    published.check_reproduced(&artifact_dir, opts.solc)?;

    ensure!(
        opts.bundle_dir.symlink_metadata().is_err(),
        "evidence bundle destination {} already exists; choose a fresh --out directory",
        opts.bundle_dir.display()
    );
    ensure_outside_dir(opts.bundle_dir, &artifact_dir, "artifact directory")?;

    let loaded = LoadedArtifactDir::load(&artifact_dir)?;
    ensure!(
        loaded.non_regular.is_empty(),
        "refusing to package non-regular entries in {}: {}",
        artifact_dir.display(),
        loaded.non_regular.join(", ")
    );
    let manifest = loaded
        .manifest()
        .with_context(|| loaded.manifest_err.clone().unwrap_or_else(|| "invalid build.json".to_owned()))?;
    let mir_text = loaded
        .mir_text
        .as_deref()
        .with_context(|| format!("could not read {}", artifact_dir.join("mir.txt").display()))?;

    let identities = compute_identities_from_loaded(
        &loaded,
        manifest,
        &published.export,
        mir_text,
        &published.abi,
        published.wrapper.as_ref(),
        published.profile,
    )?;

    let artifacts_rel = format!("artifacts/{crate_name}");
    let dest_artifacts = opts.bundle_dir.join(&artifacts_rel);
    fs::create_dir_all(&dest_artifacts).with_context(|| format!("could not create {}", dest_artifacts.display()))?;

    let mut artifact_files = BTreeMap::new();
    for (name, file) in &loaded.files {
        let dest = dest_artifacts.join(name);
        fs::write(&dest, &file.bytes).with_context(|| format!("could not write {}", dest.display()))?;
        artifact_files.insert(format!("{artifacts_rel}/{name}"), file.sha256.clone());
    }

    let guard_summary = manifest.get("/proof/guard").cloned().unwrap_or(Value::Null);
    let evidence_json = json!({
        "schema": EVIDENCE_SCHEMA,
        "artifact_dir": artifacts_rel,
        "artifact_files": artifact_files,
        "identities": identities.to_json(),
        "guard": guard_summary,
        "replay": {
            "verify_offline": "barchan verify <project-dir> --evidence <bundle-dir> --no-cache",
            "verify_deployed": "barchan verify <project-dir> --evidence <bundle-dir> --no-cache --rpc-url <rpc-url> --address <0x-contract-address>",
        },
    });

    let evidence_json_path = opts.bundle_dir.join("evidence.json");
    fs::write(&evidence_json_path, artifacts::pretty(&evidence_json))
        .with_context(|| format!("could not write {}", evidence_json_path.display()))?;

    Ok(EvidenceResult {
        bundle_dir: opts.bundle_dir.to_path_buf(),
        evidence_json_path,
        artifacts_rel,
        identities,
        evidence_json,
    })
}

/// Resolves an evidence root directory as either a portable evidence bundle (containing `evidence.json`)
/// or a raw published artifact directory (containing `build.json`), rejecting symlinks and duplicate JSON keys.
pub(crate) fn resolve_evidence_input(evidence_root: &Path) -> Result<(Option<Value>, PathBuf)> {
    let evidence_file = evidence_root.join("evidence.json");
    if let Ok(meta) = evidence_file.symlink_metadata() {
        ensure!(meta.file_type().is_file(), "{} must be a regular file, not a symlink", evidence_file.display());
        let bytes = fs::read(&evidence_file).with_context(|| format!("could not read {}", evidence_file.display()))?;
        let bundle = wrapper::parse_strict_json(&bytes)
            .with_context(|| format!("{} is not valid JSON", evidence_file.display()))?;
        let rel = bundle["artifact_dir"]
            .as_str()
            .with_context(|| format!("{} is missing string field `artifact_dir`", evidence_file.display()))?;
        ensure_no_symlinks_under(evidence_root, rel, "artifact_dir")?;
        let artifact_dir = evidence_root.join(rel);
        let dir_meta = artifact_dir.symlink_metadata().with_context(|| {
            format!("{} points to missing artifact directory {}", evidence_file.display(), artifact_dir.display())
        })?;
        ensure!(dir_meta.file_type().is_dir(), "{} must be a regular directory", artifact_dir.display());
        return Ok((Some(bundle), artifact_dir));
    }
    let build_file = evidence_root.join("build.json");
    if let Ok(meta) = build_file.symlink_metadata() {
        ensure!(meta.file_type().is_file(), "{} must be a regular file, not a symlink", build_file.display());
        return Ok((None, evidence_root.to_path_buf()));
    }
    bail!(
        "{} is neither a portable evidence bundle (missing evidence.json) nor an artifact directory (missing build.json)",
        evidence_root.display()
    );
}

fn ensure_safe_rel_path(rel: &str, field: &str) -> Result<()> {
    ensure!(!rel.is_empty(), "`{field}` cannot be empty");
    let mut has_normal = false;
    for comp in Path::new(rel).components() {
        match comp {
            Component::Normal(_) => has_normal = true,
            Component::CurDir => {}
            Component::Prefix(_) | Component::RootDir | Component::ParentDir => {
                bail!("`{field}` (`{rel}`) must be a safe relative path inside the bundle");
            }
        }
    }
    ensure!(has_normal, "`{field}` (`{rel}`) must name a path inside the bundle");
    Ok(())
}

/// Verifies that `rel` is a safe relative path under `root` whose components contain no symlinks and
/// stay within `root`.
pub(crate) fn ensure_no_symlinks_under(root: &Path, rel: &str, field: &str) -> Result<()> {
    ensure_safe_rel_path(rel, field)?;
    let mut cur = root.to_path_buf();
    for comp in Path::new(rel).components() {
        if let Component::Normal(part) = comp {
            cur.push(part);
            let meta =
                cur.symlink_metadata().with_context(|| format!("missing bundle path `{rel}` at {}", cur.display()))?;
            ensure!(!meta.file_type().is_symlink(), "`{field}` (`{rel}`) traverses symlink {}", cur.display());
        }
    }
    let canon = cur.canonicalize().with_context(|| format!("could not resolve {}", cur.display()))?;
    ensure!(canon.starts_with(root), "`{field}` (`{rel}`) escapes bundle root {}", root.display());
    Ok(())
}

/// Checks that a portable evidence bundle contains no stray files, symlinks, or subdirectories at the
/// bundle root or in intermediate directories outside `evidence.json` and `rel_artifact_dir`.
pub(crate) fn find_bundle_stray_entries(evidence_root: &Path, rel_artifact_dir: &str) -> Result<Vec<String>> {
    ensure_safe_rel_path(rel_artifact_dir, "artifact_dir")?;
    let parts: Vec<String> = Path::new(rel_artifact_dir)
        .components()
        .filter_map(|c| match c {
            Component::Normal(p) => Some(p.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect();
    ensure!(!parts.is_empty(), "`artifact_dir` (`{rel_artifact_dir}`) cannot point to the bundle root");

    let mut stray = Vec::new();
    let mut cur = evidence_root.to_path_buf();
    let mut prefix = String::new();

    for (depth, expected_dir) in parts.iter().enumerate() {
        for entry in fs::read_dir(&cur).with_context(|| format!("could not read {}", cur.display()))? {
            let entry = entry.with_context(|| format!("could not read entry in {}", cur.display()))?;
            let name = entry.file_name().to_string_lossy().into_owned();
            let ft = entry.file_type().with_context(|| format!("could not inspect {}", entry.path().display()))?;
            let allowed = if depth == 0 && name == "evidence.json" {
                ft.is_file()
            } else if name == *expected_dir {
                ft.is_dir()
            } else {
                false
            };
            if !allowed {
                let rel_entry = if prefix.is_empty() { name } else { format!("{prefix}/{name}") };
                stray.push(rel_entry);
            }
        }
        cur.push(expected_dir);
        if prefix.is_empty() {
            prefix.push_str(expected_dir);
        } else {
            prefix.push('/');
            prefix.push_str(expected_dir);
        }
    }

    stray.sort();
    Ok(stray)
}
