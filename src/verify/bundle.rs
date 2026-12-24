//! Portable evidence bundle packaging (`barchan evidence`) and bundle path/layout validation.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};

use super::ensure_outside_dir;
use super::identities::{CanonicalIdentities, compute_identities_from_loaded};
use crate::artifacts::{self, LoadedArtifactDir, LoadedFile, PROVED, Published};
use crate::diagnostics::KnownFailure;
use crate::inputs;
use crate::lang::publish::UNPROVED;
use crate::project::{self, Freshness};
use crate::tools::solc::Profile;
use crate::workspace::lock;
use crate::wrapper;

mod program;

pub use program::{PROGRAM_EVIDENCE_SCHEMA, SPEC_FILE};
pub(super) use program::{Packaged, read_spec};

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
    /// For a program, a proof of its specification saved by `verification/spec.sh --save`.
    pub proof: Option<&'a Path>,
}

/// Output summary of a packaged portable evidence bundle.
#[derive(Debug, Clone)]
pub struct EvidenceResult {
    /// Path to the created bundle directory.
    pub bundle_dir: PathBuf,
    /// Path to `<bundle_dir>/evidence.json`.
    pub evidence_json_path: PathBuf,
    /// Labels and values that describe the evidence to a person.
    pub summary: Vec<(&'static str, String)>,
    /// Full JSON payload written to `evidence.json`.
    pub evidence_json: Value,
}

/// Packages a current, proved build of `opts.project_dir` into a self-contained portable evidence bundle
/// at `opts.bundle_dir` containing zero absolute paths.
pub fn package_evidence(opts: &EvidenceOptions<'_>) -> Result<EvidenceResult> {
    let is_program = wrapper::is_program(opts.project_dir)?;
    ensure!(
        is_program || opts.proof.is_none(),
        KnownFailure::config(
            format!(
                "--proof packages a proof of a program's {SPEC_FILE}, and {} is not a program",
                opts.project_dir.display()
            ),
            "Leave out --proof. `barchan verify` proves a plan or a pure contract without a saved proof.",
        )
    );
    let dir = project::canonical_dir(opts.project_dir)?;
    let names = if is_program { inputs::program_files(&dir)?.names } else { BTreeSet::new() };
    let locked = lock::require(&dir, None, names.iter().map(String::as_str))?;
    let inspected = project::inspect_target(opts.project_dir, opts.build_out_root, Some(opts.profile), false)?;
    let crate_name = inspected.name;
    let artifact_dir = inspected.artifact_dir;
    let status = inspected.status;

    let build = format!("Run `barchan build --profile {}`, then package its evidence.", opts.profile);
    match status.status {
        Freshness::Absent => {
            bail!(KnownFailure::conflict(format!("no published artifacts at {}", artifact_dir.display()), build));
        }
        Freshness::Stale => {
            // It fails with what is wrong, if this version can't read the build at all.
            artifacts::read_digests(&artifact_dir)?;
            if status.changed_inputs.as_slice() == ["profile"]
                && let Ok(manifest) = project::load_build_json(&artifact_dir)
                && let Ok(built_profile) = artifacts::profile_of(&manifest)
                && built_profile != opts.profile
            {
                bail!(KnownFailure::conflict(
                    format!(
                        "artifacts at {} hold a `{built_profile}` build while `--profile {}` was requested",
                        artifact_dir.display(),
                        opts.profile
                    ),
                    format!(
                        "Run `barchan evidence --profile {built_profile}` to package the existing build, or \
                         `barchan build --profile {}` first.",
                        opts.profile
                    ),
                ));
            }
            let changed = if status.changed_inputs.is_empty() {
                "build.json".to_owned()
            } else {
                status.changed_inputs.join(", ")
            };
            bail!(KnownFailure::conflict(
                format!("artifacts at {} are stale (changed: {changed})", artifact_dir.display()),
                build,
            ));
        }
        Freshness::Current => {}
    }
    locked.admit(&artifacts::recorded_source_inputs(&project::load_build_json(&artifact_dir)?))?;

    // A program without items is `unproved`: Rattle had nothing to prove.
    let without_items = is_program && status.proof_status.as_deref() == Some(UNPROVED);
    if status.proof_status.as_deref() != Some(PROVED) && !without_items {
        bail!(KnownFailure::conflict(
            format!(
                "artifacts at {} have proof.status `{}`; only `{PROVED}` builds can be packaged as evidence",
                artifact_dir.display(),
                status.proof_status.as_deref().unwrap_or("unknown")
            ),
            build,
        ));
    }

    ensure!(
        opts.bundle_dir.symlink_metadata().is_err(),
        KnownFailure::conflict(
            format!("evidence bundle destination {} already exists", opts.bundle_dir.display()),
            "Choose a fresh --out directory.",
        )
    );
    ensure_outside_dir(opts.bundle_dir, &artifact_dir, "artifact directory")?;
    if is_program {
        return program::package(opts, &crate_name, &artifact_dir);
    }

    let loaded = LoadedArtifactDir::load(&artifact_dir)?;
    let published = Published::from_loaded(&loaded)?;
    artifacts::require_profile(&artifact_dir, published.profile, opts.profile)?;
    published.check_reproduced(opts.solc)?;
    require_regular(&artifact_dir, &loaded.non_regular)?;
    let manifest = loaded.manifest().expect("`from_loaded` read it");
    let mir_text = loaded
        .file_text("mir.txt")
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
    let artifact_files = write_files(opts.bundle_dir, &artifacts_rel, &loaded.files)?;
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

    let CanonicalIdentities { program, profile, runtime, .. } = &identities;
    let summary = vec![
        ("program", format!("{} (mir sha256 {})", program.crate_name, program.mir_export_sha256)),
        ("profile", profile.name.clone()),
        ("runtime", format!("{} bytes (sha256 {})", runtime.runtime_len, runtime.runtime_bytes_sha256)),
    ];
    finish(opts, summary, evidence_json)
}

/// Writes `evidence.json`, the last file of a bundle.
fn finish(
    opts: &EvidenceOptions<'_>,
    summary: Vec<(&'static str, String)>,
    evidence_json: Value,
) -> Result<EvidenceResult> {
    let evidence_json_path = opts.bundle_dir.join("evidence.json");
    fs::write(&evidence_json_path, artifacts::pretty(&evidence_json))
        .with_context(|| format!("could not write {}", evidence_json_path.display()))?;

    Ok(EvidenceResult { bundle_dir: opts.bundle_dir.to_path_buf(), evidence_json_path, summary, evidence_json })
}

fn require_regular(dir: &Path, non_regular: &[String]) -> Result<()> {
    ensure!(
        non_regular.is_empty(),
        KnownFailure::conflict(
            format!("refusing to package non-regular entries in {}: {}", dir.display(), non_regular.join(", ")),
            "Remove the links and directories that no build put there.",
        )
    );
    Ok(())
}

/// Writes `files` to `<bundle_dir>/<rel>/` and returns their digests by path in the bundle.
pub(super) fn write_files(
    bundle_dir: &Path,
    rel: &str,
    files: &BTreeMap<String, LoadedFile>,
) -> Result<BTreeMap<String, String>> {
    let dir = bundle_dir.join(rel);
    fs::create_dir_all(&dir).with_context(|| format!("could not create {}", dir.display()))?;
    let mut digests = BTreeMap::new();
    for (name, file) in files {
        let dest = dir.join(name);
        fs::write(&dest, &file.bytes).with_context(|| format!("could not write {}", dest.display()))?;
        digests.insert(format!("{rel}/{name}"), file.sha256.clone());
    }
    Ok(digests)
}

/// Resolves an evidence root directory as either a portable evidence bundle (containing `evidence.json`)
/// or a raw published artifact directory (containing `build.json`), rejecting symlinks and duplicate JSON keys.
/// Returns the canonical root, the bundle's `evidence.json` and the artifact directory.
pub(crate) fn resolve_evidence_input(path: &Path) -> Result<(PathBuf, Option<Value>, PathBuf)> {
    let resolve = || {
        let root = path.canonicalize()?;
        let (bundle, artifact_dir) = resolve_in(&root)?;
        Ok((root, bundle, artifact_dir))
    };
    resolve().map_err(|e: anyhow::Error| {
        e.context(KnownFailure::config(
            format!("cannot read evidence from {}", path.display()),
            "Pass a bundle that `barchan evidence` wrote, or the artifact directory of a build.",
        ))
    })
}

/// `resolve_evidence_input` for a canonical path, without the root in the result.
fn resolve_in(evidence_root: &Path) -> Result<(Option<Value>, PathBuf)> {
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

/// A file or directory at a bundle's root besides `evidence.json` and the artifacts.
pub(super) enum RootEntry {
    File(&'static str),
    Dir(&'static str),
}

/// Checks that a portable evidence bundle contains no stray files, symlinks, or subdirectories at the
/// bundle root or in intermediate directories outside `evidence.json`, `root_extra` and `rel_artifact_dir`.
pub(super) fn find_bundle_stray_entries(
    evidence_root: &Path,
    rel_artifact_dir: &str,
    root_extra: &[RootEntry],
) -> Result<Vec<String>> {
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
                depth == 0
                    && root_extra.iter().any(|e| match e {
                        RootEntry::File(f) => *f == name && ft.is_file(),
                        RootEntry::Dir(d) => *d == name && ft.is_dir(),
                    })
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

#[cfg(test)]
mod tests {
    use std::process::Command;

    use super::*;
    use crate::artifacts::Options;
    use crate::diagnostics::{Category, Stage, classify_error};
    use crate::mir::export;
    use crate::project::ProjectManifest;
    use crate::tools::solc;

    fn write_fake_solc(dir: &Path) -> PathBuf {
        let path = dir.join("fake-solc");
        let script = format!(
            "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then\n  echo \"solc, the solidity compiler commandline interface\"\n  echo \"Version: {}.Linux.g++\"\n  exit 0\nfi\ncat >/dev/null\necho '{{\"contracts\":{{\"counter.yul\":{{\"Counter\":{{\"evm\":{{\"bytecode\":{{\"object\":\"60016000\"}},\"deployedBytecode\":{{\"object\":\"6000\"}}}}}}}}}}}}'\n",
            solc::VERSION
        );
        // A child writes it, so no process that another test thread starts can hold it open ("Text file busy").
        let write = "printf %s \"$2\" > \"$1\" && chmod 755 \"$1\"";
        let status = Command::new("sh").args(["-c", write, "sh"]).arg(&path).arg(script).status().unwrap();
        assert!(status.success());
        path
    }

    #[test]
    fn package_evidence_explains_profile_mismatch_with_both_commands() {
        let tmp = tempfile::tempdir().unwrap();
        let proj = tmp.path().join("counter");
        project::init(&proj, None).unwrap();
        let manifest = ProjectManifest::load(&proj).unwrap();
        let fake_solc = write_fake_solc(tmp.path());

        let mir_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/real-counter.txt");
        let mir_text = fs::read_to_string(mir_path).unwrap();
        let parsed = export::parse(&mir_text).unwrap();
        let inputs = project::expected_source_inputs(&proj, &manifest).unwrap();
        let out_root = proj.join(&manifest.out);

        artifacts::build(
            &Options {
                export: &parsed,
                export_bytes: mir_text.as_bytes(),
                out_root: &out_root,
                solc: &fake_solc,
                profile: Profile::Optimized,
                proof: json!({ "status": PROVED }),
                inputs,
            },
            None,
        )
        .unwrap();

        let err = package_evidence(&EvidenceOptions {
            project_dir: &proj,
            build_out_root: None,
            bundle_dir: &tmp.path().join("bundle"),
            profile: Profile::Default,
            solc: &fake_solc,
            proof: None,
        })
        .unwrap_err();
        let d = classify_error(Stage::Evidence, &err);

        assert_eq!((d.category, d.stage), (Category::ArtifactConflict, Stage::Evidence));
        assert!(d.message.contains("hold a `optimized` build"), "{d:?}");
        assert!(d.message.contains("`--profile default` was requested"), "{d:?}");
        assert!(d.next_action.contains("barchan evidence --profile optimized"), "{d:?}");
        assert!(d.next_action.contains("barchan build --profile default"), "{d:?}");
    }
}
