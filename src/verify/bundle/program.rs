//! The evidence bundle of a program (RFC 0033): its build, its specification and, if there is one, a saved proof.
//!
//! ```text
//! evidence.json   the digests of everything below
//! SPEC            the author's specification
//! artifacts/<name>/
//! proof/          what `verification/spec.sh --save` wrote
//! ```

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use super::{EvidenceOptions, EvidenceResult, RootEntry, finish, require_regular, write_files};
use crate::artifacts::{self, LoadedArtifactDir, LoadedFile, read_flat_dir, sha256_hex};
use crate::diagnostics::{Category, Diagnostic, Stage};
use crate::lang::publish;
use crate::verify::claims::outside_specifications;
use crate::verify::identities::program_identities;
use crate::wrapper::{parse_strict_json, present_named};

/// JSON schema identifier for the evidence bundle of a program.
pub const PROGRAM_EVIDENCE_SCHEMA: &str = "barchan.portable-evidence/2";

/// A program's specification, beside `contract.barchan`.
pub const SPEC_FILE: &str = "SPEC";

/// The schema of the `proof.json` that `verification/spec.sh --save` writes and replays.
const PROOF_SCHEMA: &str = "barchan.spec-proof/2";

/// The saved proof's directory in a bundle.
const PROOF_DIR: &str = "proof";

pub(super) fn package(opts: &EvidenceOptions<'_>, name: &str, artifact_dir: &Path) -> Result<EvidenceResult> {
    let published = publish::published(artifact_dir)?;
    artifacts::require_profile(artifact_dir, published.profile, opts.profile)?;
    published.check_reproduced(opts.solc)?;
    let loaded = LoadedArtifactDir::load(artifact_dir)?;
    require_regular(artifact_dir, &loaded.non_regular)?;
    let manifest = loaded.manifest().context("build.json was readable a moment ago")?;
    let identities = program_identities(&loaded, manifest, &published)?;
    let spec = read_spec(opts.project_dir)?;
    let proof = opts.proof.map(|dir| read_proof(dir, spec.as_deref(), &loaded)).transpose().map_err(|e| {
        Diagnostic::new(
            Category::ConfigError,
            Stage::Evidence,
            format!("{e:#}"),
            "Save a proof of this build with `verification/spec.sh <artifact-dir> --spec <project>/SPEC --save <dir>`.",
        )
    })?;

    let artifacts_rel = format!("artifacts/{name}");
    let artifact_files = write_files(opts.bundle_dir, &artifacts_rel, &loaded.files)?;
    if let Some(spec) = &spec {
        let dest = opts.bundle_dir.join(SPEC_FILE);
        fs::write(&dest, spec).with_context(|| format!("could not write {}", dest.display()))?;
    }
    let proof_files = proof.map(|files| write_files(opts.bundle_dir, PROOF_DIR, &files)).transpose()?;

    // Only a bundle with a proof can promise that Lean checks one: without it, `verify` searches and may find none.
    let verify = "barchan verify <project-dir> --evidence <bundle-dir> --no-cache";
    let verify = if proof_files.is_some() { format!("{verify} --require-lean-proof") } else { verify.to_owned() };
    let evidence_json = json!({
        "schema": PROGRAM_EVIDENCE_SCHEMA,
        "artifact_dir": artifacts_rel,
        "artifact_files": artifact_files,
        "specification": specification(spec.as_deref()),
        "proof_files": proof_files,
        "identities": identities,
        "guard": manifest.get("/proof/guard"),
        "replay": {
            "verify_offline": verify,
            "verify_deployed": format!("{verify} --rpc-url <rpc-url> --address <0x-contract-address>"),
        },
    });
    let digest = spec.as_deref().map(sha256_hex);
    let no_proof = if digest.is_none() {
        format!("none (without a {SPEC_FILE} there is nothing to prove)")
    } else if let Some(reason) = outside_specifications(&published.program) {
        format!("none (no {SPEC_FILE} can describe this contract: {reason})")
    } else {
        "none (`barchan verify` will search for one)".to_owned()
    };
    let summary = vec![
        ("program", format!("{} ({})", published.name, published.program.name)),
        ("profile", published.profile.name().to_owned()),
        ("runtime", format!("{} bytes (sha256 {})", published.runtime.len(), sha256_hex(&published.runtime))),
        (
            "spec",
            digest.map_or_else(
                || format!("none (the project has no {SPEC_FILE}, so no theorem can be checked)"),
                |d| format!("{SPEC_FILE} (sha256 {d})"),
            ),
        ),
        ("proof", proof_files.map_or_else(|| no_proof, |f| format!("{} files in {PROOF_DIR}/", f.len()))),
    ];
    finish(opts, summary, evidence_json)
}

/// The specification of the program in `project_dir`, if it has one.
pub(in crate::verify) fn read_spec(project_dir: &Path) -> Result<Option<Vec<u8>>> {
    if !present_named(project_dir, SPEC_FILE)? {
        return Ok(None);
    }
    let path = project_dir.join(SPEC_FILE);
    fs::read(&path).map(Some).with_context(|| format!("could not read {}", path.display()))
}

fn specification(spec: Option<&[u8]>) -> Value {
    spec.map_or(Value::Null, |s| json!({ "file": SPEC_FILE, "sha256": sha256_hex(s) }))
}

/// Reads a saved proof, and fails unless it is complete and of this specification and build. Only Lean can tell whether
/// it is right.
fn read_proof(dir: &Path, spec: Option<&[u8]>, loaded: &LoadedArtifactDir) -> Result<BTreeMap<String, LoadedFile>> {
    let spec = spec.with_context(|| format!("--proof needs the project's {SPEC_FILE}, which does not exist"))?;
    let (files, non_regular) = read_flat_dir(dir)?;
    require_regular(dir, &non_regular)?;
    let head = files.get("proof.json").with_context(|| {
        format!("{} has no proof.json; pass a directory that `verification/spec.sh --save` wrote", dir.display())
    })?;
    let head = parse_strict_json(&head.bytes).with_context(|| format!("{}/proof.json is invalid", dir.display()))?;
    ensure!(
        head["schema"] == PROOF_SCHEMA,
        "{}/proof.json has schema {}, expected {PROOF_SCHEMA:?}",
        dir.display(),
        head["schema"]
    );
    let spec_sha256 = sha256_hex(spec);
    for (field, what, actual) in [
        ("spec_sha256", "another specification", Some(&spec_sha256)),
        ("runtime_bytes_sha256", "other runtime bytes", loaded.runtime.as_ref().map(|c| &c.sha256)),
        ("creation_bytes_sha256", "other creation bytes", loaded.creation.as_ref().map(|c| &c.sha256)),
    ] {
        ensure!(head[field].as_str() == actual.map(String::as_str), "the proof in {} is for {what}", dir.display());
    }
    let parts = |kind: &str, field: &str| -> Result<Vec<String>> {
        let count = head[field].as_u64().filter(|n| (1..=4096).contains(n));
        let count = count.with_context(|| format!("{}/proof.json has no valid `{field}`", dir.display()))?;
        Ok((0..count).map(|i| format!("{kind}{i}.part")).chain([format!("{kind}.split")]).collect())
    };
    let mut expected = vec!["proof.json".to_owned()];
    expected.extend(parts("Create", "create_parts")?);
    expected.extend(parts("Call", "call_parts")?);
    expected.sort();
    ensure!(files.keys().eq(expected.iter()), "{} does not hold exactly the files of its proof.json", dir.display());
    Ok(files)
}

/// What a program's bundle holds besides the build. Reading it checks nothing: `check` does.
pub(in crate::verify) struct Packaged {
    pub(in crate::verify) spec: Option<Vec<u8>>,
    pub(in crate::verify) proof: Option<SavedProof>,
}

/// The entries of the saved proof's directory.
pub(in crate::verify) struct SavedProof {
    pub(in crate::verify) files: BTreeMap<String, LoadedFile>,
    non_regular: Vec<String>,
}

impl Packaged {
    pub(in crate::verify) fn read(evidence_root: &Path) -> Result<Packaged> {
        let kind = |name: &str| evidence_root.join(name).symlink_metadata().map(|m| m.file_type()).ok();
        let spec = if kind(SPEC_FILE).is_some_and(|t| t.is_file()) { read_spec(evidence_root)? } else { None };
        let proof = if kind(PROOF_DIR).is_some_and(|t| t.is_dir()) {
            let (files, non_regular) = read_flat_dir(&evidence_root.join(PROOF_DIR))?;
            Some(SavedProof { files, non_regular })
        } else {
            None
        };
        Ok(Packaged { spec, proof })
    }

    /// The bundle's root entries, if evidence.json accounts for them.
    pub(in crate::verify) fn root_entries(bundle: &Value) -> Vec<RootEntry> {
        let mut entries = vec![];
        if !bundle["specification"].is_null() {
            entries.push(RootEntry::File(SPEC_FILE));
        }
        if !bundle["proof_files"].is_null() {
            entries.push(RootEntry::Dir(PROOF_DIR));
        }
        entries
    }

    /// Fails unless the specification and the proof files have exactly the digests in evidence.json.
    pub(in crate::verify) fn check(&self, bundle: &Value) -> Result<()> {
        ensure!(
            bundle["specification"] == specification(self.spec.as_deref()),
            "the bundle's {SPEC_FILE} does not match its digest in evidence.json"
        );
        let digests = match &self.proof {
            None => Value::Null,
            Some(SavedProof { files, non_regular }) => {
                ensure!(non_regular.is_empty(), "{PROOF_DIR}/ holds non-regular entries: {}", non_regular.join(", "));
                files.iter().map(|(name, f)| (format!("{PROOF_DIR}/{name}"), f.sha256.as_str())).collect()
            }
        };
        ensure!(
            bundle["proof_files"] == digests,
            "the files in {PROOF_DIR}/ do not match their digests in evidence.json"
        );
        Ok(())
    }
}
