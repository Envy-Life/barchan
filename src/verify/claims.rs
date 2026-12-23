//! Independent seven-claim verification (`barchan verify`) for RFC 0026.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, TryLockError};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};

use super::bundle::{RootEntry, ensure_no_symlinks_under, find_bundle_stray_entries, resolve_evidence_input};
use super::identities::{
    CanonicalIdentities, MirLeanMapping, compute_identities_from_loaded, hash_source_inputs, recorded_source_inputs,
    render_lean_mir_term,
};
use super::{ClaimedManifest, LoadedArtifactDir, ScratchDir, decode_hex_file, ensure_outside_dir};
use crate::RATTLE_REVISION;
use crate::artifacts::{self, PROVED, sha256_hex};
use crate::codegen;
use crate::diagnostics::{Category, Diagnostic, Stage};
use crate::guard;
use crate::inputs::{self, digest};
use crate::mir::analysis::{self, Model, Shape};
use crate::mir::export::{self, CompilerHash, Export};
use crate::mir::ir::{IntTy, Ty};
use crate::mir::validate::validate_export;
use crate::project::{self, ProjectManifest};
use crate::tools::anvil;
use crate::tools::bazel::{self, Bazel, BuildFailure, CrateDir};
use crate::tools::solc::{self, Profile};
use crate::wrapper::{self, Wrapper, WrapperFile};

mod program;

/// JSON schema identifier for multi-claim verification reports produced by `barchan verify`.
pub const VERIFICATION_SCHEMA: &str = "barchan.verification/1";

/// Ordered names of the seven independent verification claims.
pub const CLAIM_NAMES: [&str; 7] = [
    "artifact_integrity",
    "source_proof",
    "verdict_mir_correspondence",
    "guard_proof",
    "artifact_reproduction",
    "lean_runtime_proof",
    "deployment_check",
];

/// Standard Lean 4 axioms permitted for kernel-checked runtime proofs.
const ALLOWED_LEAN_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// `verification/check.sh` exit-2 mismatch codes that indicate an unsupported program or profile family
/// rather than a proof, kernel, binding, or bytecode integrity failure.
const UNSUPPORTED_LEAN_CODES: [&str; 13] = [
    "UNSUPPORTED_PROGRAM",
    "PROFILE_NOT_PROVED",
    "WRAPPER_MISMATCH",
    "ABI_MISMATCH",
    "MANIFEST_FIELD",
    "MIR_FUNCTION_COUNT",
    "MIR_HEADER",
    "MIR_OP",
    "MIR_CONSTANT",
    "MIR_SHAPE",
    "MIR_SIGNATURE",
    "MIR_TYPE",
    "MIR_LOCALS",
];

/// The `barchan_export` target name built in every crate's `BUILD.bazel`.
const EXPORT_TARGET: &str = "evm";

/// Outcome state of one independent verification claim.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClaimStatus {
    /// The claim was independently checked and established.
    Pass,
    /// The claim was checked (or blocked by a failed prerequisite) and did not hold.
    Fail,
    /// The claim was not checked (for example omitted deployment target or unsupported Lean family).
    Unchecked,
}

impl ClaimStatus {
    /// Stable lowercase spelling used in reports and CLI summaries.
    pub fn as_str(self) -> &'static str {
        match self {
            ClaimStatus::Pass => "pass",
            ClaimStatus::Fail => "fail",
            ClaimStatus::Unchecked => "unchecked",
        }
    }
}

/// Result of evaluating one of the seven independent verification claims.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClaimOutcome {
    /// Pass, fail, or unchecked status.
    pub status: ClaimStatus,
    /// Stable uppercase failure or unchecked reason code (for example `STALE_MIR`, `DEPLOYMENT_CODE_MISMATCH`).
    pub code: Option<String>,
    /// Concise human-readable explanation of what was checked or failed.
    pub detail: String,
    /// Claim-specific structured metadata (hashes, offsets, theorems, axioms, mappings).
    pub details: Value,
}

type ClaimStep<T = ClaimOutcome> = std::result::Result<T, Box<ClaimOutcome>>;

impl ClaimOutcome {
    fn pass(detail: impl Into<String>, details: Value) -> Self {
        Self { status: ClaimStatus::Pass, code: None, detail: detail.into(), details }
    }

    fn fail(code: impl Into<String>, detail: impl Into<String>, details: Value) -> Self {
        Self { status: ClaimStatus::Fail, code: Some(code.into()), detail: detail.into(), details }
    }

    fn unchecked(code: impl Into<String>, detail: impl Into<String>, details: Value) -> Self {
        Self { status: ClaimStatus::Unchecked, code: Some(code.into()), detail: detail.into(), details }
    }

    fn fail_err(code: impl Into<String>, detail: impl Into<String>, details: Value) -> Box<Self> {
        Box::new(Self::fail(code, detail, details))
    }

    fn unchecked_err(code: impl Into<String>, detail: impl Into<String>, details: Value) -> Box<Self> {
        Box::new(Self::unchecked(code, detail, details))
    }

    /// Serializes this claim outcome as JSON.
    pub fn to_json(&self) -> Value {
        json!({
            "status": self.status.as_str(),
            "code": self.code,
            "detail": self.detail,
            "details": self.details,
        })
    }
}

/// Optional live or file-based deployed runtime source for `deployment_check`.
#[derive(Debug, Clone)]
pub enum DeploymentTarget {
    /// Query live installed runtime via JSON-RPC `eth_getCode(address, "latest")`.
    Rpc {
        /// Loopback or target JSON-RPC endpoint URL.
        url: String,
        /// Canonical `0x`-prefixed 40-hex contract address.
        address: String,
    },
    /// Read deployed runtime bytecode from a local hex file.
    CodeFile(PathBuf),
}

/// Configuration for independent multi-claim verification (`barchan verify`).
pub struct VerifyOptions<'a> {
    /// Committed project directory (standalone `barchan.json` project or in-repo crate).
    pub project_dir: &'a Path,
    /// Portable evidence bundle directory (with `evidence.json`) or raw artifact directory (with `build.json`).
    pub evidence_path: &'a Path,
    /// Optional live deployment target or hex bytecode file to compare byte-for-byte.
    pub deployment: Option<DeploymentTarget>,
    /// Disable shared Bazel disk cache (`--disk_cache=`) and use a fresh output base.
    pub no_cache: bool,
    /// Skip the Lean runtime proof check (records `"unchecked"`).
    pub skip_lean: bool,
    /// Fail overall verdict unless `lean_runtime_proof` passes (even for unsupported program families).
    pub require_lean_proof: bool,
    /// Optional path to write the structured `barchan.verification/1` JSON report.
    pub out_report: Option<&'a Path>,
    /// Path to pinned `solc`.
    pub solc: &'a Path,
    /// Path to pinned `bazel`.
    pub bazel: &'a Path,
    /// Optional explicit Bazel `--output_base` directory (used when `!no_cache`).
    pub bazel_output_base: Option<&'a Path>,
    /// Optional explicit `rattle/` Bazel module path.
    pub module: Option<&'a Path>,
    /// Optional explicit `verification/` directory path.
    pub verification: Option<&'a Path>,
}

/// Complete structured outcome of `barchan verify`.
#[derive(Debug, Clone)]
pub struct VerifyReport {
    /// Overall verdict: `true` iff every checked claim passed and every required claim passed.
    pub passed: bool,
    /// Ordered map of the 7 independent claim outcomes.
    pub claims: BTreeMap<&'static str, ClaimOutcome>,
    /// Recomputed identities, when `artifact_dir` could be decoded.
    pub identities: Option<Value>,
    /// Names of claims with status `"fail"`.
    pub failed_claims: Vec<&'static str>,
    /// Names of claims with status `"unchecked"`.
    pub unchecked_claims: Vec<&'static str>,
    /// Full `barchan.verification/1` JSON report.
    pub json: Value,
}

/// Bazel workspace overlay and `--output_base` for `barchan verify`.
///
/// When `!no_cache` and no explicit `--bazel-output-base` is given, tries a non-blocking lock on
/// `<default_bazel_cache_dir()>/verify.lock` to reuse a warm server across sequential runs; on lock
/// contention or `--no-cache`, falls back to an isolated ephemeral workspace shut down on drop.
struct VerifyWorkspace {
    _tempdir: Option<ScratchDir>,
    _lock: Option<File>,
    overlay_module: PathBuf,
    output_base: PathBuf,
    bazel_program: PathBuf,
    no_cache: bool,
    shutdown_on_drop: bool,
}

impl VerifyWorkspace {
    /// The workspace of the compiler's `module`, or why there is none.
    fn for_module(module: &Result<PathBuf>, opts: &VerifyOptions<'_>) -> std::result::Result<Self, String> {
        match module {
            Ok(m) => Self::acquire(m, opts.bazel, opts.no_cache, opts.bazel_output_base).map_err(|e| format!("{e:#}")),
            Err(e) => Err(format!("{e:#}")),
        }
    }

    fn acquire(
        canonical_module: &Path,
        bazel_program: &Path,
        no_cache: bool,
        explicit_output_base: Option<&Path>,
    ) -> Result<Self> {
        if !no_cache
            && explicit_output_base.is_none()
            && let Some(warm) = Self::try_acquire_warm(canonical_module, bazel_program)?
        {
            return Ok(warm);
        }

        let tempdir =
            ScratchDir::new("barchan-verify-").context("could not create temporary verification workspace")?;
        let workspace_dir = tempdir.path().join("workspace");
        let overlay_module = project::prepare_workspace_overlay(&workspace_dir, canonical_module)?;
        let (output_base, shutdown_on_drop) = match explicit_output_base.filter(|_| !no_cache) {
            Some(base) => {
                fs::create_dir_all(base).with_context(|| format!("could not create {}", base.display()))?;
                (base.to_path_buf(), false)
            }
            None => {
                let base = tempdir.path().join("output_base");
                fs::create_dir_all(&base).with_context(|| format!("could not create {}", base.display()))?;
                (base, true)
            }
        };

        Ok(Self {
            _tempdir: Some(tempdir),
            _lock: None,
            overlay_module,
            output_base,
            bazel_program: bazel_program.to_path_buf(),
            no_cache,
            shutdown_on_drop,
        })
    }

    fn try_acquire_warm(canonical_module: &Path, bazel_program: &Path) -> Result<Option<Self>> {
        let Some(cache_root) = project::default_bazel_cache_dir() else {
            return Ok(None);
        };
        project::ensure_real_dir(&cache_root)?;
        let lock_path = cache_root.join("verify.lock");
        let lock = File::create(&lock_path).with_context(|| format!("could not open {}", lock_path.display()))?;
        match lock.try_lock() {
            Ok(()) => {}
            Err(TryLockError::WouldBlock) => return Ok(None),
            Err(TryLockError::Error(e)) => {
                return Err(e).with_context(|| format!("could not lock {}", lock_path.display()));
            }
        }

        let workspace_dir = cache_root.join("verify-workspace");
        let overlay_module = project::prepare_workspace_overlay(&workspace_dir, canonical_module)?;
        clean_dir_contents(&overlay_module.join("gen"))?;
        let output_base = cache_root.join("verify-output-base");
        project::ensure_real_dir(&output_base)?;

        Ok(Some(Self {
            _tempdir: None,
            _lock: Some(lock),
            overlay_module,
            output_base,
            bazel_program: bazel_program.to_path_buf(),
            no_cache: false,
            shutdown_on_drop: false,
        }))
    }

    fn bazel(&self) -> Bazel {
        let cache_root = project::default_bazel_cache_dir();
        Bazel::new(self.overlay_module.clone(), self.bazel_program.clone())
            .with_output_base(Some(self.output_base.clone()))
            .with_overlay_cache(self.no_cache, cache_root.as_deref())
    }
}

impl Drop for VerifyWorkspace {
    fn drop(&mut self) {
        if self.shutdown_on_drop {
            Bazel::new(self.overlay_module.clone(), self.bazel_program.clone())
                .with_output_base(Some(self.output_base.clone()))
                .with_max_idle_secs(Some(bazel::OVERLAY_MAX_IDLE_SECS))
                .shutdown();
        }
    }
}

fn clean_dir_contents(dir: &Path) -> Result<()> {
    if !dir.is_dir() {
        return Ok(());
    }
    for entry in fs::read_dir(dir).with_context(|| format!("could not read {}", dir.display()))? {
        let entry = entry.with_context(|| format!("could not read entry in {}", dir.display()))?;
        let path = entry.path();
        if entry.file_type()?.is_dir() {
            fs::remove_dir_all(&path).with_context(|| format!("could not remove {}", path.display()))?;
        } else {
            fs::remove_file(&path).with_context(|| format!("could not remove {}", path.display()))?;
        }
    }
    Ok(())
}

/// Pre-built guard outputs produced speculatively during Claim 2's single-Bazel batch.
struct PreBuiltGuard {
    target: String,
    spec_files: Vec<(&'static str, String)>,
    outputs: BTreeMap<String, Vec<PathBuf>>,
}

/// Fresh Rattle source build outputs held in memory across claims 2 through 5.
struct FreshBuild {
    bazel: Bazel,
    overlay_module: PathBuf,
    export: Export,
    export_bytes: Vec<u8>,
    export_text: String,
    verified_mir_sha256: String,
    models: Vec<Model>,
    wrapper: Option<WrapperFile>,
    pre_built_guard: Option<PreBuiltGuard>,
}

/// Captured output of a read-only `verification/check.sh` subprocess invocation.
struct LeanSubprocessRun {
    _report_parent: ScratchDir,
    report_dir: PathBuf,
    output: Output,
}

type Claims = BTreeMap<&'static str, ClaimOutcome>;

/// The outcome of a claim's steps, whether they ran to the end or stopped early.
fn settle(step: ClaimStep) -> ClaimOutcome {
    step.unwrap_or_else(|stopped| *stopped)
}

/// Runs all seven independent verification claims against `opts.project_dir` and `opts.evidence_path`.
pub fn verify(opts: &VerifyOptions<'_>) -> Result<VerifyReport> {
    if let Some(out_path) = opts.out_report {
        remove_old_report(out_path, opts.evidence_path)?;
    }
    let evidence_root = opts
        .evidence_path
        .canonicalize()
        .with_context(|| format!("no evidence directory at {}", opts.evidence_path.display()))?;
    let (bundle_json, artifact_dir) = resolve_evidence_input(&evidence_root)?;

    let loaded = LoadedArtifactDir::load(&artifact_dir)?;
    let is_program = wrapper::is_program(opts.project_dir)?;
    require_same_kind(opts.project_dir, is_program, &loaded)?;
    let (claims, identities) = if is_program {
        program::check(opts, &evidence_root, bundle_json.as_ref(), &loaded)?
    } else {
        check_contract(opts, &evidence_root, bundle_json.as_ref(), &loaded)
    };

    let failed_claims: Vec<&'static str> =
        CLAIM_NAMES.iter().copied().filter(|k| claims[k].status == ClaimStatus::Fail).collect();
    let unchecked_claims: Vec<&'static str> =
        CLAIM_NAMES.iter().copied().filter(|k| claims[k].status == ClaimStatus::Unchecked).collect();

    let deployment_ok = opts.deployment.is_none() || claims["deployment_check"].status == ClaimStatus::Pass;
    let lean_ok = !opts.require_lean_proof || claims["lean_runtime_proof"].status == ClaimStatus::Pass;
    let passed = failed_claims.is_empty() && deployment_ok && lean_ok;

    let mut claims_json = serde_json::Map::new();
    for name in CLAIM_NAMES {
        claims_json.insert(name.to_owned(), claims[name].to_json());
    }

    let report_json = json!({
        "schema": VERIFICATION_SCHEMA,
        "verdict": if passed { "pass" } else { "fail" },
        "no_cache": opts.no_cache,
        "identities": identities,
        "failed_claims": failed_claims,
        "unchecked_claims": unchecked_claims,
        "claims": Value::Object(claims_json),
    });

    if let Some(out_path) = opts.out_report {
        if let Some(parent) = out_path.parent().filter(|p| !p.as_os_str().is_empty()) {
            fs::create_dir_all(parent).with_context(|| format!("could not create {}", parent.display()))?;
        }
        fs::write(out_path, artifacts::pretty(&report_json))
            .with_context(|| format!("could not write {}", out_path.display()))?;
    }

    Ok(VerifyReport { passed, claims, identities, failed_claims, unchecked_claims, json: report_json })
}

/// Removes an earlier report at `path`, so that its verdict does not outlive a run that ends without one. Any other file
/// stays until a report replaces it. Fails if `path` is inside the evidence.
pub fn remove_old_report(path: &Path, evidence: &Path) -> Result<()> {
    if evidence.exists() {
        ensure_outside_dir(path, evidence, "evidence directory")?;
    }
    let is_report = |bytes: Vec<u8>| {
        serde_json::from_slice::<Value>(&bytes).is_ok_and(|report| report["schema"] == VERIFICATION_SCHEMA)
    };
    if path.is_file() && fs::read(path).is_ok_and(is_report) {
        fs::remove_file(path).with_context(|| format!("could not remove the old report {}", path.display()))?;
    }
    Ok(())
}

/// Fails if one of the project and the evidence is a program and the other a readable build of another kind.
fn require_same_kind(project_dir: &Path, is_program: bool, loaded: &LoadedArtifactDir) -> Result<()> {
    let Some(schema) = loaded.manifest().map(|m| &m.value()["schema"]) else { return Ok(()) };
    let contract = [artifacts::SCHEMA_2, artifacts::SCHEMA_3, artifacts::SCHEMA_4].iter().any(|s| schema == s);
    let (project, evidence) = match (is_program, schema == artifacts::SCHEMA_5) {
        (true, false) if contract => ("is a program", "of a plan or a pure contract"),
        (false, true) => ("is not a program", "of a program"),
        _ => return Ok(()),
    };
    bail!(Diagnostic::new(
        Category::ConfigError,
        Stage::Verify,
        format!(
            "{} {project} ({}), but {} holds the build {evidence} ({schema})",
            project_dir.display(),
            crate::lang::FILE,
            loaded.dir.display()
        ),
        "Pass the evidence of this project.",
    ))
}

/// The claims about a plan or a pure contract.
fn check_contract(
    opts: &VerifyOptions<'_>,
    evidence_root: &Path,
    bundle_json: Option<&Value>,
    loaded: &LoadedArtifactDir,
) -> (Claims, Option<Value>) {
    let claimed_manifest = loaded.manifest();

    // Claim 1: artifact_integrity
    let (claim_integrity, identities) = check_artifact_integrity(evidence_root, bundle_json, loaded);

    // Resolve canonical compiler module and verification Bazel workspace.
    let canonical_module = project::locate_module(opts.module);
    let workspace = VerifyWorkspace::for_module(&canonical_module, opts);
    let stage = |overlay: &Path| stage_contract(opts.project_dir, overlay);

    // Run read-only `verification/check.sh` concurrently with Bazel + `solc` reproduction (Claims 2–5).
    let (claim_source, fresh_build, claim_verdict, claim_guard, claim_repro, reproduced_runtime_bytes, lean_run) =
        std::thread::scope(|s| {
            let lean_handle = (!opts.skip_lean && claimed_manifest.is_some()).then(|| {
                let module_ref = canonical_module.as_deref().ok();
                let artifact_dir_ref = loaded.dir.as_path();
                s.spawn(move || run_lean_subprocess(opts, module_ref, artifact_dir_ref))
            });

            // Claim 2: source_proof (with speculative guard batching)
            let (claim_source, fresh_build) = check_source_proof(&stage, workspace.as_ref(), opts.no_cache, loaded);

            // Claim 3: verdict_mir_correspondence
            let claim_verdict = check_verdict_mir_correspondence(fresh_build.as_ref(), loaded);

            // Claim 4: guard_proof
            let claim_guard = settle(check_guard_proof(fresh_build.as_ref(), claimed_manifest));

            // Claim 5: artifact_reproduction
            let (claim_repro, reproduced_runtime_bytes) =
                check_artifact_reproduction(fresh_build.as_ref(), loaded, opts.solc);

            let lean_run = match lean_handle {
                Some(handle) => handle.join().expect("lean verification subprocess thread panicked"),
                None => run_lean_subprocess(opts, canonical_module.as_deref().ok(), &loaded.dir),
            };
            (claim_source, fresh_build, claim_verdict, claim_guard, claim_repro, reproduced_runtime_bytes, lean_run)
        });

    // Claim 6: finalize Lean runtime proof deterministically on main thread.
    let repro_passed = claim_repro.status == ClaimStatus::Pass;
    let claimed_profile = claimed_manifest.and_then(|m| m.profile().ok());
    let (claim_lean, lean_report_mir_term) = finalize_lean_runtime_proof(
        lean_run,
        opts.require_lean_proof,
        loaded,
        fresh_build.as_ref(),
        repro_passed,
        claimed_profile,
        reproduced_runtime_bytes.as_deref(),
    );

    // Cross-link `check.sh`'s `.lean_mir_term` (when present) into `verdict_mir_correspondence`.
    let claim_verdict = reconcile_lean_mir_term(claim_verdict, lean_report_mir_term.as_deref());

    // Claim 7: deployment_check
    let claim_deploy = settle(check_deployment(opts.deployment.as_ref(), loaded, reproduced_runtime_bytes.as_deref()));

    let claims = Claims::from([
        ("artifact_integrity", claim_integrity),
        ("source_proof", claim_source),
        ("verdict_mir_correspondence", claim_verdict),
        ("guard_proof", claim_guard),
        ("artifact_reproduction", claim_repro),
        ("lean_runtime_proof", claim_lean),
        ("deployment_check", claim_deploy),
    ]);
    // Drop `fresh_build` before `workspace` so any ephemeral Bazel shutdown runs after all reads finish.
    drop(fresh_build);
    drop(workspace);
    (claims, identities.as_ref().map(CanonicalIdentities::to_json))
}

/// Claim 1: checks `build.json` schema, exact file set, file SHA-256 digests, known `evm` profile,
/// and (for bundles) `evidence.json` layout and identity consistency.
fn check_artifact_integrity(
    evidence_root: &Path,
    bundle_json: Option<&Value>,
    loaded: &LoadedArtifactDir,
) -> (ClaimOutcome, Option<CanonicalIdentities>) {
    let mut identities = None;
    match check_artifact_integrity_inner(evidence_root, bundle_json, loaded, &mut identities) {
        Ok(outcome) => (outcome, identities),
        Err(fail) => (*fail, identities),
    }
}

fn check_artifact_integrity_inner(
    evidence_root: &Path,
    bundle_json: Option<&Value>,
    loaded: &LoadedArtifactDir,
    identities_out: &mut Option<CanonicalIdentities>,
) -> ClaimStep {
    let manifest = loaded.manifest().ok_or_else(|| {
        ClaimOutcome::fail_err(
            "DIGEST_MISMATCH",
            loaded
                .manifest_err
                .clone()
                .unwrap_or_else(|| format!("missing or unparseable {}/build.json", loaded.dir.display())),
            json!({}),
        )
    })?;

    let schema = &manifest.value()["schema"];
    if *schema != artifacts::SCHEMA_2 && *schema != artifacts::SCHEMA_3 && *schema != artifacts::SCHEMA_4 {
        return Err(ClaimOutcome::fail_err(
            "DIGEST_MISMATCH",
            format!(
                "{}/build.json has schema {schema}, expected {}, {} or {}{}",
                loaded.dir.display(),
                artifacts::SCHEMA_2,
                artifacts::SCHEMA_3,
                artifacts::SCHEMA_4,
                crate::legacy::schema_note(&schema.to_string())
            ),
            json!({ "schema": schema }),
        ));
    }

    let outputs_obj = manifest.outputs().ok_or_else(|| {
        ClaimOutcome::fail_err(
            "DIGEST_MISMATCH",
            format!("{}/build.json lists no outputs", loaded.dir.display()),
            json!({}),
        )
    })?;
    if outputs_obj.is_empty() || !outputs_obj.contains_key("mir.txt") {
        return Err(ClaimOutcome::fail_err(
            "DIGEST_MISMATCH",
            "build.json `outputs` must be non-empty and include `mir.txt`",
            json!({ "outputs_count": outputs_obj.len() }),
        ));
    }

    let profile = check_files(loaded, manifest, outputs_obj)?;

    // Recompute canonical identities from the already-loaded artifacts (required to succeed for Claim 1).
    let recomputed = (|| -> Result<CanonicalIdentities> {
        let mir_text = loaded.mir_text.as_deref().context("mir.txt is missing or not UTF-8")?;
        let export = export::parse(mir_text)?;
        validate_export(&export)?;
        let wrapper = match loaded.file_bytes(wrapper::FILE) {
            Some(bytes) => Some(Wrapper::parse(bytes)?),
            None => None,
        };
        let (abi, _) = codegen::contract(&export, wrapper.as_ref())?;
        compute_identities_from_loaded(loaded, manifest, &export, mir_text, &abi, wrapper.as_ref(), profile)
    })()
    .map_err(|err| ClaimOutcome::fail_err("DIGEST_MISMATCH", format!("invalid artifact set: {err:#}"), json!({})))?;
    *identities_out = Some(recomputed);
    let recomputed_ref = identities_out.as_ref().expect("set above");

    if let Some(bundle) = bundle_json {
        let recomputed = recomputed_ref.to_json();
        check_bundle_integrity(
            evidence_root,
            bundle,
            super::bundle::EVIDENCE_SCHEMA,
            &[],
            loaded,
            manifest,
            &recomputed,
        )?;
    }

    Ok(ClaimOutcome::pass(
        format!("build.json schema, {} output digests, and `{}` profile verified", outputs_obj.len(), profile.name()),
        json!({
            "schema": manifest.value()["schema"],
            "profile": profile.name(),
            "outputs_checked": outputs_obj.len(),
            "bundle_checked": bundle_json.is_some(),
        }),
    ))
}

/// Checks the digests of the files that build.json lists, that the directory holds no others, and that the profile is
/// known.
fn check_files(
    loaded: &LoadedArtifactDir,
    manifest: ClaimedManifest<'_>,
    outputs_obj: &serde_json::Map<String, Value>,
) -> ClaimStep<Profile> {
    // Verify every listed output exists as a regular file inside `artifact_dir` and matches its SHA-256.
    for (name, entry) in outputs_obj {
        if name.contains('/') || name.contains('\\') || name.starts_with('.') {
            return Err(ClaimOutcome::fail_err(
                "DIGEST_MISMATCH",
                format!("{}/build.json lists an output `{name}` outside the directory", loaded.dir.display()),
                json!({ "file": name }),
            ));
        }
        let Some(file) = loaded.file(name) else {
            return Err(ClaimOutcome::fail_err(
                "DIGEST_MISMATCH",
                format!("could not read regular file {}", loaded.dir.join(name).display()),
                json!({ "file": name }),
            ));
        };
        if entry["sha256"] != file.sha256 {
            return Err(ClaimOutcome::fail_err(
                "DIGEST_MISMATCH",
                format!("{} does not match its digest in build.json", loaded.dir.join(name).display()),
                json!({ "file": name }),
            ));
        }
    }

    // Reject stray files or non-regular entries in `artifact_dir`.
    let mut stray: Vec<String> = loaded.non_regular.clone();
    for name in loaded.files.keys() {
        if name != "build.json" && !outputs_obj.contains_key(name) {
            stray.push(name.clone());
        }
    }
    if !stray.is_empty() {
        stray.sort();
        return Err(ClaimOutcome::fail_err(
            "DIGEST_MISMATCH",
            format!("unexpected or non-regular entries in artifact directory: {}", stray.join(", ")),
            json!({ "stray": stray }),
        ));
    }

    if let Some(mir_out) = outputs_obj.get("mir.txt").and_then(|v| v.get("sha256")).and_then(Value::as_str) {
        let mir_in = manifest.str("/inputs/mir_export/sha256");
        if mir_in != Some(mir_out) {
            return Err(ClaimOutcome::fail_err(
                "DIGEST_MISMATCH",
                "build.json `inputs.mir_export.sha256` does not match `outputs[\"mir.txt\"].sha256`",
                json!({ "inputs_mir_export": mir_in, "outputs_mir_txt": mir_out }),
            ));
        }
    }

    manifest.profile().map_err(|err| {
        ClaimOutcome::fail_err("PROFILE_UNKNOWN", format!("{err:#}"), json!({ "evm": manifest.value()["evm"] }))
    })
}

/// Checks the parts of a bundle that every kind has. `root_extra` names the further entries at its root.
fn check_bundle_integrity(
    evidence_root: &Path,
    bundle: &Value,
    schema: &str,
    root_extra: &[RootEntry],
    loaded: &LoadedArtifactDir,
    manifest: ClaimedManifest<'_>,
    recomputed: &Value,
) -> ClaimStep<()> {
    if bundle["schema"] != schema {
        return Err(ClaimOutcome::fail_err(
            "EVIDENCE_IDENTITY_MISMATCH",
            format!(
                "unsupported evidence.json schema {}{}",
                bundle["schema"],
                crate::legacy::schema_note(&bundle["schema"].to_string())
            ),
            json!({ "schema": bundle["schema"] }),
        ));
    }
    let rel_dir = bundle["artifact_dir"].as_str().unwrap_or_default().trim_end_matches('/');

    // Reject stray files or unexpected directories at bundle root / intermediate directories.
    let bundle_stray = find_bundle_stray_entries(evidence_root, rel_dir, root_extra)
        .map_err(|err| ClaimOutcome::fail_err("DIGEST_MISMATCH", format!("{err:#}"), json!({})))?;
    if !bundle_stray.is_empty() {
        return Err(ClaimOutcome::fail_err(
            "DIGEST_MISMATCH",
            format!("unexpected or non-regular entries in evidence bundle: {}", bundle_stray.join(", ")),
            json!({ "stray": bundle_stray }),
        ));
    }

    let Some(files) = bundle["artifact_files"].as_object().filter(|m| !m.is_empty()) else {
        return Err(ClaimOutcome::fail_err(
            "EVIDENCE_IDENTITY_MISMATCH",
            "evidence.json `artifact_files` must be a non-empty object",
            json!({}),
        ));
    };
    let expected_bundle_keys: BTreeSet<String> = loaded.files.keys().map(|name| format!("{rel_dir}/{name}")).collect();
    let recorded_bundle_keys: BTreeSet<String> = files.keys().cloned().collect();
    if recorded_bundle_keys != expected_bundle_keys {
        return Err(ClaimOutcome::fail_err(
            "DIGEST_MISMATCH",
            "evidence.json `artifact_files` does not match the exact file set in `artifact_dir`",
            json!({ "expected": expected_bundle_keys, "recorded": recorded_bundle_keys }),
        ));
    }
    for (rel, expected_sha) in files {
        ensure_no_symlinks_under(evidence_root, rel, "artifact_files")
            .map_err(|err| ClaimOutcome::fail_err("DIGEST_MISMATCH", format!("{err:#}"), json!({ "file": rel })))?;
        let leaf = rel.strip_prefix(rel_dir).and_then(|s| s.strip_prefix('/'));
        let actual_sha = leaf.and_then(|name| loaded.file_sha256(name));
        if expected_sha.as_str().is_none_or(|s| actual_sha != Some(s)) {
            return Err(ClaimOutcome::fail_err(
                "DIGEST_MISMATCH",
                format!("bundle file `{rel}` does not match its digest in evidence.json"),
                json!({ "file": rel }),
            ));
        }
    }
    let expected_guard = manifest.get("/proof/guard").cloned().unwrap_or(Value::Null);
    if bundle.get("guard") != Some(&expected_guard) {
        return Err(ClaimOutcome::fail_err(
            "EVIDENCE_IDENTITY_MISMATCH",
            "evidence.json `guard` differs from build.json `proof.guard`",
            json!({ "expected": expected_guard, "recorded": bundle.get("guard") }),
        ));
    }
    if *recomputed != bundle["identities"] {
        return Err(ClaimOutcome::fail_err(
            "EVIDENCE_IDENTITY_MISMATCH",
            "recomputed artifact identities differ from evidence.json `identities`",
            json!({ "recomputed": recomputed, "recorded": bundle["identities"] }),
        ));
    }
    Ok(())
}

/// The package that Bazel exports for a project, copied into the workspace.
struct Staged {
    krate: CrateDir,
    /// The package of the exported crate: `krate`'s own, except that a program may export a shared crate.
    item_package: String,
    /// The project's source files and digests, named as its build.json names them.
    snapshot: Vec<(String, String)>,
}

type Stager<'a> = &'a dyn Fn(&Path) -> Result<Staged>;

/// Claim 2: rebuilds the committed project sources from scratch in an isolated Bazel workspace,
/// checking Rattle proof, compiler hash, revision, committed source digests, and `proof.crate` bindings.
fn check_source_proof(
    stage: Stager<'_>,
    workspace: std::result::Result<&VerifyWorkspace, &String>,
    no_cache: bool,
    loaded: &LoadedArtifactDir,
) -> (ClaimOutcome, Option<FreshBuild>) {
    let mut fresh_out = None;
    match check_source_proof_inner(stage, workspace, no_cache, loaded, &mut fresh_out) {
        Ok(outcome) => (outcome, fresh_out),
        Err(fail) => (*fail, fresh_out),
    }
}

struct SpeculativeGuard {
    guard_crate: guard::GeneratedCrate,
    target: String,
}

fn prepare_speculative_guard(
    claimed_mir_text: Option<&str>,
    package: &str,
    overlay_module: &Path,
) -> Option<SpeculativeGuard> {
    let text = claimed_mir_text?;
    let claimed_export = export::parse(text).ok()?;
    if claimed_export.package() != package {
        return None;
    }
    validate_export(&claimed_export).ok()?;
    let mut models = Vec::with_capacity(claimed_export.functions.len());
    for f in &claimed_export.functions {
        models.push(analysis::model(f, &claimed_export.functions).ok()?);
    }
    let guard_crate = guard::guard_crate(&claimed_export, &models);
    guard_crate.write(overlay_module).ok()?;
    let target = format!("{}:proved", guard_crate.package());
    Some(SpeculativeGuard { guard_crate, target })
}

fn format_bazel_error(err: &anyhow::Error) -> String {
    match err.downcast_ref::<BuildFailure>() {
        Some(bf) => format!("{bf}: {}", bf.output.lines().take(20).collect::<Vec<_>>().join("\n")),
        None => format!("{err:#}"),
    }
}

fn check_source_proof_inner(
    stage: Stager<'_>,
    workspace: std::result::Result<&VerifyWorkspace, &String>,
    no_cache: bool,
    loaded: &LoadedArtifactDir,
    fresh_out: &mut Option<FreshBuild>,
) -> ClaimStep {
    let ws = workspace.map_err(|cause| {
        ClaimOutcome::fail_err(
            "SOURCE_PROOF_FAILED",
            format!("could not initialize isolated Bazel workspace: {cause}"),
            json!({}),
        )
    })?;

    let bazel = ws.bazel();
    bazel.preflight().map_err(|err| ClaimOutcome::fail_err("SOURCE_PROOF_FAILED", format!("{err:#}"), json!({})))?;

    let rev = bazel.rattle_revision();
    if rev.as_deref() != Some(RATTLE_REVISION) {
        return Err(ClaimOutcome::fail_err(
            "SOURCE_PROOF_FAILED",
            format!(
                "installed Rattle revision `{}` does not match pinned `{RATTLE_REVISION}`",
                rev.as_deref().unwrap_or("missing")
            ),
            json!({ "expected": RATTLE_REVISION, "observed": rev }),
        ));
    }

    let pin_path = ws.overlay_module.join("COMPILER_HASH");
    let pin = CompilerHash::read_pin(&pin_path)
        .map_err(|err| ClaimOutcome::fail_err("SOURCE_PROOF_FAILED", format!("{err:#}"), json!({})))?;

    let Staged { krate, item_package, snapshot } = stage(&ws.overlay_module)
        .map_err(|err| ClaimOutcome::fail_err("SOURCE_PROOF_FAILED", format!("{err:#}"), json!({})))?;

    let wrapper = Wrapper::load(&krate.dir)
        .map_err(|err| ClaimOutcome::fail_err("SOURCE_PROOF_FAILED", format!("{err:#}"), json!({})))?;

    let export_target = format!("//{}:{EXPORT_TARGET}", krate.package);
    let export_groups = ["export", "verified", "mir", "harness_label", "theorem", "harness_theorem"];

    // Speculatively batch export + guard proof into one Bazel invocation when claimed MIR looks valid;
    // on failure fall back to building only `export_target` so Claim 2 diagnostics are never polluted.
    let spec = prepare_speculative_guard(loaded.mir_text.as_deref(), &item_package, &ws.overlay_module);
    let (export_outputs, pre_built_guard) = if let Some(spec) = spec {
        let targets = [export_target.clone(), spec.target.clone()];
        let batch_groups = ["export", "verified", "mir", "harness_label", "theorem", "harness_theorem"];
        match bazel.build_outputs_many(&targets, &batch_groups) {
            Ok(mut all) => {
                let exp = all.remove(&export_target).unwrap_or_default();
                let pre = all.remove(&spec.target).map(|outputs| PreBuiltGuard {
                    target: spec.target,
                    spec_files: spec.guard_crate.files,
                    outputs,
                });
                (exp, pre)
            }
            Err(_) => {
                let _ = fs::remove_dir_all(ws.overlay_module.join("gen").join(&spec.guard_crate.name));
                let exp = bazel.build_outputs(&export_target, &export_groups).map_err(|err| {
                    ClaimOutcome::fail_err(
                        "SOURCE_PROOF_FAILED",
                        format_bazel_error(&err),
                        json!({ "target": export_target, "no_cache": no_cache }),
                    )
                })?;
                (exp, None)
            }
        }
    } else {
        let exp = bazel.build_outputs(&export_target, &export_groups).map_err(|err| {
            ClaimOutcome::fail_err(
                "SOURCE_PROOF_FAILED",
                format_bazel_error(&err),
                json!({ "target": export_target, "no_cache": no_cache }),
            )
        })?;
        (exp, None)
    };

    struct ParsedExport {
        export: Export,
        export_bytes: Vec<u8>,
        export_text: String,
        verified_mir_sha256: String,
        crate_mir_sha256: String,
        crate_theorem_sha256: String,
        harness_theorem_sha256: String,
        harness_label: String,
        models: Vec<Model>,
    }

    let parsed = (|| -> Result<ParsedExport> {
        let export_path = Bazel::single_output(&export_outputs, &export_target, "export")?;
        let verified_path = Bazel::single_output(&export_outputs, &export_target, "verified")?;
        let crate_mir_path = Bazel::single_output(&export_outputs, &export_target, "mir")?;
        let crate_theorem_path = Bazel::single_output(&export_outputs, &export_target, "theorem")?;
        let harness_theorem_path = Bazel::single_output(&export_outputs, &export_target, "harness_theorem")?;
        let harness_label_path = Bazel::single_output(&export_outputs, &export_target, "harness_label")?;
        let verified_mir_sha256 = digest(&verified_path)?;
        let crate_mir_sha256 = digest(&crate_mir_path)?;
        let crate_theorem_sha256 = digest(&crate_theorem_path)?;
        let harness_theorem_sha256 = digest(&harness_theorem_path)?;
        let harness_label = fs::read_to_string(&harness_label_path)
            .with_context(|| format!("could not read {}", harness_label_path.display()))?
            .trim()
            .to_owned();
        let export_bytes =
            fs::read(&export_path).with_context(|| format!("could not read {}", export_path.display()))?;
        let export_text = String::from_utf8(export_bytes.clone())
            .with_context(|| format!("{} is not UTF-8", export_path.display()))?;
        let export = export::parse(&export_text)?;
        ensure!(
            export.package() == item_package,
            "exported target `{}` does not belong to package `{item_package}`",
            export.target
        );
        export.require_compiler(&pin, &pin_path)?;
        validate_export(&export)?;
        let mut models = Vec::with_capacity(export.functions.len());
        for f in &export.functions {
            models.push(analysis::model(f, &export.functions)?);
        }
        Ok(ParsedExport {
            export,
            export_bytes,
            export_text,
            verified_mir_sha256,
            crate_mir_sha256,
            crate_theorem_sha256,
            harness_theorem_sha256,
            harness_label,
            models,
        })
    })()
    .map_err(|err| ClaimOutcome::fail_err("SOURCE_PROOF_FAILED", format!("{err:#}"), json!({})))?;

    let target_label = parsed.export.target.clone();
    *fresh_out = Some(FreshBuild {
        bazel,
        overlay_module: ws.overlay_module.clone(),
        export: parsed.export,
        export_bytes: parsed.export_bytes,
        export_text: parsed.export_text,
        verified_mir_sha256: parsed.verified_mir_sha256,
        models: parsed.models,
        wrapper,
        pre_built_guard,
    });

    // Compare committed sources, compiler provenance, and `proof.crate` bindings against claimed `build.json`.
    let manifest = loaded.manifest().ok_or_else(|| {
        ClaimOutcome::fail_err(
            "STALE_SOURCES",
            "Rattle source proof succeeded, but claimed build.json is unavailable for source comparison",
            json!({ "fresh_sources_sha256": hash_source_inputs(&snapshot) }),
        )
    })?;

    let claimed_rev = manifest.str("/rattle/revision");
    let claimed_hash = manifest.str("/rattle/compiler_source_hash");
    if claimed_rev != Some(RATTLE_REVISION) || claimed_hash != Some(&pin.to_string()) {
        return Err(ClaimOutcome::fail_err(
            "STALE_SOURCES",
            format!(
                "claimed compiler provenance (revision={:?}, compiler_source_hash={:?}) does not match pinned ({RATTLE_REVISION}, {pin})",
                claimed_rev, claimed_hash
            ),
            json!({
                "expected_revision": RATTLE_REVISION,
                "claimed_revision": claimed_rev,
                "expected_compiler_source_hash": pin.to_string(),
                "claimed_compiler_source_hash": claimed_hash,
            }),
        ));
    }

    let claimed_sources = recorded_source_inputs(manifest);
    let diff = inputs::changed(&claimed_sources, &snapshot);
    if !diff.is_empty() {
        return Err(ClaimOutcome::fail_err(
            "STALE_SOURCES",
            format!("committed project sources differ from claimed build.json: {}", diff.join(", ")),
            json!({
                "changed_inputs": diff,
                "fresh_sources_sha256": hash_source_inputs(&snapshot),
                "claimed_sources_sha256": hash_source_inputs(&claimed_sources),
            }),
        ));
    }

    let claimed_crate_mir = manifest.str("/inputs/crate_mir/sha256");
    if claimed_crate_mir != Some(parsed.crate_mir_sha256.as_str()) {
        return Err(ClaimOutcome::fail_err(
            "STALE_SOURCES",
            "claimed build.json `inputs.crate_mir.sha256` is missing or differs from freshly compiled crate MIR",
            json!({
                "expected_crate_mir_sha256": parsed.crate_mir_sha256,
                "claimed_crate_mir_sha256": claimed_crate_mir,
            }),
        ));
    }

    if manifest.str("/proof/checked") != Some("off") {
        return Err(ClaimOutcome::fail_err(
            "SOURCE_PROOF_FAILED",
            format!("claimed build.json `proof.checked` must be `\"off\"`, found {:?}", manifest.get("/proof/checked")),
            json!({ "claimed_checked": manifest.get("/proof/checked") }),
        ));
    }

    let crate_sha = manifest.str("/proof/crate/sha256");
    let harness_sha = manifest.str("/proof/crate/harness/sha256");
    if crate_sha != Some(parsed.crate_theorem_sha256.as_str())
        || harness_sha != Some(parsed.harness_theorem_sha256.as_str())
    {
        return Err(ClaimOutcome::fail_err(
            "SOURCE_PROOF_FAILED",
            "claimed build.json `proof.crate.sha256` or `proof.crate.harness.sha256` is missing or differs from freshly proved theorem outputs",
            json!({
                "expected_crate_sha256": parsed.crate_theorem_sha256,
                "claimed_crate_sha256": crate_sha,
                "expected_harness_sha256": parsed.harness_theorem_sha256,
                "claimed_harness_sha256": harness_sha,
            }),
        ));
    }

    let claimed_crate_target = manifest.str("/proof/crate/target");
    let claimed_verified_target = manifest.str("/proof/crate/verified_mir/target");
    let claimed_harness_target = manifest.str("/proof/crate/harness/target");
    if claimed_crate_target != Some(export_target.as_str())
        || claimed_verified_target != Some(export_target.as_str())
        || claimed_harness_target != Some(parsed.harness_label.as_str())
    {
        return Err(ClaimOutcome::fail_err(
            "SOURCE_PROOF_FAILED",
            "claimed build.json `proof.crate` target labels do not match the freshly built export and harness targets",
            json!({
                "expected_export_target": export_target,
                "claimed_crate_target": claimed_crate_target,
                "claimed_verified_mir_target": claimed_verified_target,
                "expected_harness_target": parsed.harness_label,
                "claimed_harness_target": claimed_harness_target,
            }),
        ));
    }

    Ok(ClaimOutcome::pass(
        format!("fresh Rattle source proof passed for {target_label} and matched committed sources"),
        json!({
            "target": target_label,
            "rattle_revision": RATTLE_REVISION,
            "compiler_source_hash": pin.to_string(),
            "sources_sha256": hash_source_inputs(&snapshot),
            "no_cache": no_cache,
        }),
    ))
}

/// Stages either a standalone `barchan.json` project or an in-repo crate into `overlay_module`.
fn stage_contract(project_dir: &Path, overlay_module: &Path) -> Result<Staged> {
    if ProjectManifest::is_project(project_dir)? {
        let canon = project_dir.canonicalize().with_context(|| format!("no project at {}", project_dir.display()))?;
        let manifest = ProjectManifest::load(&canon)?;
        let staged = project::stage(&canon, &manifest, overlay_module, false)?;
        let item_package = staged.krate.package.clone();
        return Ok(Staged { krate: staged.krate, item_package, snapshot: staged.inputs });
    }
    let orig = bazel::locate(project_dir)?;
    let dest = overlay_module.join(&orig.package);
    project::stage_crate_dir(&orig.dir, &dest)?;
    let krate = CrateDir { dir: dest, module: overlay_module.to_path_buf(), package: orig.package };
    let snapshot = inputs::snapshot(&krate)?;
    Ok(Staged { item_package: krate.package.clone(), krate, snapshot })
}

/// Claim 3: checks that the fresh Rattle verdict's `verified_mir` digest and exported `mir.txt` match
/// the claimed build byte-for-byte, and computes the explicit op-by-op MIR-to-Lean mapping.
fn check_verdict_mir_correspondence(fresh: Option<&FreshBuild>, loaded: &LoadedArtifactDir) -> ClaimOutcome {
    let Some(fresh) = fresh else {
        return ClaimOutcome::fail(
            "BLOCKED_BY_SOURCE_PROOF",
            "cannot verify verdict-to-MIR correspondence because `source_proof` did not produce a fresh export",
            json!({}),
        );
    };

    let fresh_mir_sha = sha256_hex(&fresh.export_bytes);
    let lean_translation = render_lean_mir_term(&fresh.export, &fresh.export_text);
    let claimed_manifest = loaded.manifest();
    let claimed_verified_sha = claimed_manifest.and_then(|m| m.str("/proof/crate/verified_mir/sha256"));
    let claimed_mir = loaded.file("mir.txt");
    let claimed_mir_sha = claimed_mir.map(|f| f.sha256.as_str());

    let details = json!({
        "fresh_verified_mir_sha256": fresh.verified_mir_sha256,
        "claimed_verified_mir_sha256": claimed_verified_sha,
        "fresh_mir_export_sha256": fresh_mir_sha,
        "claimed_mir_export_sha256": claimed_mir_sha,
        "lean_mir_term": lean_translation.as_ref().map(|t| t.term.clone()),
        "lean_mir_term_sha256": lean_translation.as_ref().map(|t| t.sha256.clone()),
        "mir_to_lean_map": lean_translation.as_ref().map(|t| t.op_map.iter().map(MirLeanMapping::to_json).collect::<Vec<_>>()),
    });

    if claimed_mir.map(|f| f.bytes.as_slice()) != Some(fresh.export_bytes.as_slice()) {
        return ClaimOutcome::fail(
            "STALE_MIR",
            "claimed mir.txt differs from the MIR exported by the fresh Rattle verdict",
            details,
        );
    }

    if claimed_verified_sha != Some(fresh.verified_mir_sha256.as_str()) {
        return ClaimOutcome::fail(
            "STALE_MIR",
            "claimed build.json `proof.crate.verified_mir.sha256` does not match the fresh Rattle verdict",
            details,
        );
    }

    let claimed_input_mir_sha = claimed_manifest.and_then(|m| m.str("/inputs/mir_export/sha256"));
    if claimed_input_mir_sha != Some(fresh_mir_sha.as_str()) {
        return ClaimOutcome::fail(
            "STALE_MIR",
            "claimed build.json `inputs.mir_export.sha256` does not match the fresh Rattle verdict export",
            details,
        );
    }

    ClaimOutcome::pass("fresh Rattle verdict verified_mir and mir.txt match claimed artifacts byte-for-byte", details)
}

/// Cross-links `verification/check.sh`'s reported `lean_mir_term` (when present) into Claim 3
/// (`verdict_mir_correspondence`) and fails closed on any disagreement.
fn reconcile_lean_mir_term(mut claim_verdict: ClaimOutcome, lean_term_from_report: Option<&str>) -> ClaimOutcome {
    let Some(reported) = lean_term_from_report else {
        return claim_verdict;
    };
    let mut exact_match = false;
    if let Some(obj) = claim_verdict.details.as_object_mut() {
        exact_match = obj.get("lean_mir_term").and_then(Value::as_str).is_some_and(|local| local == reported);
        obj.insert("lean_report_mir_term".into(), json!(reported));
        obj.insert("lean_report_mir_term_exact_match".into(), json!(exact_match));
    }
    if !exact_match && claim_verdict.status == ClaimStatus::Pass {
        let details = claim_verdict.details;
        return ClaimOutcome::fail(
            "LEAN_MIR_TERM_MISMATCH",
            "Lean report `lean_mir_term` differs from the term rendered from the fresh Rattle verdict MIR",
            details,
        );
    }
    claim_verdict
}

/// Claim 4: generates the EVM guard crate freshly from verified MIR, proves it in Rattle, and checks
/// that claimed `build.json` records `proof.status == "proved"` and matching `proof.guard` fields.
fn check_guard_proof(fresh: Option<&FreshBuild>, claimed_manifest: Option<ClaimedManifest<'_>>) -> ClaimStep {
    let fresh = fresh.ok_or_else(|| {
        ClaimOutcome::fail_err(
            "BLOCKED_BY_SOURCE_PROOF",
            "cannot verify guard proof because `source_proof` did not produce a fresh export",
            json!({}),
        )
    })?;

    let guard_crate = guard::guard_crate(&fresh.export, &fresh.models);
    let guard_target = format!("{}:proved", guard_crate.package());

    // Accept the speculatively batched guard theorem ONLY when the fresh guard crate is byte-for-byte identical.
    let guard_outputs_owned;
    let guard_outputs = match &fresh.pre_built_guard {
        Some(pre) if pre.target == guard_target && pre.spec_files == guard_crate.files => &pre.outputs,
        _ => {
            guard_crate
                .write(&fresh.overlay_module)
                .map_err(|err| ClaimOutcome::fail_err("GUARD_PROOF_FAILED", format!("{err:#}"), json!({})))?;
            guard_outputs_owned = fresh.bazel.build_outputs(&guard_target, &["theorem"]).map_err(|err| {
                ClaimOutcome::fail_err(
                    "GUARD_PROOF_FAILED",
                    format_bazel_error(&err),
                    json!({ "target": guard_target }),
                )
            })?;
            &guard_outputs_owned
        }
    };

    let guard_theorem_path = Bazel::single_output(guard_outputs, &guard_target, "theorem").map_err(|err| {
        ClaimOutcome::fail_err("GUARD_PROOF_FAILED", format!("{err:#}"), json!({ "target": guard_target }))
    })?;
    let guard_theorem_sha = digest(&guard_theorem_path).map_err(|err| {
        ClaimOutcome::fail_err("GUARD_PROOF_FAILED", format!("{err:#}"), json!({ "target": guard_target }))
    })?;

    let expected_functions: Vec<Value> =
        fresh.export.functions.iter().zip(&fresh.models).map(|(f, m)| guard::manifest_entry(f, m)).collect();
    let expected_val = Value::Array(expected_functions);

    let manifest = claimed_manifest.ok_or_else(|| {
        ClaimOutcome::fail_err(
            "GUARD_MISMATCH",
            "fresh guard proof passed, but claimed build.json is unavailable",
            json!({ "expected_functions": expected_val }),
        )
    })?;

    let claimed_status = manifest.str("/proof/status");
    if claimed_status != Some(PROVED) {
        return Err(ClaimOutcome::fail_err(
            "GUARD_MISMATCH",
            format!(
                "claimed build.json has proof.status `{}` instead of `{PROVED}`",
                claimed_status.unwrap_or("missing")
            ),
            json!({ "claimed_status": claimed_status, "expected_functions": expected_val }),
        ));
    }

    let claimed_target = manifest.str("/proof/guard/target");
    if claimed_target != Some(guard_target.as_str()) {
        return Err(ClaimOutcome::fail_err(
            "GUARD_MISMATCH",
            format!(
                "claimed build.json `proof.guard.target` ({:?}) does not match expected `{guard_target}`",
                claimed_target
            ),
            json!({ "expected_target": guard_target, "claimed_target": claimed_target }),
        ));
    }

    let claimed_proof_file = manifest.str("/proof/guard/proof_file");
    if !claimed_proof_file.is_some_and(|s| !s.is_empty()) {
        return Err(ClaimOutcome::fail_err(
            "GUARD_MISMATCH",
            "claimed build.json `proof.guard.proof_file` is missing or empty",
            json!({ "claimed_proof_file": claimed_proof_file }),
        ));
    }

    let claimed_functions = manifest.get("/proof/guard/functions");
    if claimed_functions != Some(&expected_val) {
        return Err(ClaimOutcome::fail_err(
            "GUARD_MISMATCH",
            "claimed build.json `proof.guard.functions` disagrees with freshly derived and proved EVM guards",
            json!({
                "expected_functions": expected_val,
                "claimed_functions": claimed_functions,
            }),
        ));
    }

    let claimed_guard_sha = manifest.str("/proof/guard/sha256");
    if claimed_guard_sha != Some(guard_theorem_sha.as_str()) {
        return Err(ClaimOutcome::fail_err(
            "GUARD_MISMATCH",
            "claimed build.json `proof.guard.sha256` is missing or does not match the freshly proved guard theorem",
            json!({
                "expected_guard_sha256": guard_theorem_sha,
                "claimed_guard_sha256": claimed_guard_sha,
            }),
        ));
    }

    Ok(ClaimOutcome::pass(
        "freshly generated EVM guard crate proved in Rattle and matched claimed guard specification",
        json!({
            "target": guard_target,
            "fresh_guard_theorem_sha256": guard_theorem_sha,
            "functions": expected_val,
        }),
    ))
}

/// Claim 5: independently derives ABI/config/Yul and recompiles with pinned `solc` under the declared
/// profile, distinguishing profile mislabeling from ABI/config/Yul/runtime/creation mismatches.
fn check_artifact_reproduction(
    fresh: Option<&FreshBuild>,
    loaded: &LoadedArtifactDir,
    solc_path: &Path,
) -> (ClaimOutcome, Option<Vec<u8>>) {
    let mut reproduced_runtime = None;
    match check_artifact_reproduction_inner(fresh, loaded, solc_path, &mut reproduced_runtime) {
        Ok(outcome) => (outcome, reproduced_runtime),
        Err(fail) => (*fail, reproduced_runtime),
    }
}

fn check_artifact_reproduction_inner(
    fresh: Option<&FreshBuild>,
    loaded: &LoadedArtifactDir,
    solc_path: &Path,
    reproduced_runtime: &mut Option<Vec<u8>>,
) -> ClaimStep {
    let fresh = fresh.ok_or_else(|| {
        ClaimOutcome::fail_err(
            "BLOCKED_BY_SOURCE_PROOF",
            "cannot verify artifact reproduction because `source_proof` did not produce a fresh export",
            json!({}),
        )
    })?;

    let manifest = loaded.manifest().ok_or_else(|| {
        ClaimOutcome::fail_err("PROFILE_UNKNOWN", "claimed build.json is missing or invalid", json!({}))
    })?;

    let profile = declared_profile(manifest)?;

    let (fresh_abi, fresh_yul) = codegen::contract(&fresh.export, fresh.wrapper.as_ref().map(|w| &w.wrapper))
        .map_err(|err| ClaimOutcome::fail_err("YUL_MISMATCH", format!("{err:#}"), json!({})))?;

    let crate_name = &fresh.export.crate_name;
    let yul_name = format!("{crate_name}.yul");
    let object_name = codegen::yul::object_name(crate_name);
    let compiled = solc::compile(solc_path, &yul_name, &object_name, &fresh_yul, profile).map_err(|err| {
        ClaimOutcome::fail_err(
            "RUNTIME_REPRODUCTION_MISMATCH",
            format!("solc recompilation failed: {err:#}"),
            json!({ "profile": profile.name() }),
        )
    })?;
    let creation_len = compiled.creation.len();
    let runtime_len = compiled.runtime.len();
    let creation_sha = sha256_hex(&compiled.creation);
    let runtime_sha = sha256_hex(&compiled.runtime);
    *reproduced_runtime = Some(compiled.runtime);
    let expected_runtime = reproduced_runtime.as_deref().expect("set above");

    // Check wrapper / EVM.json correspondence.
    let claimed_evm_bytes = loaded.file_bytes(wrapper::FILE);
    let expected_evm_bytes = fresh.wrapper.as_ref().map(|w| w.bytes.as_slice());
    if claimed_evm_bytes != expected_evm_bytes {
        return Err(ClaimOutcome::fail_err(
            "CONFIG_MISMATCH",
            "claimed EVM.json differs from the configuration derived from committed sources",
            json!({
                "expected_present": expected_evm_bytes.is_some(),
                "claimed_present": claimed_evm_bytes.is_some(),
            }),
        ));
    }

    // Check ABI correspondence.
    let claimed_abi = loaded.file("abi.json");
    let expected_abi_bytes = artifacts::pretty(&fresh_abi.json());
    if claimed_abi.map(|f| f.bytes.as_slice()) != Some(expected_abi_bytes.as_slice()) {
        return Err(ClaimOutcome::fail_err(
            "ABI_MISMATCH",
            "claimed abi.json differs from the ABI derived from verified MIR and configuration",
            json!({
                "expected_abi_sha256": sha256_hex(&expected_abi_bytes),
                "claimed_abi_sha256": claimed_abi.map(|f| f.sha256.as_str()),
            }),
        ));
    }

    // Check Yul correspondence.
    let claimed_yul = loaded.file(&yul_name);
    if loaded.file_text(&yul_name) != Some(fresh_yul.as_str()) {
        return Err(ClaimOutcome::fail_err(
            "YUL_MISMATCH",
            format!("claimed {yul_name} differs from the Yul generated from verified MIR and configuration"),
            json!({
                "expected_yul_sha256": sha256_hex(fresh_yul.as_bytes()),
                "claimed_yul_sha256": claimed_yul.map(|f| f.sha256.as_str()),
            }),
        ));
    }

    check_bytecode(loaded, profile, expected_runtime, &compiled.creation, |other| {
        let other = solc::compile(solc_path, &yul_name, &object_name, &fresh_yul, other).ok()?;
        Some((other.runtime, other.creation))
    })?;

    // Finally check full manifest-to-derived consistency (schema, contract, functions/endpoints, mir items, wrapper).
    artifacts::published(&loaded.dir)
        .map_err(|err| ClaimOutcome::fail_err("MANIFEST_DERIVED_MISMATCH", format!("{err:#}"), json!({})))?;

    Ok(ClaimOutcome::pass(
        format!(
            "ABI, configuration, Yul, creation ({creation_len} bytes), and runtime ({runtime_len} bytes) reproduced byte-for-byte under `{}` profile",
            profile.name()
        ),
        json!({
            "profile": profile.name(),
            "solc": solc::VERSION,
            "creation_bytes_sha256": creation_sha,
            "runtime_bytes_sha256": runtime_sha,
            "creation_len": creation_len,
            "runtime_len": runtime_len,
        }),
    ))
}

/// The profile that build.json declares, if it was built with the pinned solc.
fn declared_profile(manifest: ClaimedManifest<'_>) -> ClaimStep<Profile> {
    let profile = manifest.profile().map_err(|err| {
        ClaimOutcome::fail_err("PROFILE_UNKNOWN", format!("{err:#}"), json!({ "evm": manifest.value()["evm"] }))
    })?;

    let claimed_solc = manifest.str("/tools/solc");
    if claimed_solc != Some(solc::VERSION) {
        return Err(ClaimOutcome::fail_err(
            "SOLC_VERSION_MISMATCH",
            format!(
                "claimed build.json records solc `{}`, expected pinned `{}`",
                claimed_solc.unwrap_or("missing"),
                solc::VERSION
            ),
            json!({ "claimed_solc": claimed_solc, "expected_solc": solc::VERSION }),
        ));
    }
    Ok(profile)
}

/// Compares the claimed bytecode with the reproduced. `compile_other` gives the runtime and creation code under the
/// other profile, to tell a mislabeled profile from other bytes.
fn check_bytecode(
    loaded: &LoadedArtifactDir,
    profile: Profile,
    expected_runtime: &[u8],
    expected_creation: &[u8],
    compile_other: impl FnOnce(Profile) -> Option<(Vec<u8>, Vec<u8>)>,
) -> ClaimStep<()> {
    let claimed_runtime = loaded.runtime_bytes.as_deref();
    let claimed_creation = loaded.creation_bytes.as_deref();
    let runtime_matches = claimed_runtime == Some(expected_runtime);
    let creation_matches = claimed_creation == Some(expected_creation);

    if !runtime_matches || !creation_matches {
        // Distinguish profile mislabeling (`PROFILE_MISMATCH`) from exchanged/patched bytecode.
        let other_profile = match profile {
            Profile::Default => Profile::Optimized,
            Profile::Optimized => Profile::Default,
        };
        if let Some((other_runtime, other_creation)) = compile_other(other_profile)
            && claimed_runtime == Some(other_runtime.as_slice())
            && claimed_creation == Some(other_creation.as_slice())
        {
            return Err(ClaimOutcome::fail_err(
                "PROFILE_MISMATCH",
                format!(
                    "claimed bytecode was compiled under the `{}` profile, not the `{}` profile declared in build.json",
                    other_profile.name(),
                    profile.name()
                ),
                json!({
                    "declared_profile": profile.name(),
                    "actual_matching_profile": other_profile.name(),
                    "expected_runtime_bytes_sha256": sha256_hex(expected_runtime),
                    "claimed_runtime_bytes_sha256": loaded.runtime_bytes_sha256,
                }),
            ));
        }

        if !runtime_matches {
            let diff_offset = claimed_runtime.and_then(|c| first_diff_offset(expected_runtime, c));
            return Err(ClaimOutcome::fail_err(
                "RUNTIME_REPRODUCTION_MISMATCH",
                format!(
                    "claimed runtime.hex does not match pinned solc {} output under the `{}` profile",
                    solc::VERSION,
                    profile.name()
                ),
                json!({
                    "profile": profile.name(),
                    "expected_runtime_bytes_sha256": sha256_hex(expected_runtime),
                    "claimed_runtime_bytes_sha256": loaded.runtime_bytes_sha256,
                    "expected_len": expected_runtime.len(),
                    "claimed_len": claimed_runtime.map(<[u8]>::len),
                    "first_diff_offset": diff_offset,
                }),
            ));
        }

        return Err(ClaimOutcome::fail_err(
            "CREATION_REPRODUCTION_MISMATCH",
            format!(
                "claimed creation.hex does not match pinned solc {} output under the `{}` profile",
                solc::VERSION,
                profile.name()
            ),
            json!({
                "profile": profile.name(),
                "expected_creation_bytes_sha256": sha256_hex(expected_creation),
                "claimed_creation_bytes_sha256": loaded.creation_bytes_sha256,
            }),
        ));
    }
    Ok(())
}

/// Returns `true` iff `(fresh, profile)` lies inside the single-contract families proved by `verification/check.sh`
/// without requiring external `--deployment` records (`token`/`token_alt`) or multi-contract flags (`--swap`/`--exchange`).
fn is_supported_lean_single_contract(fresh: &FreshBuild, profile: Profile) -> bool {
    let is_u8_fn = fresh.export.functions.len() == 1
        && fresh.export.functions[0].params.as_slice() == [Ty::Int(IntTy { signed: false, bits: 8 })]
        && fresh.export.functions[0].result == Ty::Int(IntTy { signed: false, bits: 8 });
    let is_u16_fn = fresh.export.functions.len() == 1
        && fresh.export.functions[0].params.as_slice() == [Ty::Int(IntTy { signed: false, bits: 16 })]
        && fresh.export.functions[0].result == Ty::Int(IntTy { signed: false, bits: 16 });

    match fresh.wrapper.as_ref().map(|w| &w.wrapper) {
        Some(Wrapper::Contract(plan)) => {
            profile == Profile::Default
                && fresh.export.crate_name == "pool"
                && plan.endpoints.len() == 10
                && plan.endpoints.iter().any(|e| e.name == "swapXForY")
        }
        Some(Wrapper::Caller(cfg)) => {
            if profile != Profile::Default || !is_u8_fn {
                return false;
            }
            let addr = cfg.allowed.to_string();
            let known_addr = matches!(
                addr.as_str(),
                "0x1111111111111111111111111111111111111111" | "0x2222222211111111111111111111111111111111"
            );
            known_addr
                && matches!(fresh.models.as_slice(), [Model::Shape(Shape::Offset(d))] if d.offset == 1 && d.max_input == 254)
        }
        Some(Wrapper::StoredCounter(_)) => {
            profile == Profile::Default
                && is_u8_fn
                && matches!(fresh.models.as_slice(), [Model::Shape(Shape::Offset(_))])
        }
        None => match profile {
            Profile::Default => match fresh.models.as_slice() {
                [Model::Shape(Shape::Offset(_))] => is_u8_fn || is_u16_fn,
                [Model::Shape(Shape::Piecewise { .. })] => is_u16_fn,
                _ => false,
            },
            Profile::Optimized => {
                is_u8_fn
                    && matches!(fresh.export.crate_name.as_str(), "counter" | "add_two")
                    && fresh.export.functions[0].name() == "increment"
                    && matches!(fresh.models.as_slice(), [Model::Shape(Shape::Offset(d))] if matches!(d.offset, 1 | 2) && d.max_input == 255 - d.offset)
            }
        },
    }
}

/// Executes `<verification>/check.sh` on `artifact_dir` into a fresh temporary report directory.
///
/// Safe to run concurrently with Claims 2–5 because `check.sh` is read-only on `artifact_dir`.
fn run_lean_subprocess(
    opts: &VerifyOptions<'_>,
    canonical_module: Option<&Path>,
    artifact_dir: &Path,
) -> ClaimStep<LeanSubprocessRun> {
    if opts.skip_lean {
        return Err(ClaimOutcome::unchecked_err(
            "SKIPPED_BY_FLAG",
            "Lean runtime proof check skipped via `--skip-lean`",
            json!({ "skipped": true }),
        ));
    }

    let verification_dir = project::locate_verification(opts.verification, canonical_module).map_err(|err| {
        if opts.require_lean_proof {
            ClaimOutcome::fail_err("VERIFICATION_NOT_FOUND", format!("{err:#}"), json!({}))
        } else {
            ClaimOutcome::unchecked_err("VERIFICATION_NOT_FOUND", format!("{err:#}"), json!({}))
        }
    })?;

    let check_sh = verification_dir.join("check.sh");
    let report_parent = ScratchDir::new("barchan-lean-").map_err(|err| {
        ClaimOutcome::fail_err("LEAN_CHECK_ERROR", format!("could not create temp dir: {err:#}"), json!({}))
    })?;
    let report_dir = report_parent.path().join("report");

    let output = Command::new(&check_sh).arg(artifact_dir).arg("--out").arg(&report_dir).output().map_err(|err| {
        ClaimOutcome::fail_err(
            "LEAN_CHECK_ERROR",
            format!("could not execute {}: {err}", check_sh.display()),
            json!({}),
        )
    })?;

    Ok(LeanSubprocessRun { _report_parent: report_parent, report_dir, output })
}

/// Claim 6: audits the completed `verification/check.sh` exit status, JSON report, kernel replay,
/// standard-axiom allowlist, and artifact bindings.
fn finalize_lean_runtime_proof(
    run: ClaimStep<LeanSubprocessRun>,
    require_lean_proof: bool,
    loaded: &LoadedArtifactDir,
    fresh: Option<&FreshBuild>,
    repro_passed: bool,
    claimed_profile: Option<Profile>,
    reproduced_runtime_bytes: Option<&[u8]>,
) -> (ClaimOutcome, Option<String>) {
    let run = match run {
        Ok(r) => r,
        Err(early) => return (*early, None),
    };

    let stderr = String::from_utf8_lossy(&run.output.stderr).into_owned();
    let stdout = String::from_utf8_lossy(&run.output.stdout).into_owned();
    let supported_family =
        matches!((fresh, claimed_profile), (Some(f), Some(p)) if is_supported_lean_single_contract(f, p));
    let has_known_family = fresh.is_some() && claimed_profile.is_some();

    match run.output.status.code() {
        Some(0) => {
            let report_path = run.report_dir.join("report.json");
            let report_val: Value = match fs::read(&report_path).ok().and_then(|b| serde_json::from_slice(&b).ok()) {
                Some(v) => v,
                None => {
                    return (
                        ClaimOutcome::fail(
                            "LEAN_CHECK_ERROR",
                            format!("check.sh exited 0 without producing valid {}", report_path.display()),
                            json!({ "stdout": stdout, "stderr": stderr }),
                        ),
                        None,
                    );
                }
            };
            match audit_lean_report(
                &report_val,
                loaded.file_sha256("mir.txt"),
                loaded.runtime_bytes_sha256.as_deref(),
                fresh.map(|f| sha256_hex(&f.export_bytes)),
                reproduced_runtime_bytes.map(sha256_hex),
            ) {
                Ok((outcome, lean_mir_term)) => (outcome, lean_mir_term),
                Err(fail) => (*fail, None),
            }
        }
        Some(2) => {
            let (code, detail) = parse_check_sh_mismatch(&stderr);
            let outcome = classify_lean_exit_2(
                code,
                detail,
                &stderr,
                require_lean_proof,
                repro_passed,
                has_known_family && !supported_family,
            );
            (outcome, None)
        }
        Some(1) => {
            let outcome = classify_lean_exit_1(
                &stderr,
                &stdout,
                require_lean_proof,
                repro_passed,
                has_known_family && !supported_family,
            );
            (outcome, None)
        }
        other => (
            ClaimOutcome::fail(
                "LEAN_CHECK_ERROR",
                format!("verification/check.sh exited with {other:?}: {}", stderr.trim()),
                json!({ "exit_code": other, "stderr": stderr.trim(), "stdout": stdout.trim() }),
            ),
            None,
        ),
    }
}

/// Classifies a `verification/check.sh` exit-1 usage failure: token builds require `--deployment <record.json>`
/// before `check.sh` runs Lean, so an intact token build outside single-contract `verify` scope reports
/// `Unchecked` (`DEPLOYMENT_RECORD_REQUIRED`) unless `--require-lean-proof` was passed.
fn classify_lean_exit_1(
    stderr: &str,
    stdout: &str,
    require_lean_proof: bool,
    repro_passed: bool,
    outside_supported_family: bool,
) -> ClaimOutcome {
    if repro_passed
        && outside_supported_family
        && !require_lean_proof
        && stderr.contains("a token build needs --deployment")
    {
        ClaimOutcome::unchecked(
            "DEPLOYMENT_RECORD_REQUIRED",
            stderr.trim(),
            json!({ "exit_code": 1, "stderr": stderr.trim(), "stdout": stdout.trim() }),
        )
    } else {
        ClaimOutcome::fail(
            "LEAN_CHECK_ERROR",
            format!("verification/check.sh exited with Some(1): {}", stderr.trim()),
            json!({ "exit_code": 1, "stderr": stderr.trim(), "stdout": stdout.trim() }),
        )
    }
}

/// Classifies a `verification/check.sh` exit-2 mismatch, downgrading to `Unchecked` ONLY when
/// `!require_lean_proof`, Claim 5 passed, the program/profile lies outside the supported single-contract
/// Lean families, AND `code` is in `UNSUPPORTED_LEAN_CODES`.
fn classify_lean_exit_2(
    code: String,
    detail: String,
    stderr: &str,
    require_lean_proof: bool,
    repro_passed: bool,
    outside_supported_family: bool,
) -> ClaimOutcome {
    let genuinely_unsupported =
        repro_passed && outside_supported_family && UNSUPPORTED_LEAN_CODES.contains(&code.as_str());
    if genuinely_unsupported && !require_lean_proof {
        ClaimOutcome::unchecked(code, detail, json!({ "stderr": stderr.trim() }))
    } else {
        ClaimOutcome::fail(code, detail, json!({ "stderr": stderr.trim() }))
    }
}

fn audit_axiom_array(raw: &[Value], field: &str, allowed: &BTreeSet<&str>) -> ClaimStep<Vec<String>> {
    let mut names = Vec::with_capacity(raw.len());
    for val in raw {
        let Some(name) = val.as_str() else {
            return Err(ClaimOutcome::fail_err(
                "KERNEL_CHECK",
                format!("Lean report `{field}` contains non-string entry: {val}"),
                json!({ field: raw }),
            ));
        };
        names.push(name.to_owned());
    }
    let forbidden: Vec<&String> = names.iter().filter(|a| !allowed.contains(a.as_str())).collect();
    if !forbidden.is_empty() {
        return Err(ClaimOutcome::fail_err(
            "AXIOM_FORBIDDEN",
            format!("Lean theorem `{field}` depends on non-standard axiom(s): {forbidden:?}"),
            json!({ "axioms": names, "forbidden": forbidden }),
        ));
    }
    Ok(names)
}

fn audit_lean_report(
    report_val: &Value,
    claimed_mir_sha: Option<&str>,
    claimed_rt_sha: Option<&str>,
    fresh_mir_sha: Option<String>,
    reproduced_rt_sha: Option<String>,
) -> ClaimStep<(ClaimOutcome, Option<String>)> {
    if report_val["result"].as_str() != Some("proved") {
        return Err(ClaimOutcome::fail_err(
            "KERNEL_CHECK",
            format!("Lean report did not record result == \"proved\": {}", report_val["result"]),
            json!({ "report": report_val }),
        ));
    }

    let leanchecker = report_val
        .pointer("/kernel_check/leanchecker")
        .or_else(|| report_val.get("leanchecker"))
        .and_then(Value::as_str);
    if !leanchecker.is_some_and(|s| s.starts_with("ok:")) {
        return Err(ClaimOutcome::fail_err(
            "KERNEL_CHECK",
            format!("Lean report did not confirm leanchecker replay: {:?}", leanchecker),
            json!({ "leanchecker": leanchecker }),
        ));
    }

    let allowed: BTreeSet<&str> = ALLOWED_LEAN_AXIOMS.into_iter().collect();
    let raw_axioms = report_val
        .pointer("/kernel_check/axioms")
        .or_else(|| report_val.get("axioms"))
        .and_then(Value::as_array)
        .ok_or_else(|| {
            ClaimOutcome::fail_err(
                "KERNEL_CHECK",
                "Lean report is missing required `axioms` list",
                json!({ "report": report_val }),
            )
        })?;
    let axioms = audit_axiom_array(raw_axioms, "axioms", &allowed)?;

    if let Some(per_thm) = report_val.get("theorem_axioms").and_then(Value::as_array) {
        for item in per_thm {
            if let Some(arr) = item.get("axioms").and_then(Value::as_array) {
                audit_axiom_array(arr, "theorem_axioms", &allowed)?;
            }
        }
    }

    if let Some(creation_axioms_val) = report_val.pointer("/creation/axioms")
        && !creation_axioms_val.is_null()
    {
        let arr = creation_axioms_val.as_array().ok_or_else(|| {
            ClaimOutcome::fail_err(
                "KERNEL_CHECK",
                "Lean report `creation.axioms` must be an array",
                json!({ "creation_axioms": creation_axioms_val }),
            )
        })?;
        audit_axiom_array(arr, "creation.axioms", &allowed)?;
    }

    let lean_mir_term =
        report_val.get("lean_mir_term").and_then(Value::as_str).filter(|s| !s.is_empty()).map(ToOwned::to_owned);
    if report_val.get("proof_mode").and_then(Value::as_str) == Some("automatic") && lean_mir_term.is_none() {
        return Err(ClaimOutcome::fail_err(
            "KERNEL_CHECK",
            "automatic Lean report is missing required non-empty `lean_mir_term`",
            json!({ "proof_mode": "automatic" }),
        ));
    }

    // Verify exact mir.txt and runtime_bytes_sha256 bindings against claimed and reproduced artifacts.
    let reported_mir_sha = report_val.pointer("/artifact/files/mir.txt").and_then(Value::as_str).ok_or_else(|| {
        ClaimOutcome::fail_err(
            "LEAN_BINDING_MISMATCH",
            "Lean report is missing required `artifact.files[\"mir.txt\"]` digest",
            json!({}),
        )
    })?;
    let claimed_mir_sha = claimed_mir_sha
        .ok_or_else(|| ClaimOutcome::fail_err("LEAN_BINDING_MISMATCH", "could not hash claimed mir.txt", json!({})))?;
    if reported_mir_sha != claimed_mir_sha {
        return Err(ClaimOutcome::fail_err(
            "LEAN_BINDING_MISMATCH",
            "Lean report `artifact.files[\"mir.txt\"]` does not match claimed mir.txt",
            json!({ "reported": reported_mir_sha, "claimed": claimed_mir_sha }),
        ));
    }
    if let Some(fresh_sha) = fresh_mir_sha
        && reported_mir_sha != fresh_sha
    {
        return Err(ClaimOutcome::fail_err(
            "LEAN_BINDING_MISMATCH",
            "Lean report bound a mir.txt different from the fresh Rattle verdict MIR",
            json!({ "reported": reported_mir_sha, "fresh": fresh_sha }),
        ));
    }

    let reported_rt_sha =
        report_val.pointer("/artifact/runtime_bytes_sha256").and_then(Value::as_str).ok_or_else(|| {
            ClaimOutcome::fail_err(
                "LEAN_BINDING_MISMATCH",
                "Lean report is missing required `artifact.runtime_bytes_sha256` digest",
                json!({}),
            )
        })?;
    if claimed_rt_sha != Some(reported_rt_sha) {
        return Err(ClaimOutcome::fail_err(
            "LEAN_BINDING_MISMATCH",
            "Lean report `artifact.runtime_bytes_sha256` does not match claimed runtime.hex",
            json!({ "reported": reported_rt_sha, "claimed": claimed_rt_sha }),
        ));
    }
    if let Some(repro_sha) = reproduced_rt_sha
        && reported_rt_sha != repro_sha
    {
        return Err(ClaimOutcome::fail_err(
            "LEAN_BINDING_MISMATCH",
            "Lean report `artifact.runtime_bytes_sha256` does not match reproduced runtime bytes",
            json!({ "reported": reported_rt_sha, "reproduced": repro_sha }),
        ));
    }

    let theorem = report_val.get("theorem").cloned().unwrap_or(Value::Null);
    let theorems = report_val.get("theorems").cloned().unwrap_or(Value::Null);
    let creation_theorem = report_val.pointer("/creation/theorem").cloned().unwrap_or(Value::Null);
    let scope = report_val.get("scope").cloned().unwrap_or(Value::Null);
    let hypotheses = report_val.get("hypotheses").cloned().unwrap_or(Value::Null);

    Ok((
        ClaimOutcome::pass(
            format!("Lean runtime proof kernel-checked ({})", theorem.as_str().unwrap_or("proved")),
            json!({
                "theorem": theorem,
                "theorems": theorems,
                "creation_theorem": creation_theorem,
                "axioms": axioms,
                "leanchecker": leanchecker,
                "toolchain": report_val.get("toolchain"),
                "scope": scope,
                "assumptions": hypotheses,
                "lean_mir_term": lean_mir_term,
            }),
        ),
        lean_mir_term,
    ))
}

/// Parses `MISMATCH <CODE>: <detail>` from `verification/check.sh` stderr.
pub fn parse_check_sh_mismatch(stderr: &str) -> (String, String) {
    for line in stderr.lines().rev() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("MISMATCH ") {
            if let Some((code, detail)) = rest.split_once(':') {
                return (code.trim().to_owned(), detail.trim().to_owned());
            }
            return (rest.trim().to_owned(), trimmed.to_owned());
        }
    }
    ("LEAN_MISMATCH".to_owned(), stderr.trim().to_owned())
}

/// Claim 7: compares claimed & reproduced runtime bytecode byte-for-byte against live installed bytecode
/// (via `eth_getCode`) or a deployed bytecode hex file.
fn check_deployment(
    target: Option<&DeploymentTarget>,
    loaded: &LoadedArtifactDir,
    reproduced_runtime: Option<&[u8]>,
) -> ClaimStep {
    let target = target.ok_or_else(|| {
        ClaimOutcome::unchecked_err(
            "NO_DEPLOYMENT_TARGET",
            "no `--rpc-url`/`--address` or `--deployed-code-file` was supplied; live deployment was not checked",
            json!({}),
        )
    })?;

    let expected_bytes = reproduced_runtime.ok_or_else(|| {
        ClaimOutcome::fail_err(
            "BLOCKED_BY_REPRODUCTION",
            "cannot verify deployed bytecode because `artifact_reproduction` did not reproduce runtime bytecode from verified sources",
            json!({}),
        )
    })?;

    let claimed_bytes = loaded.runtime_bytes.as_deref().ok_or_else(|| {
        ClaimOutcome::fail_err("DEPLOYMENT_CODE_MISMATCH", "could not read or decode claimed runtime.hex", json!({}))
    })?;

    let (observed_bytes, source_json) = match target {
        DeploymentTarget::Rpc { url, address } => {
            let bytes = anvil::eth_get_code(url, address).map_err(|err| {
                ClaimOutcome::fail_err(
                    "DEPLOYMENT_RPC_ERROR",
                    format!("{err:#}"),
                    json!({ "rpc_url": url, "address": address }),
                )
            })?;
            (bytes, json!({ "kind": "rpc", "rpc_url": url, "address": address }))
        }
        DeploymentTarget::CodeFile(path) => {
            let raw = fs::read(path).map_err(|err| {
                ClaimOutcome::fail_err(
                    "DEPLOYMENT_CODE_READ_ERROR",
                    format!("could not read deployed code file {}: {err}", path.display()),
                    json!({ "path": path.display().to_string() }),
                )
            })?;
            let bytes = decode_hex_file(&raw, path).map_err(|err| {
                ClaimOutcome::fail_err(
                    "DEPLOYMENT_CODE_READ_ERROR",
                    format!("could not read deployed code file {}: {err}", path.display()),
                    json!({ "path": path.display().to_string() }),
                )
            })?;
            (bytes, json!({ "kind": "file", "path": path.display().to_string() }))
        }
    };

    let expected_sha = sha256_hex(expected_bytes);
    let observed_sha = sha256_hex(&observed_bytes);

    if observed_bytes.is_empty() {
        return Err(ClaimOutcome::fail_err(
            "DEPLOYMENT_NO_CODE",
            "target address/file holds empty deployed bytecode (0x)",
            json!({
                "source": source_json,
                "expected_runtime_bytes_sha256": expected_sha,
                "expected_len": expected_bytes.len(),
                "observed_len": 0,
            }),
        ));
    }

    if claimed_bytes != expected_bytes {
        return Err(ClaimOutcome::fail_err(
            "DEPLOYMENT_CODE_MISMATCH",
            "claimed runtime.hex in evidence differs from the runtime reproduced from verified sources",
            json!({
                "source": source_json,
                "expected_runtime_bytes_sha256": expected_sha,
                "claimed_runtime_bytes_sha256": loaded.runtime_bytes_sha256,
                "observed_deployed_bytes_sha256": observed_sha,
            }),
        ));
    }

    if observed_bytes.as_slice() != expected_bytes {
        let diff_offset = first_diff_offset(expected_bytes, &observed_bytes);
        return Err(ClaimOutcome::fail_err(
            "DEPLOYMENT_CODE_MISMATCH",
            format!(
                "deployed bytecode ({} bytes, sha256 {observed_sha}) differs from expected runtime ({} bytes, sha256 {expected_sha}) starting at byte offset {}",
                observed_bytes.len(),
                expected_bytes.len(),
                diff_offset.unwrap_or(0)
            ),
            json!({
                "source": source_json,
                "expected_runtime_bytes_sha256": expected_sha,
                "observed_deployed_bytes_sha256": observed_sha,
                "expected_len": expected_bytes.len(),
                "observed_len": observed_bytes.len(),
                "first_diff_offset": diff_offset,
            }),
        ));
    }

    Ok(ClaimOutcome::pass(
        format!("deployed bytecode matches expected runtime byte-for-byte ({} bytes)", observed_bytes.len()),
        json!({
            "source": source_json,
            "expected_runtime_bytes_sha256": expected_sha,
            "observed_deployed_bytes_sha256": observed_sha,
            "expected_len": expected_bytes.len(),
            "observed_len": observed_bytes.len(),
        }),
    ))
}

/// Returns the first byte index at which `a` and `b` differ, or `None` if identical.
pub fn first_diff_offset(a: &[u8], b: &[u8]) -> Option<usize> {
    let common = a.len().min(b.len());
    for i in 0..common {
        if a[i] != b[i] {
            return Some(i);
        }
    }
    if a.len() != b.len() { Some(common) } else { None }
}

/// Formats a concise multi-line human summary of all seven verification claims.
pub fn format_human_summary(report: &VerifyReport) -> String {
    let mut out = String::new();
    let verdict = if report.passed { "PASS" } else { "FAIL" };
    out.push_str(&format!("verify: {verdict}\n"));
    for name in CLAIM_NAMES {
        let claim = &report.claims[name];
        let code_tag = claim.code.as_deref().map_or_else(String::new, |c| format!(" [{c}]"));
        out.push_str(&format!("  {name:<27} {}{code_tag}: {}\n", claim.status.as_str(), claim.detail));
        for line in program::summary_lines(&claim.details) {
            out.push_str(&format!("      {line}\n"));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_check_sh_mismatch_extracts_code_and_detail() {
        let stderr = "some progress\nMISMATCH PROFILE_RUNTIME_MISMATCH: runtime differs under optimized\n";
        assert_eq!(
            parse_check_sh_mismatch(stderr),
            ("PROFILE_RUNTIME_MISMATCH".into(), "runtime differs under optimized".into())
        );
        assert_eq!(
            parse_check_sh_mismatch("MISMATCH UNSUPPORTED_PROGRAM: multi-function crate"),
            ("UNSUPPORTED_PROGRAM".into(), "multi-function crate".into())
        );
    }

    #[test]
    fn first_diff_offset_detects_first_byte_or_length_difference() {
        assert_eq!(first_diff_offset(b"abc", b"abc"), None);
        assert_eq!(first_diff_offset(b"abc", b"axc"), Some(1));
        assert_eq!(first_diff_offset(b"ab", b"abc"), Some(2));
        assert_eq!(first_diff_offset(b"abc", b"ab"), Some(2));
    }

    #[test]
    fn lean_exit_2_never_downgrades_integrity_or_proof_errors() {
        for forbidden_code in [
            "KERNEL_CHECK",
            "AXIOM_FORBIDDEN",
            "DIGEST_MISMATCH",
            "REPORT_EXISTS",
            "RUNTIME_FORMAT",
            "MIR_RUNTIME_MISMATCH",
            "PROFILE_RUNTIME_MISMATCH",
            "CREATION_MISMATCH",
            "RUNTIME_NOT_PROVED",
        ] {
            let outcome = classify_lean_exit_2(forbidden_code.into(), "boom".into(), "MISMATCH ...", false, true, true);
            assert_eq!(outcome.status, ClaimStatus::Fail, "must never downgrade {forbidden_code}");
        }

        // Unsupported code without `repro_passed` or on a supported family must still fail.
        assert_eq!(
            classify_lean_exit_2("UNSUPPORTED_PROGRAM".into(), "d".into(), "", false, false, true).status,
            ClaimStatus::Fail
        );
        assert_eq!(
            classify_lean_exit_2("UNSUPPORTED_PROGRAM".into(), "d".into(), "", false, true, false).status,
            ClaimStatus::Fail
        );
        // Unsupported code with all 3 prerequisites and `!require_lean_proof` downgrades to Unchecked.
        assert_eq!(
            classify_lean_exit_2("PROFILE_NOT_PROVED".into(), "d".into(), "", false, true, true).status,
            ClaimStatus::Unchecked
        );
        // With `require_lean_proof = true`, it still fails.
        assert_eq!(
            classify_lean_exit_2("PROFILE_NOT_PROVED".into(), "d".into(), "", true, true, true).status,
            ClaimStatus::Fail
        );

        // Token builds requiring `--deployment` (check.sh exit 1) downgrade to Unchecked only when
        // `repro_passed && outside_supported_family && !require_lean_proof`.
        let token_stderr = "check.sh: a token build needs --deployment <record.json>\n";
        let ok_unchecked = classify_lean_exit_1(token_stderr, "", false, true, true);
        assert_eq!(ok_unchecked.status, ClaimStatus::Unchecked);
        assert_eq!(ok_unchecked.code.as_deref(), Some("DEPLOYMENT_RECORD_REQUIRED"));
        assert_eq!(classify_lean_exit_1(token_stderr, "", true, true, true).status, ClaimStatus::Fail);
        assert_eq!(classify_lean_exit_1(token_stderr, "", false, false, true).status, ClaimStatus::Fail);
        assert_eq!(classify_lean_exit_1("check.sh: missing jq\n", "", false, true, true).status, ClaimStatus::Fail);
    }

    #[test]
    fn audit_lean_report_checks_creation_axioms_and_automatic_lean_mir_term() {
        let base_report = || {
            json!({
                "result": "proved",
                "proof_mode": "automatic",
                "theorem": "AutoProof.runtime_correct",
                "lean_mir_term": "{ ty := .u8, ops := [] }",
                "kernel_check": {
                    "leanchecker": "ok: AutoProof",
                    "axioms": ["propext", "Classical.choice", "Quot.sound"],
                },
                "creation": {
                    "theorem": "AutoProof.creation_correct",
                    "axioms": ["propext"],
                },
                "artifact": {
                    "files": { "mir.txt": "aa" },
                    "runtime_bytes_sha256": "bb",
                },
            })
        };

        assert!(
            audit_lean_report(&base_report(), Some("aa"), Some("bb"), Some("aa".into()), Some("bb".into())).is_ok()
        );

        // Non-standard axiom in `creation.axioms` must fail with AXIOM_FORBIDDEN.
        let mut bad_creation = base_report();
        bad_creation["creation"]["axioms"] = json!(["propext", "sorryAx"]);
        let err = audit_lean_report(&bad_creation, Some("aa"), Some("bb"), None, None).unwrap_err();
        assert_eq!(err.status, ClaimStatus::Fail);
        assert_eq!(err.code.as_deref(), Some("AXIOM_FORBIDDEN"));

        // Automatic mode missing or empty `lean_mir_term` must fail with KERNEL_CHECK.
        for bad_term in [Value::Null, json!("")] {
            let mut missing_term = base_report();
            missing_term["lean_mir_term"] = bad_term;
            let err = audit_lean_report(&missing_term, Some("aa"), Some("bb"), None, None).unwrap_err();
            assert_eq!(err.status, ClaimStatus::Fail);
            assert_eq!(err.code.as_deref(), Some("KERNEL_CHECK"));
        }
    }
}
