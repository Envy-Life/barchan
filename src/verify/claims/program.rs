//! The seven claims about a program (RFC 0030), checked against the reviewer's sources and `SPEC` (RFC 0033).
//!
//! Rattle's three claims are about the items the program imports. The theorem about the program itself is
//! `lean_runtime_proof`: `verification/spec.sh` checks the reviewer's specification against the exact bytes.

use std::process::Command;

use super::*;
use crate::artifacts::LoadedFile;
use crate::lang::ir::{Mutability, Program};
use crate::lang::project::Source;
use crate::lang::publish::{self, Generated, SOURCES_FILE, UNPROVED};
use crate::tools::bazel;
use crate::tools::solc::immutable_references_json;
use crate::verify::bundle::{PROGRAM_EVIDENCE_SCHEMA, Packaged, SPEC_FILE, read_spec, write_files};
use crate::verify::identities::program_identities;

/// `spec.sh` codes that say a proof was not found, rather than that the build or the proof is wrong.
const NO_PROOF_FOUND: [&str; 2] = ["PROOF_UNSUPPORTED", "PROOF_EXHAUSTED"];

/// The sections of `build.json` that `spec.sh` gives the specification its meaning by, or cites as what the theorem covers.
/// The theorem itself is about bytes: it holds just as well for a field that the build puts at another field's slot.
const SPEC_SECTIONS: [&str; 6] = ["storage", "immutables", "endpoints", "constructor", "receive", "fallback"];

const THEOREM: &str = "SpecProof.verified";

pub(super) fn check(
    opts: &VerifyOptions<'_>,
    evidence_root: &Path,
    bundle: Option<&Value>,
    loaded: &LoadedArtifactDir,
) -> Result<(Claims, Option<Value>)> {
    let source = Source::load(opts.project_dir, opts.module)?;
    let spec = read_spec(&source.dir)?;
    let packaged = bundle.map(|_| Packaged::read(evidence_root)).transpose()?;

    // Both the integrity and the reproduction of the claimed files need them to be one consistent build.
    let identities = claimed_identities(loaded);
    let integrity = check_integrity(evidence_root, bundle.zip(packaged.as_ref()), loaded, &identities);

    let module = project::locate_module(opts.module);
    let (rattle, reproduction, generated, spec_run) = std::thread::scope(|s| {
        let spec_run = s.spawn(|| {
            run_spec(opts, module.as_deref().ok(), &source.program, loaded, spec.as_deref(), packaged.as_ref())
        });
        let (rattle, fresh) = check_items(opts, &module, &source, loaded);
        let (reproduction, generated) = check_reproduction(&source, fresh.as_ref(), loaded, &identities, opts.solc);
        (rattle, reproduction, generated, spec_run.join().expect("the thread that runs spec.sh does not panic"))
    });
    source.require_unchanged()?;

    let [source_proof, correspondence, guard_proof] = rattle;
    let lean = settle(spec_run.and_then(|run| audit(&run, opts.require_lean_proof, loaded, generated.as_ref())));
    let installed = generated
        .as_ref()
        .map(|g| Expected { runtime: &g.runtime, immutables: Some((&source.program, &g.immutables)) });
    let claims = Claims::from([
        ("artifact_integrity", settle(integrity)),
        ("source_proof", source_proof),
        ("verdict_mir_correspondence", correspondence),
        ("guard_proof", guard_proof),
        ("artifact_reproduction", reproduction),
        ("lean_runtime_proof", lean),
        ("deployment_check", settle(check_deployment(opts.deployment.as_ref(), loaded, installed))),
    ]);
    Ok((claims, identities.ok()))
}

/// The identities of the claimed files, if build.json follows from sources.json and mir.txt.
fn claimed_identities(loaded: &LoadedArtifactDir) -> ClaimStep<Value> {
    publish::published(&loaded.dir)
        .and_then(|published| {
            let manifest = loaded.manifest().context("no build.json")?;
            program_identities(loaded, manifest, &published)
        })
        .map_err(|e| ClaimOutcome::fail_err("MANIFEST_DERIVED_MISMATCH", format!("{e:#}"), json!({})))
}

/// Claim 1: the files have their recorded digests, build.json follows from sources.json and mir.txt, and the bundle
/// holds exactly what evidence.json says.
fn check_integrity(
    evidence_root: &Path,
    bundle: Option<(&Value, &Packaged)>,
    loaded: &LoadedArtifactDir,
    identities: &ClaimStep<Value>,
) -> ClaimStep {
    let dir = loaded.dir.display();
    let broken = |detail: String| ClaimOutcome::fail_err("DIGEST_MISMATCH", detail, json!({}));
    let manifest = loaded.manifest.as_ref().map(ClaimedManifest).map_err(|reason| broken(reason.clone()))?;
    let schema = &manifest.value()["schema"];
    if schema != artifacts::SCHEMA_6 {
        return Err(broken(format!("{dir}/build.json has schema {schema}, expected {}", artifacts::SCHEMA_6)));
    }
    let outputs = manifest.outputs().ok_or_else(|| broken(format!("{dir}/build.json lists no outputs")))?;
    let profile = check_files(loaded, manifest, outputs)?;
    let recomputed = identities.as_ref().map_err(Clone::clone)?;
    if let Some((bundle, packaged)) = bundle {
        let extra = Packaged::root_entries(bundle);
        check_bundle_integrity(evidence_root, bundle, PROGRAM_EVIDENCE_SCHEMA, &extra, loaded, manifest, recomputed)?;
        packaged.check(bundle).map_err(|e| broken(format!("{e:#}")))?;
    }
    Ok(ClaimOutcome::pass(
        format!("{} output digests verified, and build.json follows from {SOURCES_FILE}", outputs.len()),
        json!({
            "schema": schema,
            "profile": profile.name(),
            "outputs_checked": outputs.len(),
            "bundle_checked": bundle.is_some(),
        }),
    ))
}

/// Claims 2 to 4: fresh source and guard proofs of the items that the program imports. Also returns their export.
fn check_items(
    opts: &VerifyOptions<'_>,
    module: &Result<PathBuf>,
    source: &Source,
    loaded: &LoadedArtifactDir,
) -> ([ClaimOutcome; 3], Option<FreshBuild>) {
    if source.program.items.is_empty() {
        let nothing = |what: &str| {
            let detail = format!("the program imports no Rattle items, so there is {what}");
            ClaimOutcome::unchecked("NO_RATTLE_ITEMS", detail, json!({ "items": [] }))
        };
        let claims = ["no source proof to check", "no verified MIR to compare", "no guard proof to check"];
        return (claims.map(nothing), None);
    }
    let workspace = workspace_for(module, opts);
    let stage = |overlay: &Path| stage_items(source, overlay);
    let (source_proof, fresh) = check_source_proof(&stage, workspace.as_ref(), opts.no_cache, loaded);
    let correspondence = check_verdict_mir_correspondence(fresh.as_ref(), loaded);
    let guard_proof = settle(check_guard_proof(fresh.as_ref(), loaded.manifest()));
    ([source_proof, correspondence, guard_proof], fresh)
}

/// Copies the program's package and the crate of its items, which may be another package, into the workspace.
fn stage_items(source: &Source, overlay: &Path) -> Result<Staged> {
    let snapshot = source.snapshot.clone();
    let Some(items) = source.item_crate()? else {
        let manifest = source.manifest.as_ref().context("a program outside a project has a crate of its own")?;
        if let Some(library) = &source.library {
            let staged = library.stage(manifest, overlay)?;
            source.require_staged(&staged.inputs, &staged.krate.package)?;
            return Ok(Staged { item_package: library.package(), krate: staged.krate, snapshot });
        }
        let staged = project::stage(&source.dir, manifest, overlay, false)?;
        source.require_staged(&staged.inputs, &staged.krate.package)?;
        return Ok(Staged { item_package: staged.krate.package.clone(), krate: staged.krate, snapshot });
    };
    project::stage_repo_crate(&items, overlay)?;
    let krate = project::stage_repo_crate(&bazel::locate_package(&source.dir)?, overlay)?.krate;
    Ok(Staged { krate, item_package: items.package, snapshot })
}

/// Claim 5: the reviewer's sources and the freshly proved export give exactly the claimed files. Also returns what they
/// give, whether or not it is what is claimed.
fn check_reproduction(
    source: &Source,
    fresh: Option<&FreshBuild>,
    loaded: &LoadedArtifactDir,
    identities: &ClaimStep<Value>,
    solc: &Path,
) -> (ClaimOutcome, Option<Generated>) {
    let mut generated = None;
    let outcome = settle(reproduce(source, fresh, loaded, identities, solc, &mut generated));
    (outcome, generated)
}

fn reproduce(
    source: &Source,
    fresh: Option<&FreshBuild>,
    loaded: &LoadedArtifactDir,
    identities: &ClaimStep<Value>,
    solc: &Path,
    generated: &mut Option<Generated>,
) -> ClaimStep {
    let program = &source.program;
    let has_items = !program.items.is_empty();
    if has_items && fresh.is_none() {
        return Err(ClaimOutcome::fail_err(
            "BLOCKED_BY_SOURCE_PROOF",
            "cannot reproduce the artifacts because `source_proof` did not produce a fresh export of the items",
            json!({}),
        ));
    }
    let manifest = loaded.manifest().ok_or_else(|| {
        ClaimOutcome::fail_err("PROFILE_UNKNOWN", "claimed build.json is missing or invalid", json!({}))
    })?;
    let profile = declared_profile(manifest)?;
    let name = &source.name;
    if manifest.str("/contract/name") != Some(name) {
        return Err(ClaimOutcome::fail_err(
            "CONFIG_MISMATCH",
            format!("the evidence is for {:?}, and the project is `{name}`", manifest.str("/contract/name")),
            json!({ "expected_name": name, "claimed_name": manifest.str("/contract/name") }),
        ));
    }

    let export = fresh.map(|f| (&f.export, f.export_bytes.as_slice()));
    let status = if has_items { PROVED } else { UNPROVED };
    let generate = |profile| publish::generate(program, export, name, status, solc, profile);
    let built = generated.insert(generate(profile).map_err(|e| {
        ClaimOutcome::fail_err("REPRODUCTION_FAILED", format!("{e:#}"), json!({ "profile": profile.name() }))
    })?);

    let claimed_inputs = recorded_source_inputs(manifest.value());
    let changed = inputs::changed(&claimed_inputs, &source.snapshot);
    let yul = format!("{name}.yul");
    for (file, code) in [(SOURCES_FILE, "STALE_SOURCES"), ("abi.json", "ABI_MISMATCH"), (&yul, "YUL_MISMATCH")] {
        let expected = built.files.iter().find(|(n, _)| n == file).map(|(_, bytes)| bytes.as_slice());
        // `source_proof` compares the other inputs of a program with items.
        let stale = file == SOURCES_FILE && !has_items && !changed.is_empty();
        if stale || loaded.file_bytes(file) != expected {
            return Err(ClaimOutcome::fail_err(
                code,
                format!("claimed {file} differs from what the project's sources give"),
                json!({
                    "changed_inputs": changed,
                    "expected_sha256": expected.map(sha256_hex),
                    "claimed_sha256": loaded.file_sha256(file),
                }),
            ));
        }
    }
    check_bytecode(loaded, profile, &built.runtime, &built.creation, |other| {
        generate(other).ok().map(|g| (g.runtime, g.creation))
    })?;
    identities.as_ref().map_err(Clone::clone)?;
    let references = immutable_references_json(&built.immutables);
    let claimed = &manifest.value()[publish::REFERENCES];
    if !program.immutables.is_empty() && *claimed != references {
        return Err(ClaimOutcome::fail_err(
            "IMMUTABLES_MISMATCH",
            "claimed build.json's `immutableReferences` is not where solc puts the immutables",
            json!({ "expected": references, "claimed": claimed }),
        ));
    }

    let (creation_len, runtime_len) = (built.creation.len(), built.runtime.len());
    Ok(ClaimOutcome::pass(
        format!(
            "sources, ABI, Yul, creation ({creation_len} bytes) and runtime ({runtime_len} bytes) reproduced \
             byte-for-byte under `{}` profile",
            profile.name()
        ),
        json!({
            "profile": profile.name(),
            "solc": solc::VERSION,
            "sources_sha256": hash_source_inputs(&source.snapshot),
            "creation_bytes_sha256": sha256_hex(&built.creation),
            "runtime_bytes_sha256": sha256_hex(&built.runtime),
            "creation_len": creation_len,
            "runtime_len": runtime_len,
        }),
    ))
}

/// A finished run of `spec.sh` on the reviewer's specification.
struct SpecRun {
    _scratch: ScratchDir,
    report: PathBuf,
    output: Output,
    spec: Vec<u8>,
    /// Where the proof came from: `replayed` from the evidence, or `searched` for.
    proof: &'static str,
}

/// Why the theorem of a specification cannot hold for `program`, if it cannot. Its dispatch rule says that value and
/// unknown selectors revert. This reads the reviewer's own sources, so evidence whose manifest says otherwise changes
/// nothing.
fn outside_dispatch_rule(program: &Program) -> Option<String> {
    let entries = program.entries.iter().filter(|e| e.mutability == Mutability::Payable);
    let mut reasons: Vec<String> = entries.map(|e| format!("`{}` is payable", program.signature(e))).collect();
    if program.payable_constructor {
        reasons.push("the constructor is payable".to_owned());
    }
    if program.receive.is_some() {
        reasons.push("`receive` takes calls without calldata".to_owned());
    }
    if program.fallback.is_some() {
        reasons.push("`fallback` takes calls that no entry point does".to_owned());
    }
    (!reasons.is_empty())
        .then(|| format!("{}; a {SPEC_FILE} says that value and unknown selectors revert", reasons.join(", ")))
}

/// Why no specification can describe the program's storage, arguments or events, if one cannot. Like the dispatch rule,
/// this comes from the reviewer's own sources.
fn outside_word_model(program: &Program) -> Option<String> {
    let reasons = publish::unmodelled(program);
    let rule =
        "a field is the value of a whole slot, an argument or result is one word, and an event has a signature topic";
    (!reasons.is_empty()).then(|| format!("{}; in a {SPEC_FILE} {rule}", reasons.join(", ")))
}

/// What about `program` no `SPEC` can describe, or `None` if one can describe it all.
pub(in crate::verify) fn outside_specifications(program: &Program) -> Option<String> {
    outside_dispatch_rule(program).or_else(|| outside_word_model(program))
}

/// Fails unless the claimed manifest says of the program what the reviewer's sources do, as far as `spec.sh` reads it. This
/// needs no reproduced build, because the sections follow from the sources alone.
fn check_spec_sections(program: &Program, loaded: &LoadedArtifactDir) -> ClaimStep<()> {
    let expected: BTreeMap<&str, Value> = publish::sections(program).into_iter().collect();
    let claimed = loaded.manifest().map(ClaimedManifest::value);
    for section in SPEC_SECTIONS {
        let expected = expected.get(section);
        let claimed = claimed.and_then(|m| m.get(section));
        if claimed != expected {
            return Err(ClaimOutcome::fail_err(
                "LEAN_BINDING_MISMATCH",
                format!(
                    "claimed build.json's `{section}` is not what the project's sources give, so a proof would be about \
                     another meaning of {SPEC_FILE}"
                ),
                json!({ "section": section, "claimed": claimed, "expected": expected }),
            ));
        }
    }
    Ok(())
}

/// Runs `spec.sh` on copies of the claimed files and of the saved proof, as they were read. So it never follows a link
/// or waits for a pipe that the evidence holds; those fail the integrity claim. It gets the reviewer's `spec`; the
/// evidence's copy only has to equal it, and so does what the manifest says about the program's sources.
fn run_spec(
    opts: &VerifyOptions<'_>,
    module: Option<&Path>,
    program: &Program,
    loaded: &LoadedArtifactDir,
    spec: Option<&[u8]>,
    packaged: Option<&Packaged>,
) -> ClaimStep<SpecRun> {
    if opts.skip_lean {
        let detail = "Lean runtime proof check skipped via `--skip-lean`";
        return Err(ClaimOutcome::unchecked_err("SKIPPED_BY_FLAG", detail, json!({ "skipped": true })));
    }
    let missing = |code: &str, detail: String| absent(opts.require_lean_proof, code, detail, json!({}));
    let theirs = packaged.map(|p| p.spec.as_deref());
    if let Some(theirs) = theirs.filter(|theirs| *theirs != spec) {
        let detail = match (spec, theirs) {
            (_, None) => format!("the evidence has no regular file {SPEC_FILE}, but the project does"),
            (None, _) => format!("the evidence has a {SPEC_FILE}, but the project does not"),
            _ => format!("the evidence's {SPEC_FILE} is not the project's, so its proof is about something else"),
        };
        return Err(ClaimOutcome::fail_err(
            "SPEC_MISMATCH",
            detail,
            json!({ "project_sha256": spec.map(sha256_hex), "evidence_sha256": theirs.map(sha256_hex) }),
        ));
    }
    if let Some(reason) = outside_specifications(program) {
        return Err(missing("PROOF_UNSUPPORTED", reason));
    }
    let spec = spec.ok_or_else(|| {
        let detail =
            format!("the project has no {SPEC_FILE}, so there is nothing to prove about the program's own code");
        missing("SPEC_MISSING", detail)
    })?;
    check_spec_sections(program, loaded)?;
    let script = project::locate_verification(opts.verification, module)
        .map(|dir| dir.join("spec.sh"))
        .and_then(|script| {
            ensure!(script.is_file(), "{} does not exist", script.display());
            Ok(script)
        })
        .map_err(|e| missing("VERIFICATION_NOT_FOUND", format!("{e:#}")))?;

    let proof = packaged.and_then(|p| p.proof.as_ref());
    let run = || -> Result<SpecRun> {
        let scratch = ScratchDir::new("barchan-spec-")?;
        let (spec_path, report) = (scratch.path().join(SPEC_FILE), scratch.path().join("report"));
        fs::write(&spec_path, spec).with_context(|| format!("could not write {}", spec_path.display()))?;
        write_files(scratch.path(), "artifacts", &loaded.files)?;
        let mut command = Command::new(&script);
        command.arg(scratch.path().join("artifacts")).arg("--spec").arg(&spec_path).arg("--out").arg(&report);
        if let Some(proof) = proof {
            write_files(scratch.path(), "proof", &proof.files)?;
            command.arg("--proof").arg(scratch.path().join("proof"));
        }
        let output = command.output().with_context(|| format!("could not run {}", script.display()))?;
        Ok(SpecRun {
            _scratch: scratch,
            report,
            output,
            spec: spec.to_vec(),
            proof: if proof.is_some() { "replayed" } else { "searched" },
        })
    };
    run().map_err(|e| ClaimOutcome::fail_err("LEAN_CHECK_ERROR", format!("{e:#}"), json!({})))
}

/// The outcome when there is no proof but nothing is wrong: a failure only if a proof is required.
fn absent(required: bool, code: &str, detail: String, details: Value) -> Box<ClaimOutcome> {
    let outcome = if required { ClaimOutcome::fail_err } else { ClaimOutcome::unchecked_err };
    outcome(code, detail, details)
}

/// Claim 6: what the run of `spec.sh` established, bound to the reviewer's specification and the reproduced bytes.
fn audit(run: &SpecRun, required: bool, loaded: &LoadedArtifactDir, built: Option<&Generated>) -> ClaimStep {
    let stderr = String::from_utf8_lossy(&run.output.stderr);
    let identity = json!({ "file": SPEC_FILE, "sha256": sha256_hex(&run.spec) });
    match run.output.status.code() {
        Some(0) => {}
        Some(2) => return Err(refusal(&mismatches(&stderr), required, &identity, run.proof)),
        code => {
            return Err(ClaimOutcome::fail_err(
                "LEAN_CHECK_ERROR",
                format!("verification/spec.sh exited with {code:?}: {}", stderr.trim()),
                json!({ "exit_code": code, "stderr": stderr.trim(), "specification": identity }),
            ));
        }
    }
    let path = run.report.join("report.json");
    let report: Value = fs::read(&path).ok().and_then(|b| serde_json::from_slice(&b).ok()).ok_or_else(|| {
        let detail = format!("spec.sh exited 0 without a valid {}", path.display());
        ClaimOutcome::fail_err("LEAN_CHECK_ERROR", detail, json!({ "stderr": stderr.trim() }))
    })?;
    read_report(&report, run, loaded, built)
}

/// One `MISMATCH` line of `spec.sh`, and the indented lines after it: the path on which a case fails.
#[derive(Debug, PartialEq, Eq)]
struct Mismatch {
    code: String,
    detail: String,
    path: Vec<String>,
}

fn mismatches(stderr: &str) -> Vec<Mismatch> {
    let mut found: Vec<Mismatch> = vec![];
    let mut in_path = false;
    for line in stderr.lines() {
        if let Some((code, detail)) = line.strip_prefix("MISMATCH ").and_then(|rest| rest.split_once(": ")) {
            found.push(Mismatch { code: code.to_owned(), detail: detail.to_owned(), path: vec![] });
            in_path = true;
        } else if let (true, Some(step), Some(last)) = (in_path, line.strip_prefix("  "), found.last_mut()) {
            last.path.push(step.to_owned());
        } else {
            in_path = false;
        }
    }
    found
}

/// The outcome of a run that ended with `found`. The claim takes the code of the first case that is wrong, before one
/// whose proof was only not found; `details` lists every case.
fn refusal(found: &[Mismatch], required: bool, spec: &Value, proof: &str) -> Box<ClaimOutcome> {
    let not_found = |m: &Mismatch| NO_PROOF_FOUND.contains(&m.code.as_str());
    let Some(first) = found.iter().find(|m| !not_found(m)).or(found.first()) else {
        let detail = "verification/spec.sh exited with 2 and gave no reason";
        return ClaimOutcome::fail_err("LEAN_CHECK_ERROR", detail, json!({ "specification": spec }));
    };
    let cases: Vec<Value> =
        found.iter().map(|m| json!({ "code": m.code, "detail": m.detail, "path": m.path })).collect();
    let more = if found.len() > 1 { format!(" (and {} more)", found.len() - 1) } else { String::new() };
    let detail = format!("{}{more}", first.detail);
    let details = json!({ "specification": spec, "proof": proof, "mismatches": cases });
    if found.iter().all(not_found) {
        absent(required, &first.code, detail, details)
    } else {
        ClaimOutcome::fail_err(first.code.as_str(), detail, details)
    }
}

/// Accepts a `barchan.spec-report/1` of this specification and these bytes.
fn read_report(report: &Value, run: &SpecRun, loaded: &LoadedArtifactDir, built: Option<&Generated>) -> ClaimStep {
    let SpecRun { spec, proof, .. } = run;
    let text = |pointer: &str| report.pointer(pointer).and_then(Value::as_str);
    let leanchecker = text("/kernel_check/leanchecker");
    if text("/schema") != Some("barchan.spec-report/1")
        || text("/result") != Some("proved")
        || text("/theorem") != Some(THEOREM)
        || !leanchecker.is_some_and(|s| s.starts_with("ok:"))
    {
        return Err(ClaimOutcome::fail_err(
            "KERNEL_CHECK",
            format!("the report does not say that the kernel accepted and replayed {THEOREM}"),
            json!({ "report": report }),
        ));
    }
    let axioms = report.pointer("/kernel_check/axioms").and_then(Value::as_array).ok_or_else(|| {
        ClaimOutcome::fail_err("KERNEL_CHECK", "the report lists no axioms", json!({ "report": report }))
    })?;
    let axioms = audit_axiom_array(axioms, "axioms", &ALLOWED_LEAN_AXIOMS.into_iter().collect())?;

    let spec_sha256 = sha256_hex(spec);
    let digest = |code: &Option<LoadedFile>| code.as_ref().map(|c| c.sha256.clone());
    let (claimed_runtime, claimed_creation) = (digest(&loaded.runtime), digest(&loaded.creation));
    let (runtime, creation) = ("/artifact/runtime_bytes_sha256", "/artifact/creation_bytes_sha256");
    for (pointer, what, expected) in [
        ("/specification/sha256", "the project's SPEC", Some(spec_sha256.clone())),
        (runtime, "claimed runtime.hex", claimed_runtime.clone()),
        (creation, "claimed creation.hex", claimed_creation.clone()),
        (runtime, "the reproduced runtime", built.map(|b| sha256_hex(&b.runtime)).or(claimed_runtime)),
        (creation, "the reproduced creation code", built.map(|b| sha256_hex(&b.creation)).or(claimed_creation)),
    ] {
        if text(pointer).is_none() || text(pointer) != expected.as_deref() {
            return Err(ClaimOutcome::fail_err(
                "LEAN_BINDING_MISMATCH",
                format!("the theorem is not about {what}"),
                json!({ "reported": text(pointer), "expected": expected }),
            ));
        }
    }

    let entries = report.pointer("/covers/entries").and_then(Value::as_array).map_or(0, Vec::len);
    let name = text("/specification/name").unwrap_or_default();
    Ok(ClaimOutcome::pass(
        format!(
            "kernel-checked {THEOREM}: creation and {entries} entry points do what `{name}` says \
             ({SPEC_FILE} sha256 {spec_sha256}, proof {proof})"
        ),
        json!({
            "theorem": THEOREM,
            "statement": report["statement"],
            "specification": {
                "file": SPEC_FILE,
                "name": name,
                "sha256": spec_sha256,
                "invariants": report["specification"]["invariants"],
                "text": String::from_utf8_lossy(spec),
            },
            "artifact": report["artifact"],
            "profile": report["profile"],
            "covers": report["covers"],
            "domain": report["domain"],
            "assumptions": report["assumptions"],
            "trusted": report["trusted"],
            "axioms": axioms,
            "leanchecker": leanchecker,
            "provenance": report["provenance"],
            "proof": proof,
            "cost": report["cost"],
        }),
    ))
}

/// What the summary for a person adds to `lean_runtime_proof`: what the theorem covers, or every case without one.
pub(super) fn summary_lines(details: &Value) -> Vec<String> {
    let texts = |v: &Value| -> Vec<String> {
        v.as_array().into_iter().flatten().filter_map(Value::as_str).map(str::to_owned).collect()
    };
    let mut lines = vec![];
    for m in details["mismatches"].as_array().into_iter().flatten() {
        lines.push(format!("{}: {}", m["code"].as_str().unwrap_or_default(), m["detail"].as_str().unwrap_or_default()));
        lines.extend(texts(&m["path"]).into_iter().map(|step| format!("  {step}")));
    }
    let covers = &details["covers"];
    if covers.is_null() {
        return lines;
    }
    lines.push(format!("theorem: {}", details["statement"].as_str().unwrap_or_default()));
    let mut cover = |what: &str, source: &Value| {
        let i = &source["implementation"];
        let at = i["function"].as_str().map_or_else(
            || "no constructor".to_owned(),
            |f| {
                let functions = texts(&source["reaches"]["functions"]).join(", ");
                let items = texts(&source["reaches"]["items"]);
                let items = if items.is_empty() { "none".to_owned() } else { items.join(", ") };
                let file = i["file"].as_str().unwrap_or_default();
                format!("{f} at {file}:{}; functions: {functions}; items: {items}", i["line"])
            },
        );
        lines.push(format!("covers:  {what}: {at}"));
    };
    cover("creation", &covers["creation"]);
    for e in covers["entries"].as_array().into_iter().flatten() {
        cover(e["signature"].as_str().unwrap_or_default(), &e["source"]);
    }
    lines.extend(texts(&details["domain"]).into_iter().map(|d| format!("domain:  {d}")));
    lines.extend(texts(&details["assumptions"]).into_iter().map(|a| format!("assumes: {a}")));
    lines
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mismatch(code: &str, detail: &str) -> Mismatch {
        Mismatch { code: code.into(), detail: detail.into(), path: vec![] }
    }

    #[test]
    fn every_case_of_a_failed_search_is_read_with_its_path() {
        let stderr = "MISMATCH PROOF_EXHAUSTED: f: the budget ran out\n  when a\n  when b\nnoise\n  not a path\n\
                      MISMATCH PROOF_DIFFERS: g: returns 1: not 2\n";
        let found = mismatches(stderr);
        let first = Mismatch {
            path: vec!["when a".into(), "when b".into()],
            ..mismatch("PROOF_EXHAUSTED", "f: the budget ran out")
        };
        assert_eq!(found, [first, mismatch("PROOF_DIFFERS", "g: returns 1: not 2")]);
    }

    #[test]
    fn only_a_proof_that_was_not_found_is_unchecked_and_only_if_not_required() {
        let outcome = |codes: &[&str], required| {
            let found: Vec<Mismatch> = codes.iter().map(|c| mismatch(c, "d")).collect();
            let o = refusal(&found, required, &json!({}), "searched");
            (o.status, o.code.unwrap())
        };
        for code in NO_PROOF_FOUND {
            assert_eq!(outcome(&[code], false), (ClaimStatus::Unchecked, code.to_owned()));
            assert_eq!(outcome(&[code], true), (ClaimStatus::Fail, code.to_owned()));
        }
        for code in [
            "PROOF_MISSING",
            "PROOF_DIFFERS",
            "PROOF_INVARIANT",
            "PROOF_SPEC",
            "PROOF_RUNTIME",
            "PROOF_CREATION",
            "PROOF_INVALID",
            "PROOF_REJECTED",
            "SPEC_INVALID",
            "SPEC_ABI",
            "AXIOM_FORBIDDEN",
        ] {
            for required in [false, true] {
                assert_eq!(outcome(&[code], required), (ClaimStatus::Fail, code.to_owned()));
            }
        }
        // One wrong case outweighs the ones without a proof, wherever it stands.
        let mixed = outcome(&["PROOF_UNSUPPORTED", "PROOF_DIFFERS"], false);
        assert_eq!(mixed, (ClaimStatus::Fail, "PROOF_DIFFERS".to_owned()));
        assert_eq!(outcome(&["PROOF_EXHAUSTED", "PROOF_UNSUPPORTED"], false).0, ClaimStatus::Unchecked);
        assert_eq!(refusal(&[], false, &json!({}), "searched").code.as_deref(), Some("LEAN_CHECK_ERROR"));
    }
}
