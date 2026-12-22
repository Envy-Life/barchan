//! The commands on programs (RFC 0030): `build`, `check`, `trace` and `translate --program`.

use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, anyhow, bail};
use serde_json::{Value, json};

use barchan::artifacts::{self, Built, Proved, sha256_hex};
use barchan::diagnostics::{ArtifactReport, Category, Diagnostic, OutputFormat, Stage, VerificationLayer};
use barchan::inputs;
use barchan::lang::ir::Program;
use barchan::lang::publish::{self, Published};
use barchan::lang::source::Diag;
use barchan::mir::export::Export;
use barchan::mir::validate::validate_export;
use barchan::project::{self, ProjectManifest};
use barchan::tools::bazel::CrateDir;
use barchan::tools::solc::{self, Profile};
use barchan::wrapper;

use crate::{
    BuildContext, BuildOptions, CmdResult, CommandFailure, CommandSuccess, ResultExt, Target, Tools,
    best_effort_failure_artifacts, built_json, export_and_validate, parse_export, prepare_repo_workspace,
    prepare_standalone_workspace, preserved_unchecked_artifact, proof_record, prove_guards, report_built,
};

/// A checked program and where it came from.
pub(crate) struct Source {
    pub(crate) program: Program,
    /// The canonical project directory.
    pub(crate) dir: PathBuf,
    /// The artifact directory's name.
    pub(crate) name: String,
    /// A standalone project's manifest, whose `functions` are the items unless it lists others.
    manifest: Option<ProjectManifest>,
    /// The project's files before the build, by project-relative path.
    snapshot: Vec<(String, String)>,
}

impl Source {
    /// Reads and checks the program in `dir`, and fingerprints the files it came from.
    fn load(dir: &Path) -> Result<Source> {
        let dir = dir.canonicalize().with_context(|| format!("no directory at {}", dir.display()))?;
        if !wrapper::is_program(&dir)? {
            bail!("{} has no {}; this command reads only programs", dir.display(), barchan::lang::FILE);
        }
        let mut manifest = if ProjectManifest::is_project(&dir)? { Some(ProjectManifest::load(&dir)?) } else { None };
        let name = match &manifest {
            Some(m) => m.name.clone(),
            None => project::program_name(&dir)?,
        };
        let program = publish::read(&dir)?;
        if let Some(m) = manifest.as_mut().filter(|m| m.functions.is_empty()) {
            m.functions = item_names(&program);
        }
        let snapshot = inputs::program_snapshot(&dir, &[])?;
        if let Some((path, _)) = publish::source_digests(&program.sources).iter().find(|f| !snapshot.contains(f)) {
            bail!("{path} changed while it was read; run it again");
        }
        Ok(Source { program, dir, name, manifest, snapshot })
    }

    /// Fails if any of the project's files changed since `load`.
    pub(crate) fn require_unchanged(&self) -> Result<()> {
        let changed = inputs::changed(&self.snapshot, &inputs::program_snapshot(&self.dir, &[])?);
        if !changed.is_empty() {
            bail!("the sources of {} changed during the build ({}); run it again", self.name, changed.join(", "));
        }
        Ok(())
    }

    /// Fails unless the copy of a standalone project that Bazel proves holds the files of the snapshot. `staged` holds
    /// the copy's digests, taken when it was written.
    fn require_staged(&self, staged: &[(String, String)], package: &str) -> Result<()> {
        let manifest = self.manifest.as_ref().context("only a standalone project is staged")?;
        let mut changed = inputs::staged_changes(&self.snapshot, staged, package);
        // The copy's BUILD.bazel comes from barchan.json, which is read again for it.
        let build = sha256_hex(project::generated_build_bazel(manifest).as_bytes());
        if !staged.contains(&(format!("{package}/BUILD.bazel"), build)) {
            changed.push(project::MANIFEST_FILE.to_owned());
        }
        if !changed.is_empty() {
            bail!("the sources of {} changed while they were staged ({}); run it again", self.name, changed.join(", "));
        }
        Ok(())
    }

    /// The crate that this package exports, which defines the items. `None` for a standalone project, whose own crate
    /// does. Fails at the first `item` if there is no such crate.
    fn item_crate(&self) -> Result<Option<CrateDir>> {
        let first = self.program.items.first().context("the program declares no items")?;
        let at_item = |why: String| {
            let message = format!("`{}` needs a proved Rattle function, but {why}", first.name);
            self.program.sources.error(Diag::new(first.span, message))
        };
        if self.manifest.is_none() {
            return Ok(Some(inputs::item_crate(&self.dir).map_err(|e| at_item(format!("{e:#}")))?));
        }
        if !self.dir.join("src/lib.rt").is_file() {
            bail!(at_item(
                "this project has no src/lib.rt. A standalone project exports items only from its own crate, not from \
                 a crate beside an imported file"
                    .to_owned()
            ));
        }
        Ok(None)
    }
}

fn item_names(program: &Program) -> Vec<String> {
    program.items.iter().map(|i| i.name.clone()).collect()
}

/// A published program.
pub(crate) struct ProgramBuild {
    built: Built,
    name: String,
    contract: String,
    /// The label of the items' crate.
    target: Option<String>,
    proof_status: String,
    coverage: Value,
}

impl ProgramBuild {
    pub(crate) fn success(&self) -> CommandSuccess {
        let mut result = built_json(&self.name, self.target.as_deref().unwrap_or_default(), &self.built);
        result["target"] = json!(self.target);
        result["contract"] = json!(self.contract);
        result["proof_status"] = json!(self.proof_status);
        result["coverage"] = self.coverage.clone();
        let mut artifacts = ArtifactReport::current(&self.built.dir, &self.proof_status);
        let unproved = self.coverage["program_code"]["functions"].as_array().map_or(0, Vec::len);
        artifacts.unproved = Some(format!("{unproved} program function(s) are unproved"));
        CommandSuccess {
            verification_layer: match self.proof_status.as_str() {
                artifacts::PROVED => VerificationLayer::checked_build(),
                publish::UNCHECKED => VerificationLayer::unchecked_translation(),
                _ => VerificationLayer::none(),
            },
            artifacts: Some(artifacts),
            result,
        }
    }
}

/// Builds the program in `target`. Only a program with items needs Bazel and Rattle.
pub(crate) fn build(
    target: &Target,
    tools: &Tools,
    build_opts: BuildOptions,
    format: OutputFormat,
) -> CmdResult<ProgramBuild> {
    let fail = || best_effort_failure_artifacts(target);
    let source = Source::load(&target.crate_dir).at_stage_with(Stage::Config, fail)?;
    let out_root = match (&target.out, &source.manifest) {
        (Some(out), _) => out.clone(),
        (None, Some(m)) => source.dir.join(&m.out),
        (None, None) => PathBuf::from("out"),
    };
    let solc = tools.solc_path();
    let publication = Publication { out_root: &out_root, solc: &solc, profile: target.profile.profile, format };
    if source.program.items.is_empty() {
        source.require_unchanged().at_stage_with(Stage::Publication, fail)?;
        let inputs = source.snapshot.clone();
        return publish_program(&source, None, publish::no_items_proof(), inputs, &publication)
            .at_stage_with(Stage::Solc, fail);
    }

    let item_crate = source.item_crate().at_stage_with(Stage::Config, fail)?;
    // Publication checks this again. Here it saves the proofs of a build that could not be published.
    artifacts::require_replaceable(&out_root.join(&source.name), Proved::Items)
        .at_stage_with(Stage::Publication, fail)?;
    let mut ws = match &item_crate {
        None => prepare_standalone_workspace(target, tools, build_opts, &item_names(&source.program))?,
        Some(_) => prepare_repo_workspace(target, tools, build_opts, item_crate.as_ref())?,
    };
    let staged = ws.precomputed_snapshot.take();
    if let Some(staged) = &staged {
        source.require_staged(staged, &ws.krate.package).at_stage_with(Stage::Config, fail)?;
    }
    let mut ctx = BuildContext::new(ws).at_stage_with(Stage::Toolchain, fail)?;
    if let Some(krate) = item_crate {
        ctx.item_package = krate.package;
    }
    ctx.snapshot = source.snapshot.clone();
    ctx.program = Some(source);
    let checked = export_and_validate(&ctx, target)?;
    let (guard_target, guard_theorem) = prove_guards(&ctx, &checked, target)?;
    let source = ctx.program.as_ref().expect("set above");
    source.require_unchanged().at_stage_with(Stage::Publication, fail)?;
    if let Some(staged) = &staged {
        let changed = inputs::changed(staged, &inputs::snapshot(&ctx.krate).at_stage_with(Stage::Publication, fail)?);
        if !changed.is_empty() {
            let e = anyhow!("the staged copy of {} changed during the build ({})", source.name, changed.join(", "));
            return Err(CommandFailure::new(Stage::Publication, e, fail()));
        }
    }
    let proof = proof_record(&checked, guard_target, &guard_theorem, target, format)?;
    let mut inputs = vec![("crate_mir".to_owned(), checked.crate_mir.sha256.clone())];
    inputs.extend(ctx.snapshot.iter().cloned());
    // `ctx.lock` is held to here: another project that shares the crate generates the same guard package.
    publish_program(source, Some((&checked.export, &checked.export_bytes)), proof, inputs, &publication)
        .at_stage_with(Stage::Solc, fail)
}

struct Publication<'a> {
    out_root: &'a Path,
    solc: &'a Path,
    profile: Profile,
    format: OutputFormat,
}

fn publish_program(
    source: &Source,
    export: Option<(&Export, &[u8])>,
    proof: Value,
    inputs: Vec<(String, String)>,
    to: &Publication,
) -> Result<ProgramBuild> {
    let proof_status = proof["status"].as_str().unwrap_or_default().to_owned();
    let built = publish::build(&publish::Options {
        program: &source.program,
        name: &source.name,
        export,
        out_root: to.out_root,
        solc: to.solc,
        profile: to.profile,
        proof,
        inputs,
    })?;
    let coverage = publish::coverage(&source.program, &proof_status);
    if to.format == OutputFormat::Human {
        report_built(&built);
        print_outside_files(&source.program);
        print_coverage(&coverage);
    }
    Ok(ProgramBuild {
        built,
        name: source.name.clone(),
        contract: source.program.name.clone(),
        target: export.map(|(e, _)| e.target.clone()),
        proof_status,
        coverage,
    })
}

/// Builds the program in `dir` with a saved export of its items. Checks no Rattle proof.
pub(crate) fn translate(
    mir: &Path,
    dir: &Path,
    out: &Path,
    solc: &Path,
    profile: Profile,
    format: OutputFormat,
) -> CmdResult {
    let source = Source::load(dir).at_stage(Stage::Config)?;
    if source.program.items.is_empty() {
        let e = anyhow!("{} declares no items, so it needs no MIR export; run `barchan build`", source.name);
        return Err(CommandFailure::new(Stage::Config, e, None));
    }
    let bytes = fs::read(mir).with_context(|| format!("could not read {}", mir.display())).at_stage(Stage::Config)?;
    let export = parse_export(&bytes, mir).at_stage(Stage::Config)?;
    let existing = out.join(&source.name);
    let preserved = || preserved_unchecked_artifact(&existing);
    validate_export(&export).at_stage_with(Stage::Validation, preserved)?;
    publish::check_items(&source.program, &export)
        .map_err(anyhow::Error::from)
        .at_stage_with(Stage::Config, preserved)?;
    if format == OutputFormat::Human {
        println!("Rattle proof: UNCHECKED (translate does not run or bind a Rattle proof)");
    }
    let to = Publication { out_root: out, solc, profile, format };
    // The export says which crate it came from, not which version of its files.
    let inputs = publish::source_digests(&source.program.sources);
    publish_program(&source, Some((&export, &bytes)), publish::unchecked_proof(), inputs, &to)
        .at_stage_with(Stage::Solc, preserved)
        .map(|b| b.success())
}

/// Checks the program in `dir` with no external tool, and shows what each entry point runs.
pub(crate) fn check(dir: &Path, format: OutputFormat) -> CmdResult {
    let source = Source::load(dir).at_stage(Stage::Config)?;
    let program = &source.program;
    let coverage = publish::coverage(program, "not checked");
    let mut result = json!({ "name": source.name, "contract": program.name });
    for (key, value) in publish::sections(program) {
        result[key] = value;
    }
    result["coverage"] = coverage.clone();
    if format == OutputFormat::Human {
        println!("program:      {} ({} source files)", program.name, program.sources.files.len());
        print_outside_files(program);
        println!("contracts:    {} (most derived first)", program.linearization.join(", "));
        for f in &program.storage {
            println!("storage:      slot {} {}.{}", f.slot, f.contract, f.name);
        }
        for e in result["endpoints"].as_array().into_iter().flatten() {
            println!(
                "function:     {} selector {} {}",
                text(&e["signature"]),
                text(&e["selector"]),
                text(&e["mutability"])
            );
            print_implementation(e);
        }
        if !result["constructor"].is_null() {
            println!("constructor:");
            print_implementation(&result["constructor"]);
        }
        print_coverage(&coverage);
    }
    Ok(CommandSuccess { verification_layer: VerificationLayer::none(), artifacts: None, result })
}

/// Traces `function` in the published program `artifact_dir`, and compares it with the program in `source` if given.
/// Compiles the published Yul again if the pinned solc is there, since nothing else shows whose bytecode it is.
pub(crate) fn trace(
    artifact_dir: &Path,
    function: &str,
    source: Option<&Path>,
    solc: &Path,
    format: OutputFormat,
) -> CmdResult {
    let built = read_build(artifact_dir).at_stage(Stage::Status)?;
    let bytecode = match solc::check_version(solc) {
        Ok(()) => {
            built.check_reproduced(solc).map_err(|e| not_intact(artifact_dir, &e).into()).at_stage(Stage::Status)?;
            json!({ "status": "reproduced", "note": format!("solc {} compiles the Yul to it", solc::VERSION) })
        }
        Err(e) => json!({ "status": "not checked", "note": format!("{e:#}") }),
    };
    let current = source.map(Source::load).transpose().at_stage(Stage::Config)?;
    let current = current.as_ref().map(|s| publish::Current { program: &s.program, inputs: &s.snapshot });
    let mut t = publish::trace(&built, function, current.as_ref()).at_stage(Stage::Status)?;
    t["build"]["bytecode"] = bytecode;
    if format == OutputFormat::Human {
        print_trace(&t);
    }
    Ok(CommandSuccess { verification_layer: VerificationLayer::none(), artifacts: None, result: t })
}

/// Reads the published program in `dir`. A directory without one is the caller's mistake; one that fails its checks
/// was changed after its build.
fn read_build(dir: &Path) -> Result<Published> {
    let manifest = fs::read(dir.join("build.json")).ok().and_then(|b| serde_json::from_slice::<Value>(&b).ok());
    let missing = match &manifest {
        None if !dir.is_dir() => Some("there is no such directory".to_owned()),
        None if !dir.join("build.json").exists() => Some("it has no build.json".to_owned()),
        Some(m) if m["schema"] != artifacts::SCHEMA_5 => Some(format!("its schema is {}", m["schema"])),
        _ => None,
    };
    if let Some(why) = missing {
        bail!(Diagnostic::new(
            Category::ConfigError,
            Stage::Status,
            format!("{} does not hold a program's build: {why}", dir.display()),
            "Pass the artifact directory that `barchan build` reports for a program, such as out/<name>.",
        ));
    }
    publish::published(dir).map_err(|e| not_intact(dir, &e).into())
}

fn not_intact(dir: &Path, e: &anyhow::Error) -> Diagnostic {
    Diagnostic::new(
        Category::ArtifactConflict,
        Stage::Status,
        format!("{e:#}"),
        format!("Something changed {} after its build. Build the program again.", dir.display()),
    )
}

/// Why `test` can't run a program, and what to run instead.
pub(crate) fn refuse_test(dir: &Path) -> Diagnostic {
    Diagnostic::new(
        Category::ConfigError,
        Stage::Config,
        format!(
            "{} is a program, and `barchan test` has no independent model of one: ORACLE, VECTORS and SCENARIOS \
             describe only plans and pure contracts",
            dir.display()
        ),
        "Run `barchan check` for its coverage and `barchan build` to compile it. Then test creation.hex and \
         abi.json in its output directory with your own Foundry tests on a local Anvil node.",
    )
}

fn text(v: &Value) -> &str {
    v.as_str().unwrap_or_default()
}

/// The strings of a JSON list, or `none`.
fn list(v: &Value) -> String {
    let names: Vec<&str> = v.as_array().into_iter().flatten().filter_map(Value::as_str).collect();
    if names.is_empty() { "none".to_owned() } else { names.join(", ") }
}

/// Names the source files from outside the project's directory. A build publishes their text too.
fn print_outside_files(program: &Program) {
    let outside: Vec<&str> =
        program.sources.files.iter().map(|f| f.path.as_str()).filter(|p| p.starts_with("../")).collect();
    if !outside.is_empty() {
        println!("outside:      {} (a build publishes their text in {})", outside.join(", "), publish::SOURCES_FILE);
    }
}

fn print_implementation(e: &Value) {
    let i = &e["implementation"];
    println!("  runs:       {} at {}:{}", text(&i["function"]), text(&i["file"]), i["line"]);
    println!("  reaches:    {}", list(&e["reaches"]["functions"]));
    println!("  items:      {}", list(&e["reaches"]["items"]));
}

/// Prints the source, guard, program, execution and Lean coverage on separate lines, so none stands for another.
fn print_coverage(c: &Value) {
    let status = |key: &str| text(&c[key]["status"]).to_owned();
    println!("source proof: {} (items: {})", status("rattle_source_proof"), list(&c["rattle_source_proof"]["items"]));
    println!("guard proof:  {} (items: {})", status("guard_proof"), list(&c["guard_proof"]["items"]));
    println!("NOT PROVED:   {}", list(&c["program_code"]["functions"]));
    println!("execution:    {}", status("execution"));
    println!("Lean theorem: {}", status("lean_runtime_theorem"));
}

fn print_trace(t: &Value) {
    let b = &t["build"];
    println!(
        "build:        {} ({}), build.json sha256 {}",
        text(&b["name"]),
        text(&b["contract"]),
        text(&b["build_sha256"])
    );
    println!("sources:      sha256 {}", text(&b["sources_sha256"]));
    println!("bytecode:     {} ({})", text(&b["bytecode"]["status"]), text(&b["bytecode"]["note"]));
    if text(&t["kind"]) == "item" {
        println!("item:         {} (mir.txt sha256 {})", text(&t["crate"]), text(&t["mir_sha256"]));
    } else {
        let i = &t["implementation"];
        println!("function:     {} at {}:{}", text(&i["function"]), text(&i["file"]), i["line"]);
        println!("  text:       sha256 {}", text(&i["sha256"]));
        println!("  meaning:    sha256 {}", text(&i["meaning_sha256"]));
        println!("  file:       sha256 {}", text(&t["file_sha256"]));
        println!("  calls:      {}", list(&t["calls"]["functions"]));
        println!("  items:      {}", list(&t["calls"]["items"]));
    }
    println!("proof:        {}", text(&t["proof"]));
    println!("coverage:     {}", text(&b["unproved"]));
    println!("reached from: {}", list(&t["reached_from"]));
    let s = &t["source"];
    if !s.is_null() {
        println!(
            "source now:   text {}, meaning {}, items {}, program {}",
            text(&s["function"]),
            text(&s["meaning"]),
            text(&s["items"]),
            text(&s["program"])
        );
        println!("  its calls:  changed: {}", list(&s["changed_calls"]));
        println!("  files:      changed: {}", list(&s["changed_files"]));
        println!("  item files: changed: {}", list(&s["changed_item_files"]));
    }
}
