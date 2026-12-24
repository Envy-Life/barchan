//! The commands on programs (RFC 0030): `build`, `check`, `trace` and `translate --program`.

use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, anyhow, bail};
use serde_json::{Value, json};

use barchan::artifacts::{self, Built, Proved};
use barchan::diagnostics::{
    ArtifactReport, Category, Diagnostic, KnownFailure, OutputFormat, Stage, VerificationLayer,
};
use barchan::inputs;
use barchan::lang::ir::Program;
use barchan::lang::project::Source;
use barchan::lang::publish;
use barchan::mir::export::Export;
use barchan::mir::validate::validate_export;
use barchan::timings::Timings;
use barchan::tools::bazel::CrateDir;
use barchan::tools::solc::{self, Profile};

use crate::{
    BuildContext, BuildOptions, CmdResult, CommandFailure, CommandSuccess, ResultExt, Target, Tools,
    best_effort_failure_artifacts, built_json, export_and_validate, parse_export, prepare_repo_workspace,
    prepare_standalone_workspace, preserved_unchecked_artifact, proof_record, prove_guards, report_built,
};

/// A published program.
pub(crate) struct ProgramBuild {
    built: Built,
    name: String,
    contract: String,
    /// The label of the items' crate.
    target: Option<String>,
    proof_status: String,
    coverage: Value,
    /// Absent without items, whose build proves nothing.
    timings: Option<Timings>,
}

impl ProgramBuild {
    pub(crate) fn success(&self) -> CommandSuccess {
        let mut result = built_json(&self.name, self.target.as_deref().unwrap_or_default(), &self.built);
        result["target"] = json!(self.target);
        result["contract"] = json!(self.contract);
        result["proof_status"] = json!(self.proof_status);
        result["coverage"] = self.coverage.clone();
        if let Some(timings) = &self.timings {
            result["timings"] = timings.json();
        }
        let mut artifacts = ArtifactReport::current(&self.built.dir, &self.proof_status);
        let unproved = publish::unproved_functions(&self.coverage);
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
    let source = Source::load(&target.crate_dir, tools.module.as_deref()).at_stage_with(Stage::Config, fail)?;
    let timings = Timings::start();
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
        None => prepare_standalone_workspace(target, tools, build_opts, Some(&source))?,
        Some(_) => prepare_repo_workspace(target, tools, build_opts, item_crate.as_ref())?,
    };
    let staged = ws.precomputed_snapshot.take();
    if let Some(staged) = &staged {
        source.require_staged(staged, &ws.krate.package).at_stage_with(Stage::Config, fail)?;
    }
    let mut ctx = BuildContext::new(ws, timings).at_stage_with(Stage::Toolchain, fail)?;
    if let Some(krate) = item_crate {
        ctx.item_package = krate.package;
    }
    if let Some(library) = &source.library {
        ctx.item_package = library.package();
    }
    ctx.snapshot = source.snapshot.clone();
    ctx.program = Some(source);
    let checked = export_and_validate(&mut ctx, target)?;
    let (guard_target, guard_theorem) = prove_guards(&mut ctx, &checked, target)?;
    let source = ctx.program.as_ref().expect("set above");
    source.require_unchanged().at_stage_with(Stage::Publication, fail)?;
    if let Some(staged) = &staged {
        let now = staged_now(source, &ctx).at_stage_with(Stage::Publication, fail)?;
        let changed = inputs::changed(staged, &now);
        if !changed.is_empty() {
            let e = anyhow!("the staged copy of {} changed during the build ({})", source.name, changed.join(", "));
            return Err(CommandFailure::new(Stage::Publication, e, fail()));
        }
    }
    let proof = proof_record(&checked, guard_target, &guard_theorem, target, format)?;
    let mut inputs = vec![("crate_mir".to_owned(), checked.crate_mir.sha256.clone())];
    inputs.extend(ctx.snapshot.iter().cloned());
    // `ctx.lock` is held to here: another project that shares the crate generates the same guard package.
    let mut program =
        publish_program(source, Some((&checked.export, &checked.export_bytes)), proof, inputs, &publication)
            .at_stage_with(Stage::Solc, fail)?;
    ctx.timings.lap(Stage::Publication.as_str());
    program.timings = Some(ctx.timings);
    Ok(program)
}

/// The digests of what Bazel proved: the project's package, and the library's if that defines the items.
fn staged_now(source: &Source, ctx: &BuildContext) -> Result<Vec<(String, String)>> {
    let mut files = inputs::snapshot(&ctx.krate)?;
    if let Some(library) = &source.library {
        let (module, package) = (ctx.krate.module.clone(), library.package());
        files.extend(inputs::snapshot(&CrateDir { dir: module.join(&package), module, package })?);
    }
    Ok(files)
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
        timings: None,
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
    let source = Source::load(dir, None).at_stage(Stage::Config)?;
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

/// Fails unless `program` keeps the state of the layout at `old`: it names every field that it would misread.
fn check_layout(program: &Program, old: &Path) -> Result<Value> {
    let found = publish::compare_layout(program, old).map_err(|e| {
        let what = format!("cannot read a storage layout from {}", old.display());
        // It has its own advice.
        if e.is::<KnownFailure>() {
            return e.context(what);
        }
        let next = "Pass the artifact directory of the deployed program, such as out/<name>, or a JSON file with solc's \
                    `storageLayout`.";
        Diagnostic::new(Category::ConfigError, Stage::Config, format!("{what}: {e:#}"), next).into()
    })?;
    if found.changes.is_empty() {
        return Ok(found.json());
    }
    let lines = found.changes.iter().map(|change| format!("\n  {change}"));
    let notes = found.notes.iter().map(|note| format!("\n  note: {note}"));
    bail!(Diagnostic::new(
        Category::ArtifactConflict,
        Stage::Config,
        format!(
            "{} would misread the storage of {}:{}",
            program.name,
            old.display(),
            lines.chain(notes).collect::<String>()
        ),
        "Keep each old field at its place with its type, and add new ones after them. For a program that was deployed \
         before Barchan packed fields, write `layout whole` after the bases of the contract.",
    ))
}

/// Prints what `check` found in `program`, which `result` holds as the manifest's sections.
fn print_program(program: &Program, result: &Value) {
    println!("program:      {} ({} source files)", program.name, program.sources.files.len());
    print_outside_files(program);
    println!("contracts:    {} (most derived first)", program.linearization.join(", "));
    if let Some(layout) = result.get("layout") {
        println!("layout:       {}", text(&layout["rule"]));
    }
    for (f, row) in program.storage.iter().zip(result["storage"].as_array().into_iter().flatten()) {
        let offset = row.get("offset").map(|n| format!(" byte {n}")).unwrap_or_default();
        let region = if row.get("region").is_some() { "transient " } else { "" };
        println!("storage:      {region}slot {}{offset} {}.{}", f.slot, f.contract, f.name);
    }
    for i in &program.immutables {
        println!("immutable:    {}", i.qualified_name());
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
        println!("constructor:  {}", result["constructor"]["mutability"].as_str().unwrap_or("nonpayable"));
        print_implementation(&result["constructor"]);
    }
    if let Some(receive) = result.get("receive") {
        println!("receive:      payable");
        print_implementation(receive);
    }
    if let Some(fallback) = result.get("fallback") {
        println!("fallback:     {}", text(&fallback["mutability"]));
        print_implementation(fallback);
    }
    for e in result.get("errors").and_then(Value::as_array).into_iter().flatten() {
        println!("error:        {} selector {}", text(&e["signature"]), text(&e["selector"]));
    }
    for c in &program.children {
        println!("creates:      {}", c.name);
    }
}

/// Checks the program in `dir` with no external tool, and shows what each entry point runs. With `old`, a published
/// layout, also checks that the program keeps the state stored under it.
pub(crate) fn check(dir: &Path, old: Option<&Path>, format: OutputFormat) -> CmdResult {
    let source = Source::read(dir).at_stage(Stage::Config)?;
    let program = &source.program;
    let upgrade = old.map(|old| check_layout(program, old)).transpose().at_stage(Stage::Config)?;
    let coverage = publish::coverage(program, "not checked");
    let mut result = json!({ "name": source.name, "contract": program.name });
    for (key, value) in publish::sections(program) {
        result[key] = value;
    }
    result["coverage"] = coverage.clone();
    if let Some(upgrade) = &upgrade {
        result["upgrade"] = upgrade.clone();
    }
    if format == OutputFormat::Human {
        print_program(program, &result);
        if let (Some(upgrade), Some(old)) = (&upgrade, old) {
            println!("upgrade:      keeps the storage of {}; new: {}", old.display(), list(&upgrade["appended"]));
            for note in upgrade["notes"].as_array().into_iter().flatten() {
                println!("  note:       {}", text(note));
            }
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
    let built = publish::published(artifact_dir).at_stage(Stage::Status)?;
    let bytecode = match solc::check_version(solc) {
        Ok(()) => {
            built.check_reproduced(solc).at_stage(Stage::Status)?;
            json!({ "status": "reproduced", "note": format!("solc {} compiles the Yul to it", solc::VERSION) })
        }
        Err(e) => json!({ "status": "not checked", "note": format!("{e:#}") }),
    };
    let current = source.map(Source::read).transpose().at_stage(Stage::Config)?;
    let current = current.as_ref().map(|s| publish::Current { program: &s.program, inputs: &s.snapshot });
    let mut t = publish::trace(&built, function, current.as_ref()).at_stage(Stage::Status)?;
    t["build"]["bytecode"] = bytecode;
    if format == OutputFormat::Human {
        print_trace(&t);
    }
    Ok(CommandSuccess { verification_layer: VerificationLayer::none(), artifacts: None, result: t })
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
    for (contract, functions) in c["program_code"]["children"].as_object().into_iter().flatten() {
        println!("              and of {contract}, which it creates: {}", list(functions));
    }
    println!("execution:    {}", status("execution"));
    println!("Lean theorem: {}", status("lean_runtime_theorem"));
    for reason in c["lean_runtime_theorem"]["unmodelled"].as_array().into_iter().flatten() {
        println!("  no SPEC can describe the contract: {}", text(reason));
    }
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
        if !t["calls"]["creates"].is_null() {
            println!("  creates:    {}", list(&t["calls"]["creates"]));
        }
    }
    println!("proof:        {}", text(&t["proof"]));
    println!("coverage:     {}", text(&b["unproved"]));
    if !t["child"].is_null() {
        println!("runs in:      {}, which {} creates", text(&t["child"]), text(&b["contract"]));
    }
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
        let item_files = &s["changed_item_files"];
        println!(
            "  item files: changed: {}",
            if item_files.is_null() { "unknown".to_owned() } else { list(item_files) }
        );
    }
}
