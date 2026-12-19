use std::fs::{self, File};
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use anyhow::{Context, Result, bail};
use clap::{Args, Parser, Subcommand};
use serde_json::json;

use rattle_evm::artifacts::{self, Built, sha256_hex};
use rattle_evm::codegen;
use rattle_evm::guard::{self, GeneratedCrate};
use rattle_evm::mir::analysis::{self, Domain};
use rattle_evm::mir::export::{self, Export};
use rattle_evm::mir::validate::validate;
use rattle_evm::oracle::Oracle;
use rattle_evm::tools::bazel::{self, Bazel, CrateDir};
use rattle_evm::tools::{anvil, solc};
use rattle_evm::wrapper::{self, Wrapper};
use rattle_evm::{RATTLE_REVISION, evmtest};

/// The `rattle_evm_export` target that each crate's BUILD.bazel declares.
const EXPORT_TARGET: &str = "evm";

#[derive(Parser)]
#[command(version, about = "Translate proved Rattle functions to EVM bytecode (RFC 0001)")]
struct Cli {
    #[command(subcommand)]
    command: Cmd,
}

#[derive(Args)]
struct Tools {
    #[arg(long, env = "RATTLE_EVM_SOLC", default_value = "solc")]
    solc: PathBuf,
    #[arg(long, env = "RATTLE_EVM_BAZEL", default_value = "bazel")]
    bazel: PathBuf,
    #[arg(long, env = "RATTLE_EVM_ANVIL", default_value = "anvil")]
    anvil: PathBuf,
}

#[derive(Args)]
struct Target {
    /// A Rattle library crate inside the `rattle/` Bazel module, e.g. rattle/examples/counter. Its BUILD.bazel
    /// declares a `rattle_evm_export` named `evm` that lists the functions to export.
    crate_dir: PathBuf,
    #[arg(long, default_value = "out")]
    out: PathBuf,
}

#[derive(Subcommand)]
enum Cmd {
    /// Prove the crate, export its MIR, prove the EVM guards, and write out/<crate>/.
    Build {
        #[command(flatten)]
        target: Target,
        #[command(flatten)]
        tools: Tools,
    },
    /// `build`, run the functions in Rattle's interpreter, then run the call matrix on a disposable Anvil node.
    Test {
        #[command(flatten)]
        target: Target,
        #[command(flatten)]
        tools: Tools,
    },
    /// Translate a MIR export to out/<crate>/. Does NOT check a Rattle proof: build.json says so.
    Translate {
        /// The adapter's export of a crate.
        mir: PathBuf,
        #[arg(long, default_value = "out")]
        out: PathBuf,
        #[arg(long, env = "RATTLE_EVM_SOLC", default_value = "solc")]
        solc: PathBuf,
    },
    /// Run the call matrix on an artifact directory, against an independent oracle.
    TestArtifacts {
        dir: PathBuf,
        /// An ORACLE file: one `<function> add <K>` line per exported function.
        #[arg(long)]
        oracle: PathBuf,
        #[arg(long, env = "RATTLE_EVM_ANVIL", default_value = "anvil")]
        anvil: PathBuf,
    },
    /// Check the toolchain: the Rattle checkout and compiler, the machine settings, solc, Anvil and Bazel.
    Doctor {
        /// The Rattle Bazel module.
        #[arg(long, default_value = "rattle")]
        module: PathBuf,
        #[command(flatten)]
        tools: Tools,
    },
}

fn main() -> ExitCode {
    match run(Cli::parse()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e:#}");
            ExitCode::FAILURE
        }
    }
}

fn run(cli: Cli) -> Result<()> {
    match cli.command {
        Cmd::Build { target, tools } => build(&target, &tools).map(|_| ()),
        Cmd::Test { target, tools } => {
            let proved = build(&target, &tools)?;
            let oracle = read_oracle(&proved.krate.dir.join("ORACLE"))?;
            let host = host_table(&proved, &tools)?;
            evm_tests(&proved.built.dir, &oracle, &tools.anvil, Some(&host))
        }
        Cmd::Translate { mir, out, solc } => {
            let bytes = fs::read(&mir).with_context(|| format!("could not read {}", mir.display()))?;
            let export = parse_export(&bytes, &mir)?;
            let built = artifacts::build(&artifacts::Options {
                export: &export,
                export_bytes: &bytes,
                out_root: &out,
                solc: &solc,
                proof: json!({ "status": "unchecked", "note": "translated directly from a MIR export; no Rattle proof was bound" }),
                inputs: vec![],
            })?;
            println!("Rattle proof: UNCHECKED (translate does not run or bind a Rattle proof)");
            report_built(&built);
            Ok(())
        }
        Cmd::TestArtifacts { dir, oracle, anvil } => evm_tests(&dir, &read_oracle(&oracle)?, &anvil, None),
        Cmd::Doctor { module, tools } => doctor(&module, &tools),
    }
}

fn report_built(built: &Built) {
    for (signature, selector) in &built.functions {
        println!("function:     {signature} selector {selector}");
    }
    println!("bytecode:     {} bytes creation, {} bytes runtime", built.creation_len, built.runtime_len);
    println!("output:       {}", built.dir.display());
}

fn parse_export(bytes: &[u8], path: &Path) -> Result<Export> {
    let text = std::str::from_utf8(bytes).with_context(|| format!("{} is not UTF-8", path.display()))?;
    export::parse(text).with_context(|| format!("could not decode {}", path.display()))
}

fn digest(path: &Path) -> Result<String> {
    Ok(sha256_hex(&fs::read(path).with_context(|| format!("could not read {}", path.display()))?))
}

fn file_name(p: &Path) -> String {
    p.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default()
}

/// The compiler `SOURCE_HASH` that every export must carry, from `rattle/COMPILER_HASH`. Required.
fn compiler_pin(module: &Path) -> Result<String> {
    let path = module.join("COMPILER_HASH");
    let text =
        fs::read_to_string(&path).with_context(|| format!("could not read the compiler pin {}", path.display()))?;
    let pin = text.trim();
    if pin.len() != 16 || !pin.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        bail!("{} must hold 16 lowercase hex digits, not `{pin}`", path.display());
    }
    Ok(pin.to_owned())
}

/// A crate that `build` proved and published, with what `test` needs next.
struct Proved {
    krate: CrateDir,
    export: Export,
    domains: Vec<Domain>,
    built: Built,
}

fn build(target: &Target, tools: &Tools) -> Result<Proved> {
    let krate = bazel::locate(&target.crate_dir)?;
    let bazel = Bazel { module: krate.module.clone(), program: tools.bazel.clone() };
    bazel.preflight()?;
    let pin = compiler_pin(&krate.module)?;
    let _lock = lock_generated(&krate.module)?;
    let snapshot = sources(&krate)?;
    // An invalid EVM.json fails here, before any proof, and never falls back to the pure ABI.
    let wrapper = Wrapper::load(&krate.dir).with_context(|| format!("in {}", krate.package))?;
    // The bytes used must be the bytes snapshotted, so the final source check covers them too.
    let config = format!("{}/{}", krate.package, wrapper::FILE);
    let snapshotted = snapshot.iter().find(|(name, _)| *name == config).map(|(_, sha)| sha.clone());
    if snapshotted != wrapper.as_ref().map(|w| sha256_hex(&w.bytes)) {
        bail!("{config} changed while it was read; run it again");
    }

    // 1. Prove the crate and export its MIR, in one Bazel build (rattle/defs.bzl ties them together).
    let export_target = format!("//{}:{EXPORT_TARGET}", krate.package);
    bazel.build(std::slice::from_ref(&export_target))?;
    let export_path = bazel.file(&export_target, "export")?;
    let theorem = bazel.file(&export_target, "theorem")?;
    let theorem_sha = digest(&theorem)?;
    let export_bytes = fs::read(&export_path).with_context(|| format!("could not read {}", export_path.display()))?;

    // 2. Read and check the export before spending a second proof on it.
    let export = parse_export(&export_bytes, &export_path)?;
    if export.compiler != pin {
        bail!(
            "the export was read by compiler {}, but {} pins compiler {pin}",
            export.compiler,
            krate.module.join("COMPILER_HASH").display()
        );
    }
    if export.package() != krate.package {
        bail!("{export_target} exported {}, which is not in {}", export.target, krate.package);
    }
    if bazel.nonempty_list_attributes(&export.target)?.iter().any(|a| a == "unproved") {
        bail!("{} lists unproved modules; rattle-evm needs a fully proved crate", export.target);
    }
    let mut domains = vec![];
    for f in &export.functions {
        validate(f)?;
        domains.push(analysis::domain(f)?);
    }
    // The contract's endpoints must resolve against the export before a second proof is spent on it.
    codegen::contract(&export, wrapper.as_ref().map(|w| &w.wrapper))
        .with_context(|| format!("in {}", krate.package))?;

    // 3. Prove that each EVM guard admits only inputs inside its function's precondition.
    let g = guard::guard_crate(&export, &domains);
    write_package(&krate.module, &g)?;
    let guard_target = format!("{}:proved", g.package());
    bazel.build(std::slice::from_ref(&guard_target))?;
    let guard_theorem = bazel.file(&guard_target, "theorem")?;

    // 4. The proofs, the export and the fingerprints must all describe one snapshot of the crate.
    let changed = changed_inputs(&snapshot, &sources(&krate)?);
    if !changed.is_empty() {
        bail!("the sources of {} changed during the build ({}); run it again", krate.package, changed.join(", "));
    }
    if digest(&theorem)? != theorem_sha {
        bail!("the theorem of {} changed during the build; run it again", export.target);
    }
    println!("Rattle proof: PASSED for {} and its dependencies", export.target);
    for (f, d) in export.functions.iter().zip(&domains) {
        println!(
            "Rattle proof: PASSED guard x ≤ {} lies inside the precondition of {}",
            d.max_input,
            f.qualified_name()
        );
    }

    // 5. Translate, fingerprinting the crate's sources and both theorems.
    let guard_functions: Vec<_> = export
        .functions
        .iter()
        .zip(&domains)
        .map(|(f, d)| json!({ "function": f.qualified_name(), "requires_max": d.max_input.to_string(), "ensures_offset": d.offset.to_string() }))
        .collect();
    let proof = json!({
        "status": artifacts::PROVED,
        "checked": "off",
        "crate": { "target": export_target, "proof_file": file_name(&theorem), "sha256": theorem_sha },
        "guard": {
            "target": guard_target,
            "proof_file": file_name(&guard_theorem),
            "sha256": digest(&guard_theorem)?,
            "functions": guard_functions,
        },
    });
    let built = artifacts::build_wrapped(
        &artifacts::Options {
            export: &export,
            export_bytes: &export_bytes,
            out_root: &target.out,
            solc: &tools.solc,
            proof,
            inputs: snapshot,
        },
        wrapper.as_ref(),
    )?;
    report_built(&built);
    Ok(Proved { krate, export, domains, built })
}

/// Serializes runs that write generated packages under `<module>/gen/`.
fn lock_generated(module: &Path) -> Result<File> {
    let dir = module.join("gen");
    fs::create_dir_all(&dir).with_context(|| format!("could not create {}", dir.display()))?;
    let lock = File::create(dir.join(".lock"))?;
    lock.lock().with_context(|| format!("could not lock {}", dir.display()))?;
    Ok(lock)
}

/// Replaces `<module>/gen/<name>/` with the generated package.
fn write_package(module: &Path, g: &GeneratedCrate) -> Result<()> {
    let dir = module.join("gen").join(&g.name);
    match fs::remove_dir_all(&dir) {
        Err(e) if e.kind() != ErrorKind::NotFound => {
            return Err(e).with_context(|| format!("could not remove {}", dir.display()));
        }
        _ => {}
    }
    for (path, text) in &g.files {
        let p = dir.join(path);
        fs::create_dir_all(p.parent().expect("a file under the package"))?;
        fs::write(&p, text).with_context(|| format!("could not write {}", p.display()))?;
    }
    Ok(())
}

/// The crate's own inputs and their SHA-256 digests, sorted by name: BUILD.bazel, EVM.json if present, and the
/// files under src/, specs/, lemmas/ and proofs/. Hidden and editor backup files are skipped, and symlinked directories are not
/// followed.
fn sources(krate: &CrateDir) -> Result<Vec<(String, String)>> {
    fn walk(d: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
        for e in fs::read_dir(d).with_context(|| format!("could not read {}", d.display()))? {
            let e = e?;
            let name = e.file_name();
            let name = name.to_string_lossy();
            if name.starts_with('.') || name.ends_with('~') {
                continue;
            }
            if e.file_type()?.is_dir() { walk(&e.path(), out)? } else { out.push(e.path()) }
        }
        Ok(())
    }
    let mut files = vec![krate.dir.join("BUILD.bazel")];
    let config = krate.dir.join(wrapper::FILE);
    // A dangling symlink still counts as present, so reading it fails instead of selecting the pure ABI.
    if config.symlink_metadata().is_ok() {
        files.push(config);
    }
    for sub in ["src", "specs", "lemmas", "proofs"] {
        let d = krate.dir.join(sub);
        if d.is_dir() {
            walk(&d, &mut files)?;
        }
    }
    let mut out = vec![];
    for path in files {
        let rel = path.strip_prefix(&krate.dir)?.to_string_lossy().into_owned();
        out.push((format!("{}/{rel}", krate.package), digest(&path)?));
    }
    out.sort();
    Ok(out)
}

/// The names of inputs added, removed or changed between two `sources` snapshots.
fn changed_inputs(before: &[(String, String)], after: &[(String, String)]) -> Vec<String> {
    let mut names: Vec<String> = before
        .iter()
        .filter(|e| !after.contains(e))
        .chain(after.iter().filter(|e| !before.contains(e)))
        .map(|(name, _)| name.clone())
        .collect();
    names.sort();
    names.dedup();
    names
}

fn read_oracle(path: &Path) -> Result<Oracle> {
    let text = fs::read_to_string(path).with_context(|| format!("could not read {}", path.display()))?;
    Oracle::parse(&text).with_context(|| format!("in {}", path.display()))
}

/// Runs each exported function in Rattle's interpreter on every input its guard admits.
fn host_table(proved: &Proved, tools: &Tools) -> Result<Vec<Vec<u128>>> {
    let bazel = Bazel { module: proved.krate.module.clone(), program: tools.bazel.clone() };
    let _lock = lock_generated(&proved.krate.module)?;
    let t = guard::table_crate(&proved.export, &proved.domains);
    write_package(&proved.krate.module, &t)?;
    let table_target = format!("{}:table", t.package());
    bazel.build(std::slice::from_ref(&table_target))?;
    let table = bazel.file(&table_target, "table")?;
    let expected: Vec<(&str, u128)> =
        proved.export.functions.iter().zip(&proved.domains).map(|(f, d)| (f.name(), d.max_input)).collect();
    let values = guard::parse_table(&fs::read_to_string(&table)?, &expected)?;
    for (name, max) in &expected {
        println!("Rattle host run: {name} on {} inputs (0..={max}) in Rattle's interpreter", max + 1);
    }
    Ok(values)
}

fn evm_tests(dir: &Path, oracle: &Oracle, anvil: &Path, host: Option<&[Vec<u128>]>) -> Result<()> {
    let report = evmtest::run(dir, anvil, oracle, host)?;
    for p in &report.passed {
        println!("PASS {p}");
    }
    for f in &report.failed {
        println!("FAIL {f}");
    }
    println!("EVM tests: {} passed, {} failed", report.passed.len(), report.failed.len());
    if !report.failed.is_empty() {
        bail!("{} EVM checks failed", report.failed.len());
    }
    Ok(())
}

/// Prints one line per check and fails if any failed.
fn doctor(module: &Path, tools: &Tools) -> Result<()> {
    let bazel = Bazel { module: module.to_path_buf(), program: tools.bazel.clone() };
    let rattle = bazel.rattle_module();
    let revision = Command::new("git").arg("-C").arg(&rattle).args(["rev-parse", "HEAD"]).output();
    let revision =
        revision.ok().filter(|o| o.status.success()).map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned());
    let bazel_version = fs::read_to_string(module.join(".bazelversion")).unwrap_or_default().trim().to_owned();
    let checks: Vec<(String, Result<()>)> = vec![
        (
            format!("vendor/rattle is at {RATTLE_REVISION}"),
            match revision {
                Some(r) if r == RATTLE_REVISION => Ok(()),
                Some(r) => Err(anyhow::anyhow!("it is at {r}; run `git submodule update --init`")),
                None => Err(anyhow::anyhow!("not checked out; run `git submodule update --init`")),
            },
        ),
        ("the module can build".to_owned(), bazel.preflight()),
        ("rattle/COMPILER_HASH is a pin".to_owned(), compiler_pin(module).map(|_| ())),
        (format!("solc is {}", solc::VERSION), solc::check_version(&tools.solc)),
        (format!("anvil is {}", anvil::VERSION), anvil::check_version(&tools.anvil)),
        (format!("bazel is {bazel_version}"), check_bazel(&tools.bazel, &bazel_version)),
    ];
    let mut failed = 0;
    for (what, result) in checks {
        match result {
            Ok(()) => println!("ok   {what}"),
            Err(e) => {
                failed += 1;
                println!("FAIL {what}: {e:#}");
            }
        }
    }
    if failed > 0 {
        bail!("{failed} toolchain checks failed");
    }
    Ok(())
}

fn check_bazel(program: &Path, version: &str) -> Result<()> {
    let out = Command::new(program)
        .arg("--version")
        .output()
        .with_context(|| format!("could not run {}", program.display()))?;
    let text = String::from_utf8_lossy(&out.stdout);
    if !out.status.success() || version.is_empty() || text.trim() != format!("bazel {version}") {
        bail!("{} reports `{}`", program.display(), text.trim());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::changed_inputs;

    #[test]
    fn changed_inputs_name_added_removed_and_edited_files() {
        let entry = |name: &str, sha: &str| (name.to_owned(), sha.to_owned());
        let before = [entry("p/BUILD.bazel", "a"), entry("p/EVM.json", "b"), entry("p/src/lib.rt", "c")];
        let after = [entry("p/BUILD.bazel", "a"), entry("p/src/lib.rt", "d"), entry("p/src/new.rt", "e")];
        assert_eq!(changed_inputs(&before, &after), ["p/EVM.json", "p/src/lib.rt", "p/src/new.rt"]);
        assert!(changed_inputs(&before, &before).is_empty());
    }
}
