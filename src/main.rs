use anyhow::{Context, Result, bail};
use clap::{Args, Parser, Subcommand};
use rattle_evm::artifacts::{self, sha256_hex};
use rattle_evm::bazel::{self, Bazel};
use rattle_evm::{evmtest, export, guard, validate};
use serde_json::json;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

#[derive(Parser)]
#[command(version, about = "Translate one proved Rattle function to EVM bytecode (RFC 0001)")]
struct Cli {
    #[command(subcommand)]
    command: Cmd,
}

#[derive(Args)]
struct Tools {
    #[arg(long, env = "RATTLE_EVM_SOLC", default_value = "solc")]
    solc: PathBuf,
    #[arg(long, env = "RATTLE_EVM_BAZEL", default_value = "bazelisk")]
    bazel: PathBuf,
    #[arg(long, env = "RATTLE_EVM_ANVIL", default_value = "anvil")]
    anvil: PathBuf,
}

#[derive(Args)]
struct Target {
    /// A Rattle library crate inside the `rattle/` Bazel module, e.g. rattle/examples/counter.
    crate_dir: PathBuf,
    /// The function to export; its Bazel target is `<function>.export` in the crate's package.
    #[arg(long, default_value = "increment")]
    function: String,
    #[arg(long, default_value = "out")]
    out: PathBuf,
}

#[derive(Subcommand)]
enum Cmd {
    /// Prove the crate, export the function's MIR, prove the EVM guard, and write out/<crate>/.
    Build {
        #[command(flatten)]
        target: Target,
        #[command(flatten)]
        tools: Tools,
    },
    /// `build`, then deploy on a disposable Anvil node and run the RFC 0001 call matrix.
    Test {
        #[command(flatten)]
        target: Target,
        #[command(flatten)]
        tools: Tools,
    },
    /// Translate a MIR export to out/<crate>/. Does NOT check a Rattle proof: build.json says so.
    Translate {
        /// The adapter's export of one function.
        mir: PathBuf,
        #[arg(long, default_value = "out")]
        out: PathBuf,
        #[arg(long, env = "RATTLE_EVM_SOLC", default_value = "solc")]
        solc: PathBuf,
    },
    /// Deploy an artifact directory on a disposable Anvil node and run the RFC 0001 call matrix.
    TestArtifacts {
        dir: PathBuf,
        /// The independent oracle: the function is `x + K` where that fits in the parameter type.
        #[arg(long)]
        oracle_add: u128,
        #[arg(long, env = "RATTLE_EVM_ANVIL", default_value = "anvil")]
        anvil: PathBuf,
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
            let dir = build(&target, &tools)?;
            let k = oracle(&target.crate_dir)?;
            let host = host_table(&target, &tools)?;
            evm_tests(&dir, k, &tools.anvil, Some(&host))
        }
        Cmd::Translate { mir, out, solc } => {
            let built = artifacts::build(&artifacts::Options {
                mir_export: &mir,
                out_root: &out,
                solc: &solc,
                compiler_hash: None,
                proof: json!({ "status": "unchecked", "note": "translated directly from a MIR export; no Rattle proof was bound" }),
                extra_inputs: vec![],
            })?;
            println!("Rattle proof: UNCHECKED (translate does not run or bind a Rattle proof)");
            report_built(&built);
            Ok(())
        }
        Cmd::TestArtifacts { dir, oracle_add, anvil } => evm_tests(&dir, oracle_add, &anvil, None),
    }
}

fn report_built(built: &artifacts::Built) {
    println!("function:     {} selector {}", built.signature, built.selector);
    println!("bytecode:     {} bytes creation, {} bytes runtime", built.creation_len, built.runtime_len);
    println!("output:       {}", built.dir.display());
}

/// The single file a Bazel target built with one of these extensions.
fn one(files: &[PathBuf], extensions: &[&str], target: &str) -> Result<PathBuf> {
    let found: Vec<&PathBuf> =
        files.iter().filter(|f| f.extension().is_some_and(|e| extensions.iter().any(|x| e == *x))).collect();
    match found.as_slice() {
        [it] => Ok((*it).clone()),
        _ => bail!("{target} built {} {extensions:?} files: {files:?}", found.len()),
    }
}

/// A library's `ProofInfo.theorem` is its `.typing` file, which the typing step writes only after reading the
/// crate's checked `.theorem`; a program's is the `.theorem` itself (vendor/rattle/rattle/bazel/proofs.bzl).
const PROOF: &[&str] = &["typing", "theorem"];

fn build(target: &Target, tools: &Tools) -> Result<PathBuf> {
    let (module, package, krate) = bazel::locate(&target.crate_dir)?;
    let bazel = Bazel { module: module.clone(), program: tools.bazel.clone() };

    // 1. Prove the crate and export its MIR, in one Bazel build (rattle/defs.bzl ties them together).
    let export_target = format!("//{package}:{}.export", target.function);
    bazel.build(std::slice::from_ref(&export_target))?;
    let files = bazel.files(&export_target)?;
    let mir = one(&files, &["txt"], &export_target)?;
    let theorem = one(&files, PROOF, &export_target)?;

    // 2. Read and check the export before spending a second proof on it.
    let export = export::parse(&fs::read_to_string(&mir)?).with_context(|| format!("could not decode {}", mir.display()))?;
    let f = &export.function;
    if f.crate_name != krate || f.name() != target.function {
        bail!("{export_target} exported {}, not {krate}::{}", f.qualified_name(), target.function);
    }
    validate::validate(f)?;
    let domain = guard::domain(f)?;

    // 3. Prove that the EVM guard admits only inputs inside the precondition.
    let g = guard::guard_crate(f, &package, domain);
    let guard_dir = module.join("gen").join(&g.name);
    let _ = fs::remove_dir_all(&guard_dir);
    for (path, text) in &g.files {
        let p = guard_dir.join(path);
        fs::create_dir_all(p.parent().unwrap())?;
        fs::write(&p, text)?;
    }
    let guard_target = format!("//gen/{}:proved", g.name);
    bazel.build(std::slice::from_ref(&guard_target))?;
    let guard_theorem = one(&bazel.files(&guard_target)?, PROOF, &guard_target)?;
    println!(
        "Rattle proof: PASSED for {} and its dependencies; guard x ≤ {} proved inside its precondition",
        f.qualified_name(),
        domain.max_input
    );

    // 4. Translate, fingerprinting the crate's sources and both theorems.
    let pin_file = module.join("COMPILER_HASH");
    let pin = fs::read_to_string(&pin_file).ok().map(|s| s.trim().to_owned());
    let mut extra_inputs = vec![];
    for source in sources(&target.crate_dir.canonicalize()?)? {
        let name = format!("{package}/{}", source.strip_prefix(target.crate_dir.canonicalize()?)?.display());
        extra_inputs.push((name, source));
    }
    let digest = |p: &Path| -> Result<String> { Ok(sha256_hex(&fs::read(p)?)) };
    let proof = json!({
        "status": "proved",
        "checked": "off",
        "crate": { "target": export_target, "proof_file": file_name(&theorem), "sha256": digest(&theorem)? },
        "guard": {
            "target": guard_target,
            "requires_max": domain.max_input.to_string(),
            "ensures_offset": domain.offset.map(|k| k.to_string()),
            "proof_file": file_name(&guard_theorem),
            "sha256": digest(&guard_theorem)?,
        },
    });
    let built = artifacts::build(&artifacts::Options {
        mir_export: &mir,
        out_root: &target.out,
        solc: &tools.solc,
        compiler_hash: pin.as_deref(),
        proof,
        extra_inputs,
    })?;
    report_built(&built);
    Ok(built.dir)
}

fn file_name(p: &Path) -> String {
    p.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default()
}

/// The crate's own inputs: BUILD.bazel and everything under src/, specs/, lemmas/ and proofs/, sorted.
fn sources(dir: &Path) -> Result<Vec<PathBuf>> {
    let mut out = vec![dir.join("BUILD.bazel")];
    fn walk(d: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
        for e in fs::read_dir(d)? {
            let p = e?.path();
            if p.is_dir() { walk(&p, out)? } else { out.push(p) }
        }
        Ok(())
    }
    for sub in ["src", "specs", "lemmas", "proofs"] {
        if dir.join(sub).is_dir() {
            walk(&dir.join(sub), &mut out)?;
        }
    }
    out.sort();
    Ok(out)
}

/// The example's independent oracle, from its ORACLE file: `add K` means the function is `x + K` where that fits.
fn oracle(crate_dir: &Path) -> Result<u128> {
    let path = crate_dir.join("ORACLE");
    let text = fs::read_to_string(&path).with_context(|| format!("could not read {}", path.display()))?;
    match text.trim().split_once(' ') {
        Some(("add", k)) => Ok(k.parse().with_context(|| format!("bad constant in {}", path.display()))?),
        _ => bail!("{} must say `add K`", path.display()),
    }
}

/// Runs the function in Rattle's interpreter for every input the guard admits.
fn host_table(target: &Target, tools: &Tools) -> Result<Vec<u128>> {
    let (module, package, _) = bazel::locate(&target.crate_dir)?;
    let bazel = Bazel { module: module.clone(), program: tools.bazel.clone() };
    let mir = target.out.join(crate_name(&target.crate_dir)?).join("mir.txt");
    let export = export::parse(&fs::read_to_string(&mir)?)?;
    let domain = guard::domain(&export.function)?;
    let t = guard::table_crate(&export.function, &package, domain);
    let dir = module.join("gen").join(&t.name);
    let _ = fs::remove_dir_all(&dir);
    for (path, text) in &t.files {
        let p = dir.join(path);
        fs::create_dir_all(p.parent().unwrap())?;
        fs::write(&p, text)?;
    }
    let table_target = format!("//gen/{}:table", t.name);
    bazel.build(std::slice::from_ref(&table_target))?;
    let table = one(&bazel.files(&table_target)?, &["txt"], &table_target)?;
    let values = guard::parse_table(&fs::read_to_string(&table)?, domain.max_input)?;
    println!("Rattle host run: {} inputs (0..={}) through Rattle's interpreter", values.len(), domain.max_input);
    Ok(values)
}

fn crate_name(crate_dir: &Path) -> Result<String> {
    Ok(bazel::locate(crate_dir)?.2)
}

fn evm_tests(dir: &Path, k: u128, anvil: &Path, host: Option<&[u128]>) -> Result<()> {
    let max = 255u128; // The milestone's only parameter type is u8; validate() enforces it.
    let report = evmtest::run(dir, anvil, &move |x| x.checked_add(k).filter(|&y| y <= max), host)?;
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
