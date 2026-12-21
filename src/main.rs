use std::collections::BTreeMap;
use std::fs;
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context, Result, bail};
use clap::{ArgGroup, Args, Parser, Subcommand};
use serde_json::json;

use rattle_evm::artifacts::{self, Built, sha256_hex};
use rattle_evm::benchmark;
use rattle_evm::codegen;
use rattle_evm::contract::{Plan, Runner};
use rattle_evm::evmtest::ArtifactSet;
use rattle_evm::evmtest::plan::{self as word_plan, HostRows};
use rattle_evm::guard;
use rattle_evm::inputs::{self, digest};
use rattle_evm::mir::analysis::{self, Model};
use rattle_evm::mir::export::{self, CompilerHash, Export};
use rattle_evm::mir::validate::validate_export;
use rattle_evm::oracle::Oracle;
use rattle_evm::scenarios::{Deployments, Scenarios, SetSource, Sets, sets};
use rattle_evm::tools::bazel::{self, Bazel, CrateDir};
use rattle_evm::tools::{anvil, solc};
use rattle_evm::vectors::Vectors;
use rattle_evm::wrapper::{Source, Wrapper, WrapperFile};
use rattle_evm::{RATTLE_REVISION, evmtest};

/// The `rattle_evm_export` target that each crate's BUILD.bazel declares.
const EXPORT_TARGET: &str = "evm";

#[derive(Parser)]
#[command(
    version,
    about = "An experimental compiler from proved Rattle functions and contract plans to EVM bytecode via Yul"
)]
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
        /// For a stateful contract plan (RFC 0006): write the `rattle-evm.deployment/1` record of every
        /// transaction here, outside the artifact directory, if every check passes.
        #[arg(long)]
        record: Option<PathBuf>,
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
    /// Run the call matrix on an artifact directory, against an independent oracle. Runs no Rattle: the
    /// directory's `proof.status` stays whatever `build` or `translate` recorded.
    TestArtifacts {
        /// An artifact directory written by `build`, `test` or `translate`, e.g. out/counter.
        dir: PathBuf,
        /// An ORACLE file: one `<function> add <K>` or `<function> piecewise <T> <A> <M>` line per exported function,
        /// for a contract plan one `<endpoint> <model>` line per endpoint, with a model of `transfer`,
        /// `transfer_swapped`, `covers`, `spend`, `mul`, `div`, `select` or `select_swapped`, or for
        /// a stateful plan `ledger supply <root> balances <root>`,
        /// `token supply <root> balances <root> allowances <root>` or
        /// `managed owner <root> minters <root> supply <root> balances <root> allowances <root>`.
        #[arg(long)]
        oracle: PathBuf,
        /// A VECTORS file with the inputs of a contract plan's endpoints (RFC 0010).
        #[arg(long, conflicts_with = "scenarios")]
        vectors: Option<PathBuf>,
        /// A SCENARIOS file with the transactions for a stateful contract plan (RFC 0006).
        #[arg(long)]
        scenarios: Option<PathBuf>,
        /// With `--scenarios`: write the `rattle-evm.deployment/1` record here, outside DIR, if every check
        /// passes. `verification/replay.sh` replays a record through the Lean model.
        #[arg(long, requires = "scenarios")]
        record: Option<PathBuf>,
        #[arg(long, env = "RATTLE_EVM_ANVIL", default_value = "anvil")]
        anvil: PathBuf,
    },
    /// RFC 0018: run a multi-contract SCENARIOS file on several artifact sets, each under its ORACLE.
    #[command(group(ArgGroup::new("artifact_sets").args(["sets", "solidity_sets"]).required(true).multiple(true)))]
    TestDeployments {
        /// A SCENARIOS file that names its contracts and their artifact sets in `contract <name> <set>` lines.
        scenarios: PathBuf,
        /// One artifact set: its name in the `contract` lines, a published artifact directory, and the ORACLE
        /// of what it deploys (a `token`, `pool` or `double` line). Repeat for every set, such as a pool and its
        /// two tokens: `--set pool out/pool rattle/examples/pool/ORACLE --set token out/token ...`.
        #[arg(long = "set", num_args = 3, value_names = ["NAME", "DIR", "ORACLE"])]
        sets: Vec<String>,
        /// One artifact set compiled from a hand-written Solidity file with one contract, which is not proved,
        /// such as the pool's misbehaving token: `--solidity-set double tests/fixtures/pool/TokenDouble.sol
        /// tests/fixtures/pool/double.ORACLE`. Like a `set <name> solidity <file> <ORACLE>` line of `SETS`.
        #[arg(long = "solidity-set", num_args = 3, value_names = ["NAME", "FILE", "ORACLE"])]
        solidity_sets: Vec<String>,
        /// Write the record of every transaction here, outside every DIR, if every check passes.
        #[arg(long)]
        record: Option<PathBuf>,
        #[arg(long, env = "RATTLE_EVM_SOLC", default_value = "solc")]
        solc: PathBuf,
        #[arg(long, env = "RATTLE_EVM_ANVIL", default_value = "anvil")]
        anvil: PathBuf,
    },
    /// RFC 0020: benchmark the Rattle pool and tokens against Solidity reference contracts on fresh Anvil nodes.
    Benchmark {
        /// Published artifact directory for the Rattle `pool` contract.
        #[arg(long)]
        pool: PathBuf,
        /// Published artifact directory for the Rattle `token` contract (`X`).
        #[arg(long)]
        token: PathBuf,
        /// Published artifact directory for the alternate-layout Rattle `token_alt` contract (`Y`).
        #[arg(long)]
        token_alt: PathBuf,
        /// Hand-written Solidity reference pool (`ReferencePool.sol`).
        #[arg(long)]
        reference_pool: PathBuf,
        /// Hand-written Solidity reference token (`ReferenceToken.sol`).
        #[arg(long)]
        reference_token: PathBuf,
        /// Write the structured JSON benchmark report here, outside every artifact directory, if all checks pass.
        #[arg(long)]
        out: PathBuf,
        /// Optionally write the Markdown comparison tables here, outside every artifact directory.
        #[arg(long)]
        markdown: Option<PathBuf>,
        #[arg(long, env = "RATTLE_EVM_SOLC", default_value = "solc")]
        solc: PathBuf,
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
        Cmd::Test { target, tools, record } => {
            let proved = build(&target, &tools)?;
            let oracle = read_oracle(&proved.krate.dir.join("ORACLE"))?;
            // Words cannot be enumerated, so a contract plan is tested on listed inputs, and only a plan is: a
            // stateful plan on listed transactions (RFC 0006), a pure one on listed calls (RFC 0010).
            let vectors_path = proved.krate.dir.join("VECTORS");
            let scenarios_path = proved.krate.dir.join("SCENARIOS");
            let plan = match proved.wrapper.as_ref().map(|w| &w.wrapper) {
                Some(Wrapper::Contract(plan)) => Some(plan),
                _ => None,
            };
            if plan.is_some_and(|p| p.runner() == Runner::Scenarios) {
                if vectors_path.exists() || !scenarios_path.exists() {
                    bail!(
                        "{} has a stateful contract plan: it needs {} and no VECTORS",
                        proved.krate.package,
                        scenarios_path.display()
                    );
                }
                let text = fs::read_to_string(&scenarios_path)
                    .with_context(|| format!("could not read {}", scenarios_path.display()))?;
                if Deployments::is_multi(&text) {
                    let record = record.as_deref();
                    return test_deployments(&proved, oracle, &scenarios_path, &text, &target, &tools, record);
                }
                let record = record.map(|r| record_path(&[&proved.built.dir], &r)).transpose()?;
                let scenarios = read_scenarios(&scenarios_path)?;
                // The items' arithmetic is proved; the host run covers it only for the pure plans that share them.
                println!("Rattle host run: none (a stateful plan's items are not run in Rattle's interpreter)");
                return match record.as_deref() {
                    Some(path) => {
                        let (result, steps) =
                            evmtest::run_scenarios(&proved.built.dir, &tools.anvil, &oracle, &scenarios)?;
                        report_recorded(result, &steps, Some(path))
                    }
                    None => {
                        report(evmtest::run_scenarios_report(&proved.built.dir, &tools.anvil, &oracle, &scenarios)?)
                    }
                };
            }
            if record.is_some() {
                bail!("--record applies only to a stateful contract plan, which {} is not", proved.krate.package);
            }
            if scenarios_path.exists() {
                bail!("{} applies only to a stateful contract plan", scenarios_path.display());
            }
            if let Some(plan) = plan {
                if !vectors_path.exists() {
                    bail!("{} has a contract plan but no {}", proved.krate.package, vectors_path.display());
                }
                let vectors = read_vectors(&vectors_path)?;
                let host = word_host_table(&proved, plan, &oracle, &vectors, &tools)?;
                report(evmtest::run_contract(&proved.built.dir, &tools.anvil, &oracle, &vectors, Some(&host))?)
            } else {
                if vectors_path.exists() {
                    bail!(
                        "{} applies only to an EVM.json version 2 contract plan; {} tests every admitted input",
                        vectors_path.display(),
                        proved.krate.package
                    );
                }
                let host = host_table(&proved, &tools)?;
                report(evmtest::run(&proved.built.dir, &tools.anvil, &oracle, Some(&host))?)
            }
        }
        Cmd::Translate { mir, out, solc } => {
            let bytes = fs::read(&mir).with_context(|| format!("could not read {}", mir.display()))?;
            let export = parse_export(&bytes, &mir)?;
            let built = artifacts::build(
                &artifacts::Options {
                    export: &export,
                    export_bytes: &bytes,
                    out_root: &out,
                    solc: &solc,
                    proof: json!({ "status": "unchecked", "note": "translated directly from a MIR export; no Rattle proof was bound" }),
                    inputs: vec![],
                },
                None,
            )?;
            println!("Rattle proof: UNCHECKED (translate does not run or bind a Rattle proof)");
            report_built(&built);
            Ok(())
        }
        Cmd::TestArtifacts { dir, oracle, vectors, scenarios, record, anvil } => {
            let oracle = read_oracle(&oracle)?;
            if let Some(s) = scenarios {
                let record = record.map(|r| record_path(&[&dir], &r)).transpose()?;
                let scenarios = read_scenarios(&s)?;
                return match record.as_deref() {
                    Some(path) => {
                        let (result, steps) = evmtest::run_scenarios(&dir, &anvil, &oracle, &scenarios)?;
                        report_recorded(result, &steps, Some(path))
                    }
                    None => report(evmtest::run_scenarios_report(&dir, &anvil, &oracle, &scenarios)?),
                };
            }
            report(match vectors {
                Some(v) => evmtest::run_contract(&dir, &anvil, &oracle, &read_vectors(&v)?, None)?,
                None => evmtest::run(&dir, &anvil, &oracle, None)?,
            })
        }
        Cmd::TestDeployments { scenarios, sets, solidity_sets, record, solc, anvil } => {
            let text =
                fs::read_to_string(&scenarios).with_context(|| format!("could not read {}", scenarios.display()))?;
            let d = Deployments::parse(&text).with_context(|| format!("in {}", scenarios.display()))?;
            let mut artifact_sets = BTreeMap::new();
            let mut dirs = vec![];
            let mut add = |name: &String, set: ArtifactSet| -> Result<()> {
                if artifact_sets.insert(name.clone(), set).is_some() {
                    bail!("set {name} is given twice");
                }
                Ok(())
            };
            for set in sets.chunks(3) {
                let [name, dir, oracle] = set else { bail!("--set takes a name, a directory and an ORACLE") };
                let dir = PathBuf::from(dir);
                add(name, ArtifactSet::published(&dir, &read_oracle(Path::new(oracle))?)?)?;
                dirs.push(dir);
            }
            for set in solidity_sets.chunks(3) {
                let [name, source, oracle] = set else {
                    bail!("--solidity-set takes a name, a Solidity file and an ORACLE")
                };
                add(name, solidity_set(&solc, name, Path::new(source), Path::new(oracle))?)?;
            }
            let dirs: Vec<&Path> = dirs.iter().map(PathBuf::as_path).collect();
            let record = record.map(|r| record_path(&dirs, &r)).transpose()?;
            match record.as_deref() {
                Some(path) => {
                    let (result, steps) = evmtest::run_deployments(&artifact_sets, &anvil, &d)?;
                    report_recorded(result, &steps, Some(path))
                }
                None => report(evmtest::run_deployments_report(&artifact_sets, &anvil, &d)?),
            }
        }
        Cmd::Benchmark { pool, token, token_alt, reference_pool, reference_token, out, markdown, solc, anvil } => {
            run_benchmark(
                &benchmark::Config {
                    pool: &pool,
                    token: &token,
                    token_alt: &token_alt,
                    reference_pool: &reference_pool,
                    reference_token: &reference_token,
                    solc: &solc,
                    anvil: &anvil,
                },
                &out,
                markdown.as_deref(),
            )
        }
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

fn file_name(p: &Path) -> String {
    p.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default()
}

/// A Bazel output of a checked build, hashed when the build read it.
struct Fingerprint {
    /// What the file is, for diagnostics.
    what: &'static str,
    path: PathBuf,
    sha256: String,
}

impl Fingerprint {
    /// The single file of `target`'s output group `group` from `outputs`, and its digest.
    fn from_outputs(
        outputs: &BTreeMap<String, Vec<PathBuf>>,
        target: &str,
        group: &str,
        what: &'static str,
    ) -> Result<Self> {
        let path = Bazel::single_output(outputs, target, group)?;
        let sha256 = digest(&path)?;
        Ok(Self { what, path, sha256 })
    }

    /// Fails if the file no longer has the digest taken when it was read.
    fn recheck(&self, crate_target: &str) -> Result<()> {
        if digest(&self.path)? != self.sha256 {
            bail!(
                "the {} of {crate_target} ({}) changed during the build; run it again",
                self.what,
                self.path.display()
            );
        }
        Ok(())
    }

    fn recorded(&self, target: String) -> artifacts::Recorded {
        artifacts::Recorded { target, file: file_name(&self.path), sha256: self.sha256.clone() }
    }
}

/// A crate that `build` proved and published, with what `test` needs next.
struct Proved {
    krate: CrateDir,
    export: Export,
    models: Vec<Model>,
    wrapper: Option<WrapperFile>,
    built: Built,
}

fn build(target: &Target, tools: &Tools) -> Result<Proved> {
    let krate = bazel::locate(&target.crate_dir)?;
    let bazel = Bazel::new(krate.module.clone(), tools.bazel.clone());
    bazel.preflight()?;
    let pin_path = krate.module.join("COMPILER_HASH");
    let pin = CompilerHash::read_pin(&pin_path)?;
    let _lock = guard::lock_generated(&krate.module)?;
    let snapshot = inputs::snapshot(&krate)?;
    // An invalid EVM.json or CONTRACT fails here, before any proof, and never falls back to the pure ABI.
    let wrapper = Wrapper::load(&krate.dir).with_context(|| format!("in {}", krate.package))?;
    // The bytes used must be the bytes snapshotted, so the final source check covers them too. A file that
    // appeared or vanished in between is a change as well.
    for source in Source::ALL {
        let config = format!("{}/{}", krate.package, source.file_name());
        let snapshotted = snapshot.iter().find(|(name, _)| *name == config).map(|(_, sha)| sha.clone());
        let used = wrapper.as_ref().filter(|w| w.source == source).map(|w| sha256_hex(&w.source_bytes));
        if snapshotted != used {
            bail!("{config} changed while it was read; run it again");
        }
    }

    // 1. Prove the crate and export its MIR, in one Bazel build (rattle/defs.bzl ties them together).
    let export_target = format!("//{}:{EXPORT_TARGET}", krate.package);
    let export_outputs = bazel
        .build_outputs(&export_target, &["export", "theorem", "verified", "harness_theorem", "mir", "harness_label"])?;
    let export_path = Bazel::single_output(&export_outputs, &export_target, "export")?;
    // Each is hashed now and again after the last proof, so build.json records the files this build used.
    let theorem = Fingerprint::from_outputs(&export_outputs, &export_target, "theorem", "theorem")?;
    // The exporter printed the crate from the verdict's MIR, after requiring the .rtm to match it.
    let verified_mir = Fingerprint::from_outputs(&export_outputs, &export_target, "verified", "verified MIR")?;
    let harness_theorem =
        Fingerprint::from_outputs(&export_outputs, &export_target, "harness_theorem", "harness theorem")?;
    let crate_mir = Fingerprint::from_outputs(&export_outputs, &export_target, "mir", ".rtm")?;
    let harness_path = Bazel::single_output(&export_outputs, &export_target, "harness_label")?;
    let harness_label = fs::read_to_string(&harness_path)
        .with_context(|| format!("could not read {}", harness_path.display()))?
        .trim()
        .to_owned();
    let export_bytes = fs::read(&export_path).with_context(|| format!("could not read {}", export_path.display()))?;

    // 2. Read and check the export before spending a second proof on it.
    let export = parse_export(&export_bytes, &export_path)?;
    export.require_compiler(&pin, &pin_path)?;
    if export.package() != krate.package {
        bail!("{export_target} exported {}, which is not in {}", export.target, krate.package);
    }
    if bazel.nonempty_list_attributes(&export.target)?.iter().any(|a| a == "unproved") {
        bail!("{} lists unproved modules; rattle-evm needs a fully proved crate", export.target);
    }
    validate_export(&export)?;
    let mut models = vec![];
    for f in &export.functions {
        models.push(analysis::model(f, &export.functions)?);
    }
    // The contract's endpoints must resolve against the export before a second proof is spent on it.
    codegen::contract(&export, wrapper.as_ref().map(|w| &w.wrapper)).with_context(|| match &wrapper {
        // The lowering names fields of the generated EVM.json, which the author never wrote.
        Some(w) if w.source == Source::Declared => {
            format!(
                "in {}: the plan declared in {} does not fit the export",
                krate.package,
                Source::Declared.file_name()
            )
        }
        _ => format!("in {}", krate.package),
    })?;

    // 3. Prove that each EVM guard admits only inputs inside its function's precondition.
    let g = guard::guard_crate(&export, &models);
    g.write(&krate.module)?;
    let guard_target = format!("{}:proved", g.package());
    let guard_outputs = bazel.build_outputs(&guard_target, &["theorem"])?;
    let guard_theorem = Bazel::single_output(&guard_outputs, &guard_target, "theorem")?;

    // 4. The proofs, the export and the fingerprints must all describe one snapshot of the crate.
    let changed = inputs::changed(&snapshot, &inputs::snapshot(&krate)?);
    if !changed.is_empty() {
        bail!("the sources of {} changed during the build ({}); run it again", krate.package, changed.join(", "));
    }
    for f in [&theorem, &verified_mir, &harness_theorem, &crate_mir] {
        f.recheck(&export.target)?;
    }
    println!("Rattle proof: PASSED for {} and its dependencies", export.target);
    for (f, m) in export.functions.iter().zip(&models) {
        match m {
            Model::Shape(s) => println!(
                "Rattle proof: PASSED guard x ≤ {} lies inside the precondition of {}",
                s.max_input(),
                f.qualified_name()
            ),
            Model::Paths(paths) => println!(
                "Rattle proof: PASSED every admitted path of the EVM code ({}) lies inside the precondition of {}",
                paths.len(),
                f.qualified_name()
            ),
        }
    }

    // 5. Translate, fingerprinting the crate's sources and both theorems.
    let guard_functions: Vec<_> =
        export.functions.iter().zip(&models).map(|(f, m)| guard::manifest_entry(f, m)).collect();
    let crate_proof = artifacts::crate_proof(
        &theorem.recorded(export_target.clone()),
        &verified_mir.recorded(export_target.clone()),
        &harness_theorem.recorded(harness_label),
    );
    // The .rtm, a Bazel output like `mir_export`, precedes the sorted sources (see `Options::inputs`).
    let inputs = std::iter::once(("crate_mir".to_owned(), crate_mir.sha256)).chain(snapshot).collect();
    let proof = json!({
        "status": artifacts::PROVED,
        "checked": "off",
        "crate": crate_proof,
        "guard": {
            "target": guard_target,
            "proof_file": file_name(&guard_theorem),
            "sha256": digest(&guard_theorem)?,
            "functions": guard_functions,
        },
    });
    let built = artifacts::build(
        &artifacts::Options {
            export: &export,
            export_bytes: &export_bytes,
            out_root: &target.out,
            solc: &tools.solc,
            proof,
            inputs,
        },
        wrapper.as_ref(),
    )?;
    report_built(&built);
    Ok(Proved { krate, export, models, wrapper, built })
}

fn read_oracle(path: &Path) -> Result<Oracle> {
    let text = fs::read_to_string(path).with_context(|| format!("could not read {}", path.display()))?;
    Oracle::parse(&text).with_context(|| format!("in {}", path.display()))
}

/// RFC 0018: compiles the set `name` from the hand-written Solidity file `path`, under the model of `oracle`.
fn solidity_set(solc: &Path, name: &str, path: &Path, oracle: &Path) -> Result<ArtifactSet> {
    let source = path.canonicalize().with_context(|| format!("set {name}: no file {}", path.display()))?;
    println!("set {name}: compiling {} (hand-written Solidity, not proved)", source.display());
    let compiled = solc::compile_solidity(solc, &source)?;
    ArtifactSet::bytecode(compiled.creation, compiled.runtime, &read_oracle(oracle)?)
}

/// RFC 0018: runs a multi-contract `SCENARIOS` file, read from `scenarios_path` as `text`, for the proved crate.
/// Its `SETS` file says where each set comes from: the crate itself, another crate, built and proved into the
/// same output root, or a hand-written Solidity file. The record, if asked for, must lie outside every
/// published directory.
fn test_deployments(
    proved: &Proved,
    oracle: Oracle,
    scenarios_path: &Path,
    text: &str,
    target: &Target,
    tools: &Tools,
    record: Option<&Path>,
) -> Result<()> {
    let d = Deployments::parse(text).with_context(|| format!("in {}", scenarios_path.display()))?;
    let sets_path = proved.krate.dir.join(sets::FILE);
    let sets_text = fs::read_to_string(&sets_path).with_context(|| {
        format!("could not read {}, which names the artifact set of each contract in SCENARIOS", sets_path.display())
    })?;
    let sets = Sets::parse(&sets_text).with_context(|| format!("in {}", sets_path.display()))?;
    sets.check_named(d.contracts.iter().map(|(_, set)| set.as_str()))
        .with_context(|| format!("in {}", proved.krate.package))?;
    let mut artifact_sets = BTreeMap::new();
    let mut dirs = vec![];
    // The crate under test is already proved and published; another crate is built and proved here, like it.
    let mut oracle = Some(oracle);
    for (name, source) in &sets.0 {
        let set = match source {
            SetSource::This => {
                let oracle = oracle.take().expect("exactly one set is `this`");
                dirs.push(proved.built.dir.clone());
                ArtifactSet::published(&proved.built.dir, &oracle)?
            }
            SetSource::Crate(dir) => {
                println!("set {name}: building {}", dir.display());
                let other = Target { crate_dir: proved.krate.dir.join(dir), out: target.out.clone() };
                let built = build(&other, tools).with_context(|| format!("set {name} in {}", sets_path.display()))?;
                let oracle = read_oracle(&built.krate.dir.join("ORACLE"))?;
                dirs.push(built.built.dir.clone());
                ArtifactSet::published(&built.built.dir, &oracle)?
            }
            SetSource::Solidity { source, oracle } => {
                let (source, oracle) = (proved.krate.dir.join(source), proved.krate.dir.join(oracle));
                solidity_set(&tools.solc, name, &source, &oracle)?
            }
        };
        artifact_sets.insert(name.clone(), set);
    }
    let dirs: Vec<&Path> = dirs.iter().map(PathBuf::as_path).collect();
    let record = record.map(|r| record_path(&dirs, r)).transpose()?;
    println!("Rattle host run: none (a stateful plan's items are not run in Rattle's interpreter)");
    match record.as_deref() {
        Some(path) => {
            let (result, steps) = evmtest::run_deployments(&artifact_sets, &tools.anvil, &d)?;
            report_recorded(result, &steps, Some(path))
        }
        None => report(evmtest::run_deployments_report(&artifact_sets, &tools.anvil, &d)?),
    }
}

fn read_scenarios(path: &Path) -> Result<Scenarios> {
    let text = fs::read_to_string(path).with_context(|| format!("could not read {}", path.display()))?;
    if Deployments::is_multi(&text) {
        bail!(
            "{} declares contracts (RFC 0018); run it with `rattle-evm test-deployments` and an artifact set for each",
            path.display()
        );
    }
    Scenarios::parse(&text).with_context(|| format!("in {}", path.display()))
}

fn read_vectors(path: &Path) -> Result<Vectors> {
    let text = fs::read_to_string(path).with_context(|| format!("could not read {}", path.display()))?;
    Vectors::parse(&text).with_context(|| format!("in {}", path.display()))
}

/// RFC 0010: runs each item in Rattle's interpreter on the limbs of every vector input the oracle admits.
fn word_host_table(
    proved: &Proved,
    plan: &Plan,
    oracle: &Oracle,
    vectors: &Vectors,
    tools: &Tools,
) -> Result<Vec<HostRows>> {
    let rows = word_plan::host_inputs(&proved.export, plan, oracle, vectors)?;
    let bazel = Bazel::new(proved.krate.module.clone(), tools.bazel.clone());
    let _lock = guard::lock_generated(&proved.krate.module)?;
    let t = guard::word_table_crate(&proved.export, &rows);
    t.write(&proved.krate.module)?;
    let table_target = format!("{}:table", t.package());
    let table_outputs = bazel.build_outputs(&table_target, &["table"])?;
    let table = Bazel::single_output(&table_outputs, &table_target, "table")?;
    let values = guard::parse_word_table(&fs::read_to_string(&table)?, &rows)?;
    let mut host = vec![];
    for ((f, args), results) in rows.into_iter().zip(values) {
        println!("Rattle host run: {} on {} admitted inputs in Rattle's interpreter", f.name(), args.len());
        host.push(HostRows { item: f.name().to_owned(), rows: args.into_iter().zip(results).collect() });
    }
    Ok(host)
}

/// Runs each exported function in Rattle's interpreter on every input its guard admits.
fn host_table(proved: &Proved, tools: &Tools) -> Result<Vec<Vec<u128>>> {
    let shapes: Vec<analysis::Shape> = proved
        .models
        .iter()
        .map(|m| match m {
            Model::Shape(s) => *s,
            Model::Paths(_) => unreachable!("a word function is exported only with a contract plan"),
        })
        .collect();
    let bazel = Bazel::new(proved.krate.module.clone(), tools.bazel.clone());
    let _lock = guard::lock_generated(&proved.krate.module)?;
    let t = guard::table_crate(&proved.export, &shapes);
    t.write(&proved.krate.module)?;
    let table_target = format!("{}:table", t.package());
    let table_outputs = bazel.build_outputs(&table_target, &["table"])?;
    let table = Bazel::single_output(&table_outputs, &table_target, "table")?;
    let expected: Vec<(&str, u128)> =
        proved.export.functions.iter().zip(&shapes).map(|(f, s)| (f.name(), s.max_input())).collect();
    let values = guard::parse_table(&fs::read_to_string(&table)?, &expected)?;
    for (name, max) in &expected {
        println!("Rattle host run: {name} on {} inputs (0..={max}) in Rattle's interpreter", max + 1);
    }
    Ok(values)
}

fn report(report: evmtest::Report) -> Result<()> {
    let mut out = BufWriter::new(io::stdout().lock());
    for p in &report.passed {
        writeln!(out, "PASS {p}")?;
    }
    for f in &report.failed {
        writeln!(out, "FAIL {f}")?;
    }
    writeln!(out, "EVM tests: {} passed, {} failed", report.passed.len(), report.failed.len())?;
    out.flush()?;
    if !report.failed.is_empty() {
        bail!("{} EVM checks failed", report.failed.len());
    }
    Ok(())
}

/// RFC 0020: validates benchmark output paths before starting Anvil, runs both equivalent-work comparisons,
/// and writes JSON (and optional Markdown) only when every model and equivalence check passes.
fn run_benchmark(cfg: &benchmark::Config<'_>, out: &Path, markdown: Option<&Path>) -> Result<()> {
    let dirs = [cfg.pool, cfg.token, cfg.token_alt];
    let out_path = record_path(&dirs, out)?;
    if out_path.is_dir() {
        bail!("{} is a directory; pass a file path for --out", out.display());
    }
    let md_path = markdown.map(|p| record_path(&dirs, p)).transpose()?;
    if let Some(p) = &md_path
        && p.is_dir()
    {
        bail!("{} is a directory; pass a file path for --markdown", p.display());
    }
    if md_path.as_ref() == Some(&out_path) {
        bail!("--out and --markdown must name different files");
    }
    let report = benchmark::run(cfg)?;
    fs::write(&out_path, artifacts::pretty(&report.json()))
        .with_context(|| format!("could not write {}", out_path.display()))?;
    println!("benchmark JSON: {}", out_path.display());
    if let Some(md_path) = md_path {
        fs::write(&md_path, report.markdown()).with_context(|| format!("could not write {}", md_path.display()))?;
        println!("benchmark MD:   {}", md_path.display());
    }
    Ok(())
}

/// Where a deployment record for the artifacts in `dirs` will be written, checked before any transaction. The
/// record never goes inside any of `dirs`, which hold exactly the published files, including through a symbolic
/// link.
fn record_path(dirs: &[&Path], path: &Path) -> Result<PathBuf> {
    let resolved = if path.exists() {
        path.canonicalize().with_context(|| format!("could not resolve {}", path.display()))?
    } else {
        let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let parent = parent.canonicalize().with_context(|| format!("no directory for {}", path.display()))?;
        let name = path.file_name().with_context(|| format!("{} names no file", path.display()))?;
        parent.join(name)
    };
    for dir in dirs {
        let dir = dir.canonicalize().with_context(|| format!("could not resolve {}", dir.display()))?;
        if resolved.starts_with(&dir) {
            bail!("{} is inside the artifact directory {}; write the record elsewhere", path.display(), dir.display());
        }
    }
    Ok(resolved)
}

/// Reports a scenario run, then writes its deployment record to `path`, from `record_path`, only if every
/// check passed.
fn report_recorded(result: evmtest::Report, record: &serde_json::Value, path: Option<&Path>) -> Result<()> {
    report(result)?;
    if let Some(path) = path {
        fs::write(path, artifacts::pretty(record)).with_context(|| format!("could not write {}", path.display()))?;
        println!("record:       {}", path.display());
    }
    Ok(())
}

/// Prints one line per check and fails if any failed.
fn doctor(module: &Path, tools: &Tools) -> Result<()> {
    let bazel = Bazel::new(module.to_path_buf(), tools.bazel.clone());
    let revision = bazel.rattle_revision();
    let bazel_version = bazel.pinned_version();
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
        ("rattle/COMPILER_HASH is a pin".to_owned(), CompilerHash::read_pin(&module.join("COMPILER_HASH")).map(|_| ())),
        (format!("solc is {}", solc::VERSION), solc::check_version(&tools.solc)),
        (format!("anvil is {}", anvil::VERSION), anvil::check_version(&tools.anvil)),
        (format!("bazel is {bazel_version}"), bazel::check_version(&tools.bazel, &bazel_version)),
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
