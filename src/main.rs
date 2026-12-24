use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

use anyhow::{Context, Result, anyhow, bail};
use clap::builder::{PossibleValuesParser, TypedValueParser};
use clap::{ArgGroup, Args, Parser, Subcommand, ValueEnum};
use serde_json::{Value, json};

use barchan::artifacts::{self, Built, Published, sha256_hex};
use barchan::blame;
use barchan::client;
use barchan::codegen;
use barchan::compat::{self, Gate};
use barchan::contract::{Plan, Runner};
use barchan::debug;
use barchan::diagnostics::{
    self, ArtifactReport, Category, Diagnostic, KnownFailure, OutputFormat, Report, Stage, ToolVersions,
    VerificationLayer,
};
use barchan::diff;
use barchan::diff::exec::{Compiler, Fault};
use barchan::diff::r#gen::InputMode;
use barchan::diff::repro::Reproducer;
use barchan::evmtest::ArtifactSet;
use barchan::evmtest::plan::{self as word_plan, HostRows};
use barchan::format::{self, LayoutChanged, Outcome};
use barchan::guard::{self, EarlyGuard, ProvedGuard};
use barchan::inputs::{self, digest};
use barchan::lang::{self, publish};
use barchan::lsp;
use barchan::mir::analysis::{self, Model};
use barchan::mir::export::{self, CompilerHash, Export};
use barchan::mir::validate::validate_export;
use barchan::oracle::Oracle;
use barchan::project::{self, ArtifactStatus, Freshness, InitConflict, ProjectManifest, StagedCrate};
use barchan::scenarios::{Deployments, Scenarios, SetSource, Sets, sets};
use barchan::test_files::TestFiles;
use barchan::timings::Timings;
use barchan::tools::bazel::{self, Bazel, BuildFailure, CrateDir, DiskCache, OutputGroups, TempOutputBase};
use barchan::tools::solc::{self, Profile};
use barchan::tools::{Tool, anvil, forge, formatter};
use barchan::vectors::Vectors;
use barchan::verify::{self, ClaimStatus, DeploymentTarget, EvidenceOptions, VerifyOptions};
use barchan::watch::{self, Snapshot, StatCache, WatchConfig, WatchTarget};
use barchan::workspace::{self, lock};
use barchan::wrapper::{Source, Wrapper, WrapperFile};
use barchan::{RATTLE_REVISION, benchmark, evmtest, foundry, wrapper};

mod program;
mod workspace_commands;

/// The `barchan_export` target that each crate's BUILD.bazel declares.
const EXPORT_TARGET: &str = "evm";

/// Error substrings from `project::validate_name` / `derive_name` that indicate invalid CLI usage.
const INVALID_NAME_HINTS: &[&str] =
    &["project name", "must start with a lowercase", "may contain only", "reserved suffix", "pass `--name"];

#[derive(Parser)]
#[command(
    version,
    about = "An experimental compiler from proved Rattle functions and contract plans to EVM bytecode via Yul"
)]
struct Cli {
    /// Output format for command results and diagnostics (`human` or `json`).
    #[arg(long, global = true, value_enum, default_value_t = OutputFormat::Human)]
    format: OutputFormat,
    #[command(subcommand)]
    command: Cmd,
}

#[derive(Args, Clone)]
struct Tools {
    #[arg(long, env = "BARCHAN_SOLC")]
    solc: Option<PathBuf>,
    #[arg(long, env = "BARCHAN_BAZEL")]
    bazel: Option<PathBuf>,
    #[arg(long, env = "BARCHAN_ANVIL")]
    anvil: Option<PathBuf>,
    #[arg(long, env = "BARCHAN_FORGE")]
    forge: Option<PathBuf>,
    #[command(flatten)]
    formatter: FormatterArg,
    /// Compiler `rattle/` Bazel module for standalone author projects (auto-discovered when omitted).
    #[arg(long, env = "BARCHAN_MODULE")]
    module: Option<PathBuf>,
    /// Optional isolated Bazel `--output_base` directory (for clean-build checks without touching the warm cache).
    #[arg(long, env = "BARCHAN_BAZEL_OUTPUT_BASE")]
    bazel_output_base: Option<PathBuf>,
}

#[derive(Args, Clone)]
struct FormatterArg {
    /// Rattle's source formatter, which `scripts/setup-toolchain.sh --rattle` builds.
    #[arg(long, env = "BARCHAN_FORMATTER")]
    formatter: Option<PathBuf>,
}

impl FormatterArg {
    fn path(&self) -> PathBuf {
        Tool::Formatter.resolve(self.formatter.as_deref())
    }
}

impl Tools {
    fn solc_path(&self) -> PathBuf {
        Tool::Solc.resolve(self.solc.as_deref())
    }

    fn bazel_path(&self) -> PathBuf {
        Tool::Bazel.resolve(self.bazel.as_deref())
    }

    fn anvil_path(&self) -> PathBuf {
        Tool::Anvil.resolve(self.anvil.as_deref())
    }

    fn forge_path(&self) -> PathBuf {
        Tool::Forge.resolve(self.forge.as_deref())
    }

    fn evm_tools(&self) -> EvmTools {
        EvmTools { solc: self.solc_path(), anvil: self.anvil_path() }
    }

    fn bazel_for_overlay(&self, module: &Path, no_cache: bool, temp_output_base: Option<&Path>) -> Bazel {
        let output_base = temp_output_base.map(Path::to_path_buf).or_else(|| self.bazel_output_base.clone());
        let cache_root = project::default_bazel_cache_dir();
        Bazel::new(module.to_path_buf(), self.bazel_path())
            .with_output_base(output_base)
            .with_overlay_cache(no_cache, cache_root.as_deref())
    }
}

/// Resolved paths for EVM compilation and execution tools (`solc` and `anvil`).
struct EvmTools {
    solc: PathBuf,
    anvil: PathBuf,
}

impl EvmTools {
    fn resolve(solc: Option<&Path>, anvil: Option<&Path>) -> Self {
        Self { solc: Tool::Solc.resolve(solc), anvil: Tool::Anvil.resolve(anvil) }
    }
}

/// Flags controlling build cleanup and Bazel cache behavior.
#[derive(Clone, Copy)]
struct BuildOptions {
    clean: bool,
    no_cache: bool,
}

#[derive(Args)]
struct VerifyArgs {
    /// Committed project directory (`barchan.json` project or in-repo crate).
    project_dir: PathBuf,
    /// Portable evidence bundle directory (`evidence.json`) or raw artifact directory (`build.json`).
    #[arg(long)]
    evidence: PathBuf,
    /// Loopback or target JSON-RPC endpoint URL for live `eth_getCode` comparison.
    #[arg(long, requires = "address", conflicts_with = "deployed_code_file")]
    rpc_url: Option<String>,
    /// Deployed `0x` + 40-hex contract address to query at `--rpc-url`.
    #[arg(long, requires = "rpc_url", conflicts_with = "deployed_code_file")]
    address: Option<String>,
    /// Hex file holding deployed runtime bytes to compare byte-for-byte instead of querying RPC.
    #[arg(long)]
    deployed_code_file: Option<PathBuf>,
    /// Disable shared Bazel disk cache (`--disk_cache=`) for zero-shared-cache reproduction.
    #[arg(long, env = "BARCHAN_NO_CACHE")]
    no_cache: bool,
    /// Skip the Lean runtime proof (reported as `unchecked`).
    #[arg(long)]
    skip_lean: bool,
    /// Require `lean_runtime_proof` to pass: an unsupported contract or a program without a `SPEC` also fails.
    #[arg(long)]
    require_lean_proof: bool,
    /// Optional `verification/` directory holding `check.sh` and `spec.sh` (auto-discovered when omitted).
    #[arg(long, env = "BARCHAN_VERIFICATION")]
    verification: Option<PathBuf>,
    /// Optional path to write the structured `barchan.verification/1` JSON report.
    #[arg(long)]
    out: Option<PathBuf>,
    #[command(flatten)]
    tools: Tools,
}

impl VerifyArgs {
    fn deployment(&self) -> Option<DeploymentTarget> {
        match (&self.rpc_url, &self.address, &self.deployed_code_file) {
            (Some(url), Some(address), None) => {
                Some(DeploymentTarget::Rpc { url: url.clone(), address: address.clone() })
            }
            (None, None, Some(path)) => Some(DeploymentTarget::CodeFile(path.clone())),
            _ => None,
        }
    }
}

#[derive(Args, Clone)]
struct Target {
    /// A standalone project (`barchan.json`) or a Rattle library crate inside `rattle/` (e.g.
    /// `rattle/examples/counter`). Defaults to the current directory.
    #[arg(default_value = ".")]
    crate_dir: PathBuf,
    /// Output directory root for `<out>/<crate>/` (defaults to `out` or the project manifest's `out` field).
    #[arg(long)]
    out: Option<PathBuf>,
    #[command(flatten)]
    profile: ProfileArg,
}

#[derive(Args, Clone, Copy)]
struct ProfileArg {
    /// RFC 0025: the solc settings to compile with. `default` disables the optimizer, as every published example
    /// does; `optimized` enables it with runs 200. build.json records the profile. Every artifact directory a
    /// run loads must record it, and every Solidity set or reference is compiled with it.
    #[arg(long = "profile", value_parser = profile_parser(), default_value = Profile::Default.name())]
    profile: Profile,
}

/// Parses `--profile` through `Profile::name`, the one spelling of each profile, so `--help` lists the same
/// names that build.json records.
fn profile_parser() -> impl TypedValueParser<Value = Profile> {
    PossibleValuesParser::new(Profile::ALL.map(Profile::name))
        .map(|name| Profile::parse(&name).expect("clap admits only the names of `Profile::ALL`"))
}

#[derive(Clone, Copy, Debug, ValueEnum)]
enum DiffModeArg {
    /// Small boundary and seeded inputs for fast checks.
    Fast,
    /// Exhaustive `u8` (256) and `u16` (65,536) inputs plus rich word samples.
    Exhaustive,
    /// Exhaustive `u8` plus boundary and seeded `u16`/word inputs tuned for Anvil campaigns.
    Anvil,
}

impl From<DiffModeArg> for InputMode {
    fn from(m: DiffModeArg) -> Self {
        match m {
            DiffModeArg::Fast => InputMode::Fast,
            DiffModeArg::Exhaustive => InputMode::ExhaustiveSmall,
            DiffModeArg::Anvil => InputMode::AnvilCampaign,
        }
    }
}

#[derive(Clone, Copy, Debug, ValueEnum)]
enum FaultArg {
    /// Normal execution with no injected fault.
    None,
    /// Perturbs a returned word while keeping admission intact.
    WrongResult,
    /// Mutates a strict-operation guard or admission decision.
    WrongAdmission,
}

impl From<FaultArg> for Fault {
    fn from(f: FaultArg) -> Self {
        match f {
            FaultArg::None => Fault::None,
            FaultArg::WrongResult => Fault::WrongResult,
            FaultArg::WrongAdmission => Fault::WrongAdmission,
        }
    }
}

#[derive(Args)]
struct DiffArgs {
    /// Deterministic SplitMix64 campaign seed.
    #[arg(long, default_value_t = 1)]
    seed: u64,
    /// Target number of distinct valid programs to explore.
    #[arg(long, default_value_t = 100)]
    count: usize,
    /// Input generation density.
    #[arg(long, value_enum, default_value_t = DiffModeArg::Fast)]
    mode: DiffModeArg,
    /// Maximum number of distinct valid programs executed through `solc` and local Anvil.
    #[arg(long, default_value_t = 20)]
    anvil_limit: usize,
    /// Maximum number of representative provable programs run through real Rattle proof and host execution.
    #[arg(long, default_value_t = 0)]
    rattle_limit: usize,
    /// The profile that lowers and compiles every program run on Anvil.
    #[arg(long = "profile", value_parser = profile_parser(), default_value = Profile::Default.name())]
    profile: Profile,
    /// Controlled opt-in fault injection for disposable self-checks.
    #[arg(long, value_enum, default_value_t = FaultArg::None)]
    fault: FaultArg,
    /// Output directory for `report.json`, `report.md`, and saved `barchan.repro/1` bundles.
    #[arg(long)]
    out: Option<PathBuf>,
    /// Skip `solc` and Anvil execution, running only spec, validator, analysis, interpreter, and Yul codegen.
    #[arg(long)]
    no_anvil: bool,
    /// Per-program soft wall-clock timeout in milliseconds (`0` disables timeout accounting).
    #[arg(long, default_value_t = 30_000)]
    timeout_ms: u64,
    #[command(flatten)]
    tools: Tools,
}

#[derive(Args)]
struct CompatArgs {
    /// The suite's directory.
    #[arg(long, default_value = "compat")]
    suite: PathBuf,
    /// A new or empty directory for `report.json`, `report.md`, `observations/`, `replays/` and `artifacts/`.
    #[arg(long)]
    out: PathBuf,
    /// Run only this solc profile. The other counts as skipped.
    #[arg(long, value_parser = profile_parser())]
    profile: Option<Profile>,
    /// Run only this case, such as `exchange/swap-906`. Repeatable.
    #[arg(long = "case")]
    cases: Vec<String>,
    /// Run only this area, such as `types`. Repeatable.
    #[arg(long = "area")]
    areas: Vec<String>,
    /// What must hold to exit with 0: `parity` needs every mandatory case matched on the frozen suite, `declared`
    /// needs the whole suite to do what it declares, gaps included, and `selection` needs that of the selected
    /// cases only.
    #[arg(long, value_parser = gate_parser(), default_value = Gate::Parity.name())]
    gate: Gate,
    /// Take the examples of one profile from proved artifacts, as `default=DIR` or `optimized=DIR`, where `DIR`
    /// holds one published directory per crate. Repeatable.
    #[arg(long, value_parser = parse_artifacts)]
    artifacts: Vec<(Profile, PathBuf)>,
    /// Record the suite's current files in its `FREEZE` first.
    #[arg(long)]
    freeze: bool,
    #[arg(long, env = "BARCHAN_SOLC")]
    solc: Option<PathBuf>,
    #[arg(long, env = "BARCHAN_ANVIL")]
    anvil: Option<PathBuf>,
}

/// Parses `--gate` through `Gate::name`, the one spelling of each gate.
fn gate_parser() -> impl TypedValueParser<Value = Gate> {
    PossibleValuesParser::new(Gate::ALL.map(Gate::name))
        .map(|name| Gate::ALL.into_iter().find(|g| g.name() == name).expect("clap admits only the listed names"))
}

/// Parses `<profile>=<dir>`.
fn parse_artifacts(text: &str) -> std::result::Result<(Profile, PathBuf), String> {
    let (name, dir) = text.split_once('=').ok_or("expected `<profile>=<dir>`")?;
    Ok((Profile::parse(name).ok_or_else(|| format!("unknown profile `{name}`"))?, dir.into()))
}

#[derive(Subcommand)]
enum Cmd {
    /// Scaffold a standalone author-owned contract project outside the compiler checkout (RFC 0023).
    Init {
        /// Directory to initialize (defaults to the current directory).
        #[arg(default_value = ".")]
        dir: PathBuf,
        /// Crate name to write into `barchan.json` (defaults to the directory name).
        #[arg(long)]
        name: Option<String>,
    },
    /// Inspect whether published artifacts for a project or crate are current, stale or absent (RFC 0023).
    Status {
        #[command(flatten)]
        target: Target,
        /// For CI and deployment scripts: fail with exit code 11 unless the artifacts are `build`'s output for the
        /// current sources, and with 12 unless the workspace's lock vouches for them.
        #[arg(long)]
        check: bool,
    },
    /// Prove the project or crate, export its MIR, prove the EVM guards, and write <out>/<crate>/.
    Build {
        #[command(flatten)]
        target: Target,
        #[command(flatten)]
        tools: Tools,
        /// Remove staged generated packages (and overlay workspace) for this project before rebuilding.
        #[arg(long)]
        clean: bool,
        /// Disable Bazel's shared disk cache (`--disk_cache=`) and use a fresh temporary output base.
        #[arg(long, env = "BARCHAN_NO_CACHE")]
        no_cache: bool,
    },
    /// `build`, run the functions in Rattle's interpreter, then run the call matrix on a disposable Anvil node.
    Test {
        #[command(flatten)]
        target: Target,
        #[command(flatten)]
        tools: Tools,
        /// Remove staged generated packages (and overlay workspace) for this project before rebuilding.
        #[arg(long)]
        clean: bool,
        /// Disable Bazel's shared disk cache (`--disk_cache=`) and use a fresh temporary output base.
        #[arg(long, env = "BARCHAN_NO_CACHE")]
        no_cache: bool,
        /// For a stateful contract plan: writes a `barchan.deployment/1` record for single-contract
        /// scenarios or `barchan.deployments/2` for multi-contract `SETS` scenarios, outside the artifact
        /// directory, if every check passes.
        #[arg(long)]
        record: Option<PathBuf>,
    },
    /// Deploy the build of the current sources to a disposable local Anvil node and run the project's Foundry tests
    /// on it.
    ClientTest {
        #[command(flatten)]
        target: Target,
        /// The ABI-encoded arguments of the contract's constructor, as `cast abi-encode` prints them.
        #[arg(long, value_name = "HEX", value_parser = client::parse_arguments)]
        constructor_args: Option<client::Arguments>,
        #[command(flatten)]
        tools: Tools,
    },
    /// Package a current, proved build into a self-contained portable evidence bundle (RFC 0026).
    Evidence {
        /// A standalone project (`barchan.json`) or an in-repo crate. Defaults to the current directory.
        #[arg(default_value = ".")]
        project: PathBuf,
        /// Output directory for the new portable evidence bundle (`evidence.json` + `artifacts/<crate>/`).
        #[arg(long)]
        out: PathBuf,
        /// Optional build output root override where `<build_out>/<crate>/` lives.
        #[arg(long)]
        build_out: Option<PathBuf>,
        #[command(flatten)]
        profile: ProfileArg,
        /// For a program: a proof of its `SPEC`, saved by `verification/spec.sh --save`.
        #[arg(long)]
        proof: Option<PathBuf>,
        #[arg(long, env = "BARCHAN_SOLC")]
        solc: Option<PathBuf>,
    },
    /// Independently reproduce and verify all seven claims from committed sources and evidence (RFC 0026).
    Verify(VerifyArgs),
    /// Check a program (`contract.barchan`) without external tools: what each entry point runs, and what has no proof.
    Check {
        /// The program's directory.
        #[arg(default_value = ".")]
        dir: PathBuf,
        /// Before an upgrade, also compare the storage layout with this published one: the artifact directory of the
        /// deployed program, or a JSON file with solc's `storageLayout`. Fails if a field moves, changes its type or
        /// disappears.
        #[arg(long)]
        layout: Option<PathBuf>,
    },
    /// Trace a function of a built program: its source digest, the entry points that reach it, and its proof status.
    Trace {
        /// An artifact directory that `build` or `translate --program` wrote for a program.
        artifact_dir: PathBuf,
        /// A function's qualified name, such as `Owned.only_owner`, or its last part if only one matches, after
        /// `file:` if several files have one; or an item.
        function: String,
        /// Compare the function and the program with the sources in this directory now.
        #[arg(long)]
        source: Option<PathBuf>,
        /// The pinned solc, which checks the bytecode against the published Yul. Without it, the trace says that the
        /// bytecode was not checked.
        #[arg(long, env = "BARCHAN_SOLC")]
        solc: Option<PathBuf>,
    },
    /// Watch source, proof and contract declarations and rebuild on every change (RFC 0023).
    Watch {
        #[command(flatten)]
        target: Target,
        #[command(flatten)]
        tools: Tools,
        /// Run `test` (host interpreter + disposable Anvil matrix) after each successful build.
        #[arg(long)]
        test: bool,
        /// Polling interval in milliseconds while idle.
        #[arg(long, default_value_t = 200)]
        interval_ms: u64,
        /// Quiet debounce window in milliseconds after detecting an edit.
        #[arg(long, default_value_t = 150)]
        debounce_ms: u64,
        /// Optional maximum number of build cycles before exiting (for scripts and tests).
        #[arg(long)]
        max_runs: Option<u64>,
    },
    /// Lay out `.rt`, `.barchan` and `CONTRACT` files in place (RFC 0031). Each keeps its tokens and comments.
    Fmt {
        /// Files, or directories to search for such files. Defaults to the current directory.
        #[arg(default_value = ".")]
        paths: Vec<PathBuf>,
        /// Write nothing, and fail if a file is not laid out.
        #[arg(long)]
        check: bool,
        #[command(flatten)]
        formatter: FormatterArg,
    },
    /// Serve editors over the Language Server Protocol on standard input and output (RFC 0031).
    Lsp {
        #[command(flatten)]
        tools: Tools,
    },
    /// Translate a MIR export to out/<crate>/. Does NOT check a Rattle proof: build.json says so.
    Translate {
        /// The adapter's export of a crate.
        mir: PathBuf,
        /// Build the program (`contract.barchan`) in this directory, with the export's functions as its items.
        #[arg(long)]
        program: Option<PathBuf>,
        #[arg(long, default_value = "out")]
        out: PathBuf,
        #[arg(long, env = "BARCHAN_SOLC")]
        solc: Option<PathBuf>,
        #[command(flatten)]
        profile: ProfileArg,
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
        /// With `--scenarios`: write the `barchan.deployment/1` record here, outside DIR, if every check
        /// passes. `verification/replay.sh` replays a record through the Lean model.
        #[arg(long, requires = "scenarios")]
        record: Option<PathBuf>,
        /// RFC 0025: require the artifact directory to record this profile. When omitted, the directory's
        /// recorded profile is still verified by recompiling its Yul with `--solc`.
        #[arg(long = "profile", value_parser = profile_parser())]
        profile: Option<Profile>,
        #[arg(long, env = "BARCHAN_SOLC")]
        solc: Option<PathBuf>,
        #[arg(long, env = "BARCHAN_ANVIL")]
        anvil: Option<PathBuf>,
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
        /// Writes a `barchan.deployments/2` record of every transaction here, outside every DIR, if every
        /// check passes.
        #[arg(long)]
        record: Option<PathBuf>,
        #[arg(long, env = "BARCHAN_SOLC")]
        solc: Option<PathBuf>,
        #[arg(long, env = "BARCHAN_ANVIL")]
        anvil: Option<PathBuf>,
        #[command(flatten)]
        profile: ProfileArg,
    },
    /// RFC 0020, RFC 0032: benchmark the Barchan pool and tokens against Solidity reference contracts on fresh Anvil nodes.
    Benchmark {
        /// Published artifact directory for the Barchan `pool` contract.
        #[arg(long)]
        pool: PathBuf,
        /// Published artifact directory for the Barchan `token` contract (`X`).
        #[arg(long)]
        token: PathBuf,
        /// Published artifact directory for the alternate-layout Barchan `token_alt` contract (`Y`).
        #[arg(long)]
        token_alt: PathBuf,
        /// Hand-written Solidity reference pool (`ReferencePool.sol`).
        #[arg(long)]
        reference_pool: PathBuf,
        /// Hand-written Solidity reference token (`ReferenceToken.sol`).
        #[arg(long)]
        reference_token: PathBuf,
        /// Solidity harness that makes each repeated call twice in one transaction (`AccessHarness.sol`).
        #[arg(long)]
        access_harness: PathBuf,
        /// Conformance suite whose cases hold the applications and the shared exchange operations.
        #[arg(long, default_value = "compat")]
        suite: PathBuf,
        /// Write the structured JSON benchmark report here, outside every artifact directory, if all checks pass.
        #[arg(long)]
        out: PathBuf,
        /// Optionally write the Markdown comparison tables here, outside every artifact directory.
        #[arg(long)]
        markdown: Option<PathBuf>,
        #[arg(long, env = "BARCHAN_SOLC")]
        solc: Option<PathBuf>,
        #[arg(long, env = "BARCHAN_ANVIL")]
        anvil: Option<PathBuf>,
        #[command(flatten)]
        profile: ProfileArg,
    },
    /// RFC 0029: write a published build as one Foundry-shaped JSON artifact, with source maps and a storage layout.
    /// A program's bytecode maps to its own files, imports included.
    FoundryArtifact {
        /// An artifact directory written by `build`, `test` or `translate`, e.g. out/pool.
        dir: PathBuf,
        /// The `CONTRACT` the build was declared in. Bytecode then maps to it and the ABI takes its names; without
        /// it, bytecode maps to the published Yul. A program takes no `--source`: its build holds its files.
        ///
        /// It must be the exact file that the build recorded, comments included. A build configured by `EVM.json`
        /// records no `CONTRACT`, so only the declared contract is compared: wrong parameter and event names go
        /// unnoticed.
        #[arg(long)]
        source: Option<PathBuf>,
        /// Write the artifact here, outside DIR and not over the `--source` file.
        #[arg(long)]
        out: PathBuf,
        #[arg(long, env = "BARCHAN_SOLC")]
        solc: Option<PathBuf>,
    },
    /// Trace a failing execution to the source expression that failed (RFC 0031).
    #[command(group(ArgGroup::new("trace").required(true).args(["forge_dump", "tx"])))]
    Debug {
        /// The file that `forge test --debug --dump <FILE>` wrote.
        #[arg(long)]
        forge_dump: Option<PathBuf>,
        /// A mined transaction, on a node that serves `debug_traceTransaction`.
        #[arg(long, requires = "rpc_url")]
        tx: Option<String>,
        #[arg(long, requires = "tx")]
        rpc_url: Option<String>,
        /// The artifact directory of a contract in the trace. Repeat for each.
        #[arg(long = "artifact", required = true)]
        artifacts: Vec<PathBuf>,
        /// The project or crate an artifact was built from, if it was published elsewhere. Repeat for each.
        #[arg(long = "source")]
        sources: Vec<PathBuf>,
        #[arg(long, env = "BARCHAN_SOLC")]
        solc: Option<PathBuf>,
    },
    /// Lock, build and test the projects that share libraries under one `barchan-workspace.json` (RFC 0031).
    #[command(subcommand)]
    Workspace(workspace_commands::WorkspaceCmd),
    /// Check the toolchain: the Rattle checkout and compiler, the machine settings, solc, Anvil, Forge and Bazel.
    Doctor {
        #[command(flatten)]
        tools: Tools,
    },
    /// RFC 0022: run a seeded differential testing campaign across generated programs and compiler layers.
    Diff(DiffArgs),
    /// Compare Barchan with Solidity on the conformance suite (RFC 0029, `compat/README.md`).
    Compat(CompatArgs),
    /// Rerun a failure that `compat` saved, from that one file, and confirm that it fails the same way.
    CompatReplay {
        /// A `barchan.compat-replay/1` file.
        file: PathBuf,
        #[arg(long, env = "BARCHAN_SOLC")]
        solc: Option<PathBuf>,
        #[arg(long, env = "BARCHAN_ANVIL")]
        anvil: Option<PathBuf>,
    },
    /// RFC 0022: replay a saved `barchan.repro/1` bundle standalone without running the original search.
    Replay {
        /// Path to a `barchan.repro/1` JSON file.
        repro: PathBuf,
        /// Succeed when the recorded disagreement reproduces (for negative/fault-injection replay checks).
        #[arg(long)]
        expect_disagreement: bool,
        #[arg(long, env = "BARCHAN_SOLC")]
        solc: Option<PathBuf>,
        #[arg(long, env = "BARCHAN_ANVIL")]
        anvil: Option<PathBuf>,
    },
}

/// Captures a command error together with its pipeline stage and optional artifact freshness report.
struct CommandFailure {
    stage: Stage,
    error: anyhow::Error,
    artifacts: Option<Box<ArtifactReport>>,
}

impl CommandFailure {
    fn new(stage: Stage, error: anyhow::Error, artifacts: Option<ArtifactReport>) -> Self {
        Self { stage, error, artifacts: artifacts.map(Box::new) }
    }

    fn from_diag(diag: Diagnostic, artifacts: Option<ArtifactReport>) -> Self {
        Self { stage: diag.stage, error: diag.into(), artifacts: artifacts.map(Box::new) }
    }
}

/// Successful payload from a command before rendering in `human` or `json` format.
struct CommandSuccess {
    verification_layer: VerificationLayer,
    artifacts: Option<ArtifactReport>,
    result: Value,
}

type CmdResult<T = CommandSuccess> = std::result::Result<T, CommandFailure>;

trait ResultExt<T> {
    fn at_stage(self, stage: Stage) -> CmdResult<T>;
    fn at_stage_with(self, stage: Stage, artifacts: impl FnOnce() -> Option<ArtifactReport>) -> CmdResult<T>;
}

impl<T> ResultExt<T> for Result<T> {
    fn at_stage(self, stage: Stage) -> CmdResult<T> {
        self.map_err(|e| CommandFailure::new(stage, e, None))
    }

    fn at_stage_with(self, stage: Stage, artifacts: impl FnOnce() -> Option<ArtifactReport>) -> CmdResult<T> {
        self.map_err(|e| CommandFailure::new(stage, e, artifacts()))
    }
}

fn main() -> ExitCode {
    let cli = match Cli::try_parse() {
        Ok(cli) => cli,
        Err(err) => return handle_cli_parse_error(err),
    };

    let format = cli.format;
    let command_name = command_name(&cli.command);
    let module_hint = module_hint(&cli.command);
    if let Err(fail) = barchan::legacy::check_env().at_stage(Stage::Config) {
        return emit_failure(format, command_name, module_hint.as_deref(), fail);
    }

    if let Cmd::Watch { target, tools, test, interval_ms, debounce_ms, max_runs } = cli.command {
        let cfg = WatchConfig {
            interval: Duration::from_millis(interval_ms),
            debounce: Duration::from_millis(debounce_ms),
            max_runs,
        };
        return match run_watch(&target, &tools, test, cfg, format) {
            Ok(()) => ExitCode::SUCCESS,
            Err(fail) => emit_failure(format, command_name, tools.module.as_deref(), fail),
        };
    }

    // The protocol owns standard output, so this prints no report.
    if let Cmd::Lsp { tools } = &cli.command {
        return match run_lsp(tools) {
            Ok(code) => code,
            Err(e) => emit_failure(OutputFormat::Human, command_name, module_hint.as_deref(), e),
        };
    }

    match run(cli.command, format) {
        Ok(success) => {
            if format == OutputFormat::Json {
                let report = Report::success(
                    command_name,
                    success.verification_layer,
                    tool_versions(module_hint.as_deref()),
                    success.artifacts,
                    success.result,
                );
                print_json(&report.json());
            }
            ExitCode::SUCCESS
        }
        Err(fail) => emit_failure(format, command_name, module_hint.as_deref(), fail),
    }
}

fn handle_cli_parse_error(err: clap::Error) -> ExitCode {
    if !err.use_stderr() {
        err.exit();
    }
    if raw_args_want_json() {
        let diag = Diagnostic::new(
            Category::Usage,
            Stage::Config,
            "invalid command-line arguments",
            "Run `barchan --help` to see valid commands and options.",
        )
        .with_cause(err.to_string().trim());
        let report = Report::failure("cli", tool_versions(None), None, diag);
        print_json(&report.json());
        return ExitCode::from(Category::Usage.exit_code());
    }
    err.exit();
}

fn raw_args_want_json() -> bool {
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "--format=json" || (arg == "--format" && args.next().as_deref() == Some("json")) {
            return true;
        }
    }
    false
}

fn command_name(cmd: &Cmd) -> &'static str {
    match cmd {
        Cmd::Init { .. } => "init",
        Cmd::Status { .. } => "status",
        Cmd::Build { .. } => "build",
        Cmd::Test { .. } => "test",
        Cmd::ClientTest { .. } => "client-test",
        Cmd::Evidence { .. } => "evidence",
        Cmd::Verify(_) => "verify",
        Cmd::Check { .. } => "check",
        Cmd::Trace { .. } => "trace",
        Cmd::Watch { .. } => "watch",
        Cmd::Fmt { .. } => "fmt",
        Cmd::Lsp { .. } => "lsp",
        Cmd::Translate { .. } => "translate",
        Cmd::TestArtifacts { .. } => "test-artifacts",
        Cmd::TestDeployments { .. } => "test-deployments",
        Cmd::Benchmark { .. } => "benchmark",
        Cmd::FoundryArtifact { .. } => "foundry-artifact",
        Cmd::Debug { .. } => "debug",
        Cmd::Workspace(_) => "workspace",
        Cmd::Doctor { .. } => "doctor",
        Cmd::Diff(_) => "diff",
        Cmd::Compat(_) => "compat",
        Cmd::CompatReplay { .. } => "compat-replay",
        Cmd::Replay { .. } => "replay",
    }
}

fn module_hint(cmd: &Cmd) -> Option<PathBuf> {
    match cmd {
        Cmd::Build { tools, .. }
        | Cmd::Test { tools, .. }
        | Cmd::ClientTest { tools, .. }
        | Cmd::Watch { tools, .. }
        | Cmd::Doctor { tools }
        | Cmd::Lsp { tools } => tools.module.clone(),
        Cmd::Verify(args) => args.tools.module.clone(),
        Cmd::Workspace(cmd) => cmd.module(),
        Cmd::Diff(args) => args.tools.module.clone(),
        _ => None,
    }
}

fn tool_versions(explicit_module: Option<&Path>) -> ToolVersions {
    let bazel = project::locate_module(explicit_module)
        .ok()
        .map(|m| fs::read_to_string(m.join(".bazelversion")).unwrap_or_default().trim().to_owned())
        .filter(|v| !v.is_empty())
        .unwrap_or_else(|| include_str!("../rattle/.bazelversion").trim().to_owned());
    ToolVersions {
        barchan: env!("CARGO_PKG_VERSION"),
        rattle_revision: RATTLE_REVISION,
        solc: solc::VERSION,
        anvil: anvil::VERSION,
        bazel,
    }
}

fn print_json(value: &Value) {
    let text = serde_json::to_string_pretty(value).expect("a JSON report serializes");
    println!("{text}");
}

fn emit_failure(format: OutputFormat, command: &str, module_hint: Option<&Path>, fail: CommandFailure) -> ExitCode {
    let diag = diagnostics::classify_error(fail.stage, &fail.error);
    let exit_code = diag.category.exit_code();
    match format {
        OutputFormat::Human => {
            eprint!("{}", diagnostics::format_human_error(&diag, fail.artifacts.as_deref()));
        }
        OutputFormat::Json => {
            let report = Report::failure(command, tool_versions(module_hint), fail.artifacts.map(|a| *a), diag);
            print_json(&report.json());
        }
    }
    ExitCode::from(exit_code)
}

fn artifact_report_from_status(status: &ArtifactStatus) -> ArtifactReport {
    ArtifactReport {
        status: status.status.as_str(),
        dir: Some(status.dir.display().to_string()),
        proof_status: status.proof_status.clone(),
        changed_inputs: status.changed_inputs.clone(),
        preserved: status.preserved,
        unproved: status.unproved.clone(),
        outdated: status.outdated.clone(),
    }
}

fn run(cmd: Cmd, format: OutputFormat) -> CmdResult {
    match cmd {
        Cmd::Init { dir, name } => run_init(&dir, name.as_deref(), format),
        Cmd::Status { target, check } => run_status(&target, check, format),
        Cmd::Build { target, tools, clean, no_cache } => {
            let built = build_any(&target, &tools, BuildOptions { clean, no_cache }, format)?;
            require_unchanged_sources(&target)?;
            Ok(built)
        }
        Cmd::Test { target, tools, clean, no_cache, record } => {
            test_unchanged(&target, &tools, BuildOptions { clean, no_cache }, record, format)
        }
        Cmd::ClientTest { target, constructor_args, tools } => {
            run_client_test(&target, constructor_args.as_ref(), &tools, format)
        }
        Cmd::Evidence { project, out, build_out, profile: ProfileArg { profile }, proof, solc } => {
            let opts = EvidenceOptions {
                project_dir: &project,
                build_out_root: build_out.as_deref(),
                bundle_dir: &out,
                profile,
                solc: &Tool::Solc.resolve(solc.as_deref()),
                proof: proof.as_deref(),
            };
            run_evidence(&opts, format)
        }
        Cmd::Verify(args) => run_verify(&args, format),
        Cmd::Watch { .. } | Cmd::Lsp { .. } => unreachable!("handled in main"),
        Cmd::Fmt { paths, check, formatter } => run_fmt(&paths, check, &formatter.path(), format),
        Cmd::Check { dir, layout } => program::check(&dir, layout.as_deref(), format),
        Cmd::Trace { artifact_dir, function, source, solc } => {
            let solc = Tool::Solc.resolve(solc.as_deref());
            program::trace(&artifact_dir, &function, source.as_deref(), &solc, format)
        }
        Cmd::Translate { mir, program, out, solc, profile: ProfileArg { profile } } => {
            let solc = Tool::Solc.resolve(solc.as_deref());
            match program {
                Some(dir) => program::translate(&mir, &dir, &out, &solc, profile, format),
                None => run_translate(&mir, &out, &solc, profile, format),
            }
        }
        Cmd::TestArtifacts { dir, oracle, vectors, scenarios, record, profile, solc, anvil } => run_test_artifacts(
            &ArtifactTestInputs {
                dir: &dir,
                oracle: &oracle,
                vectors: vectors.as_deref(),
                scenarios: scenarios.as_deref(),
                record: record.as_deref(),
            },
            profile,
            &EvmTools::resolve(solc.as_deref(), anvil.as_deref()),
            format,
        ),
        Cmd::TestDeployments {
            scenarios,
            sets,
            solidity_sets,
            record,
            solc,
            anvil,
            profile: ProfileArg { profile },
        } => run_test_deployments(
            &scenarios,
            &sets,
            &solidity_sets,
            record.as_deref(),
            &EvmTools::resolve(solc.as_deref(), anvil.as_deref()),
            profile,
            format,
        ),
        Cmd::Benchmark {
            pool,
            token,
            token_alt,
            reference_pool,
            reference_token,
            access_harness,
            suite,
            out,
            markdown,
            solc,
            anvil,
            profile: ProfileArg { profile },
        } => {
            let evm = EvmTools::resolve(solc.as_deref(), anvil.as_deref());
            run_benchmark(
                &benchmark::Config {
                    pool: &pool,
                    token: &token,
                    token_alt: &token_alt,
                    reference_pool: &reference_pool,
                    reference_token: &reference_token,
                    access_harness: &access_harness,
                    suite: &suite,
                    solc: &evm.solc,
                    anvil: &evm.anvil,
                    profile,
                },
                &out,
                markdown.as_deref(),
                format,
            )
        }
        Cmd::FoundryArtifact { dir, source, out, solc } => {
            run_foundry_artifact(&dir, source.as_deref(), &out, &Tool::Solc.resolve(solc.as_deref()), format)
        }
        Cmd::Debug { forge_dump, tx, rpc_url, artifacts, sources, solc } => {
            let input = match (forge_dump, tx, rpc_url) {
                (Some(path), _, _) => debug::Input::ForgeDump(path),
                (_, Some(hash), Some(rpc_url)) => debug::Input::Transaction { rpc_url, hash },
                _ => unreachable!("clap requires a dump, or a transaction and its node"),
            };
            run_debug(&input, &artifacts, &sources, &Tool::Solc.resolve(solc.as_deref()), format)
        }
        Cmd::Workspace(cmd) => workspace_commands::run(cmd, format),
        Cmd::Doctor { tools } => run_doctor(&tools, format),
        Cmd::Diff(args) => run_diff(&args, format),
        Cmd::Compat(args) => run_compat(args, format),
        Cmd::CompatReplay { file, solc, anvil } => {
            let evm = EvmTools::resolve(solc.as_deref(), anvil.as_deref());
            let compat::Reproduced { result, executed } =
                compat::replay(&file, &evm.solc, &evm.anvil).at_stage(Stage::EvmTest)?;
            if format == OutputFormat::Human {
                let f = &result["failure"];
                println!("reproduced {}: {} at step {} in {}", result["case"], f["class"], f["step"], f["observable"]);
                println!("expected {}\nobserved {}", f["expected"], f["observed"]);
            }
            Ok(CommandSuccess { verification_layer: compat_layer(executed), artifacts: None, result })
        }
        Cmd::Replay { repro, expect_disagreement, solc, anvil } => {
            let evm = EvmTools::resolve(solc.as_deref(), anvil.as_deref());
            run_replay(&repro, expect_disagreement, &evm.solc, &evm.anvil, format)
        }
    }
}

/// Builds a program, or else a crate or project with a plan, a wrapper or neither.
fn build_any(target: &Target, tools: &Tools, build_opts: BuildOptions, format: OutputFormat) -> CmdResult {
    let fail = || best_effort_failure_artifacts(target);
    if wrapper::is_program(&target.crate_dir).at_stage_with(Stage::Config, fail)? {
        return program::build(target, tools, build_opts, format).map(|b| b.success());
    }
    build(target, tools, build_opts, format).map(|proved| build_success(&proved))
}

/// Fails if the author's sources are not the ones that the build which just ended has read. It proved and published
/// those, which is what `artifacts` then says. `watch` and `workspace` compare them themselves.
fn require_unchanged_sources(target: &Target) -> CmdResult<()> {
    let status = inspect_target_status(target).at_stage(Stage::Publication)?.status;
    if status.status == Freshness::Current {
        return Ok(());
    }
    let problem = format!(
        "the sources changed during the build ({}), so {} is not a build of what they are now",
        status.changed_inputs.join(", "),
        status.dir.display()
    );
    let diag = Diagnostic::new(Category::StaleArtifacts, Stage::Publication, problem, "Run `barchan build` again.");
    // This run put that build there, so it preserved nothing.
    let artifacts = ArtifactReport { preserved: false, ..artifact_report_from_status(&status) };
    Err(CommandFailure::from_diag(diag, Some(artifacts)))
}

fn build_success(proved: &Proved) -> CommandSuccess {
    let mut result = built_json(&proved.export.crate_name, &proved.export.target, &proved.built.built());
    result["timings"] = proved.timings.json();
    CommandSuccess {
        verification_layer: VerificationLayer::checked_build(),
        artifacts: Some(ArtifactReport::current(&proved.built.dir, artifacts::PROVED)),
        result,
    }
}

fn built_json(crate_name: &str, target: &str, built: &Built) -> Value {
    let functions: Vec<Value> =
        built.functions.iter().map(|(sig, sel)| json!({ "signature": sig, "selector": sel })).collect();
    json!({
        "crate": crate_name,
        "target": target,
        "dir": built.dir.display().to_string(),
        "functions": functions,
        "creation_len": built.creation_len,
        "runtime_len": built.runtime_len,
    })
}

fn run_init(dir: &Path, name: Option<&str>, format: OutputFormat) -> CmdResult {
    match project::init(dir, name) {
        Ok(res) => {
            if format == OutputFormat::Human {
                println!("Initialized barchan project `{}` in {}", res.name, res.dir.display());
                for file in &res.created {
                    println!("  created {}", file.display());
                }
                println!("next: run `barchan build` and `barchan client-test` in {}", res.dir.display());
            }
            let created: Vec<String> = res.created.iter().map(|p| p.display().to_string()).collect();
            Ok(CommandSuccess {
                verification_layer: VerificationLayer::none(),
                artifacts: None,
                result: json!({
                    "dir": res.dir.display().to_string(),
                    "name": res.name,
                    "created": created,
                }),
            })
        }
        Err(err) => {
            if let Some(conflict) = err.downcast_ref::<InitConflict>() {
                let files: Vec<String> = conflict.conflicting.iter().map(|p| p.display().to_string()).collect();
                let diag = Diagnostic::new(
                    Category::InitConflict,
                    Stage::Init,
                    format!("refused to overwrite existing files in {}", conflict.dir.display()),
                    "Choose an empty directory or move the conflicting files before running `barchan init`.",
                )
                .with_location(files.first().map(|f| diagnostics::Location {
                    file: f.clone(),
                    line: None,
                    column: None,
                }))
                .with_cause(conflict.to_string())
                .with_details(Some(json!({ "dir": conflict.dir.display().to_string(), "conflicting": files })));
                return Err(CommandFailure::from_diag(diag, None));
            }
            let msg = format!("{err:#}");
            if INVALID_NAME_HINTS.iter().any(|hint| msg.contains(hint)) {
                let diag = Diagnostic::new(
                    Category::Usage,
                    Stage::Init,
                    msg,
                    "Pass a valid lowercase crate name with `--name <name>` (e.g. `my_counter`).",
                );
                return Err(CommandFailure::from_diag(diag, None));
            }
            Err(CommandFailure::new(Stage::Init, err, None))
        }
    }
}

fn run_fmt(paths: &[PathBuf], check: bool, program: &Path, output: OutputFormat) -> CmdResult {
    let files = format::collect(paths).at_stage(Stage::Format)?;
    let mut changed: Vec<String> = vec![];
    let mut failures: Vec<anyhow::Error> = vec![];
    // One unreadable file must not hide the state of the others.
    for file in &files {
        match format::format_file(file, check, program) {
            Ok(Outcome::Unchanged) => {}
            Ok(Outcome::Changed) => changed.push(file.display().to_string()),
            Err(e) => failures.push(e),
        }
    }
    if output == OutputFormat::Human {
        for file in &changed {
            println!("{} {file}", if check { "would format" } else { "formatted" });
        }
    }
    let result = json!({ "files": files.len(), "changed": changed, "check": check });
    if let Some(first) = failures.first() {
        let cause: Vec<String> = failures.iter().map(|e| format!("{e:#}")).collect();
        let mut diag = diagnostics::classify_error(Stage::Format, first);
        if failures.iter().any(|e| e.is::<LayoutChanged>()) {
            diag.category = Category::InternalError;
            diag.next_action = "Report the file and `barchan doctor`'s output.".to_owned();
        } else if diag.category == Category::SyntaxError && first.chain().any(|e| e.is::<io::Error>()) {
            diag.category = Category::InternalError;
            diag.next_action = "Check that the path exists and can be read and written.".to_owned();
        }
        diag.message = format!("{} of {} files could not be formatted and are unchanged", cause.len(), files.len());
        diag.cause = cause.join("\n");
        return Err(CommandFailure::from_diag(diag.with_details(Some(result)), None));
    }
    if check && !changed.is_empty() {
        let diag = Diagnostic::new(
            Category::Unformatted,
            Stage::Format,
            format!("{} of {} files are not laid out", changed.len(), files.len()),
            "Run `barchan fmt` on the listed files.",
        )
        .with_cause(changed.join("\n"))
        .with_details(Some(result));
        return Err(CommandFailure::from_diag(diag, None));
    }
    Ok(CommandSuccess { verification_layer: VerificationLayer::none(), artifacts: None, result })
}

fn run_lsp(tools: &Tools) -> CmdResult<ExitCode> {
    let config = lsp::Config {
        formatter: tools.formatter.path(),
        bazel: tools.bazel_path(),
        bazel_output_base: tools.bazel_output_base.clone(),
    };
    let clean = lsp::serve(io::stdin(), io::stdout(), config).at_stage(Stage::Editor)?;
    Ok(if clean { ExitCode::SUCCESS } else { ExitCode::FAILURE })
}

/// Computes current artifact status for either a standalone project or an in-repo crate, without mutating disk.
fn inspect_target_status(target: &Target) -> Result<project::TargetArtifacts> {
    project::inspect_target(&target.crate_dir, target.out.as_deref(), Some(target.profile.profile), true)
}

fn best_effort_failure_artifacts(target: &Target) -> Option<ArtifactReport> {
    match inspect_target_status(target) {
        Ok(inspected) => Some(artifact_report_from_status(&inspected.status)),
        // The sources can't be read, so nothing says what changed since the last build.
        Err(_) => preserved_unchecked_artifact(&project::artifact_dir(&target.crate_dir, target.out.as_deref())?),
    }
}

fn run_evidence(opts: &EvidenceOptions<'_>, format: OutputFormat) -> CmdResult {
    let res = verify::package_evidence(opts).at_stage(Stage::Evidence)?;

    if format == OutputFormat::Human {
        println!("evidence:     {}", res.bundle_dir.display());
        println!("manifest:     {}", res.evidence_json_path.display());
        println!("artifacts:    {}", res.evidence_json["artifact_dir"].as_str().unwrap_or_default());
        for (label, value) in &res.summary {
            println!("{:<14}{value}", format!("{label}:"));
        }
    }

    Ok(CommandSuccess {
        verification_layer: VerificationLayer::none(),
        artifacts: None,
        result: json!({
            "bundle_dir": res.bundle_dir.display().to_string(),
            "evidence_json": res.evidence_json_path.display().to_string(),
            "artifact_dir": res.evidence_json["artifact_dir"],
            "identities": res.evidence_json["identities"],
        }),
    })
}

fn run_verify(args: &VerifyArgs, format: OutputFormat) -> CmdResult {
    if let Some(out) = &args.out {
        verify::remove_old_report(out, &args.evidence).at_stage(Stage::Verify)?;
    }
    barchan::legacy::check_project_dir(&args.project_dir, project::MANIFEST_FILE).at_stage(Stage::Config)?;
    let solc_path = args.tools.solc_path();
    let bazel_path = args.tools.bazel_path();
    let report = verify::verify(&VerifyOptions {
        project_dir: &args.project_dir,
        evidence_path: &args.evidence,
        deployment: args.deployment(),
        no_cache: args.no_cache,
        skip_lean: args.skip_lean,
        require_lean_proof: args.require_lean_proof,
        out_report: args.out.as_deref(),
        solc: &solc_path,
        bazel: &bazel_path,
        bazel_output_base: args.tools.bazel_output_base.as_deref(),
        module: args.tools.module.as_deref(),
        verification: args.verification.as_deref(),
    })
    .at_stage(Stage::Verify)?;

    if format == OutputFormat::Human {
        print!("{}", verify::format_human_summary(&report));
        if let Some(out) = &args.out {
            println!("report:       {}", out.display());
        }
    }

    if !report.passed {
        let failed = report.failed_claims.join(", ");
        let msg = if failed.is_empty() {
            "verification failed required claims".to_owned()
        } else {
            format!("verification failed claims: {failed}")
        };
        let diag = Diagnostic::new(
            Category::TestFailure,
            Stage::Verify,
            msg,
            "Inspect the failing verification claim codes above and re-run after fixing the discrepancy.",
        )
        .with_details(Some(report.json));
        return Err(CommandFailure::from_diag(diag, None));
    }

    let lean_status = match report.claims["lean_runtime_proof"].status {
        ClaimStatus::Pass => "proved",
        ClaimStatus::Unchecked => "unchecked",
        ClaimStatus::Fail => "failed",
    };
    let layer = VerificationLayer {
        checked_build: report.claims["source_proof"].status == ClaimStatus::Pass
            && report.claims["guard_proof"].status == ClaimStatus::Pass,
        unchecked_translation: false,
        host_run: false,
        evm_test: false,
        lean_proof: lean_status,
    };

    Ok(CommandSuccess { verification_layer: layer, artifacts: None, result: report.json })
}

/// What was found in the artifact directory, if it is a build made from the current sources. Any other is refused, so
/// that no result is attributed to sources it does not come from. So is an `unchecked` translation. A program without items is
/// `unproved` and passes, since `build` has nothing more to prove about it.
fn require_current(target: &Target, stage: Stage) -> CmdResult<(project::TargetArtifacts, ArtifactReport)> {
    let inspected = inspect_target_status(target).at_stage(stage)?;
    let report = artifact_report_from_status(&inspected.status);
    let dir = inspected.artifact_dir.display();
    let problem = match (inspected.status.status, report.proof_status.as_deref()) {
        (Freshness::Current, Some(artifacts::PROVED | publish::UNPROVED)) => {
            return Ok((inspected, report));
        }
        (Freshness::Current, _) => format!("{dir} was translated from a saved export, whose proof was not checked"),
        (Freshness::Stale, _) => {
            format!("{dir} was not built from the current sources; changed: {}", report.changed_inputs.join(", "))
        }
        (Freshness::Absent, _) => format!("there is no build in {dir}"),
    };
    // A build with other settings would leave this one as it is.
    let mut build = "barchan build".to_owned();
    if target.profile.profile != Profile::Default {
        build.push_str(&format!(" --profile {}", target.profile.profile.name()));
    }
    if let Some(out) = &target.out {
        build.push_str(&format!(" --out {}", out.display()));
    }
    let next = format!("Run `{build}` and repair what it reports until it passes, then run this command again.");
    let diag = Diagnostic::new(Category::StaleArtifacts, stage, problem, next);
    Err(CommandFailure::from_diag(diag, Some(report)))
}

/// `require_current` for a build that the workspace's lock vouches for too.
fn require_locked_build(
    target: &Target,
    module: Option<&Path>,
    stage: Stage,
) -> CmdResult<(project::TargetArtifacts, ArtifactReport)> {
    let dir = project::canonical_dir(&target.crate_dir).at_stage(Stage::Config)?;
    // The lock first: a changed library also makes the build stale, but building again would not help.
    lock::require_project(&dir, module).at_stage(Stage::Config)?;
    let (inspected, report) = require_current(target, stage)?;
    lock::require_build(&dir, module, &inspected.artifact_dir).at_stage_with(Stage::Config, || Some(report.clone()))?;
    Ok((inspected, report))
}

fn run_status(target: &Target, check: bool, format: OutputFormat) -> CmdResult {
    // One inspection decides both, so that the report can't contradict the exit code.
    let inspected = if check {
        require_locked_build(target, None, Stage::Status)?.0
    } else {
        inspect_target_status(target).at_stage(Stage::Status)?
    };
    let (name, status) = (inspected.name, inspected.status);
    let report = artifact_report_from_status(&status);
    if format == OutputFormat::Human {
        println!("project:      {name}");
        println!("artifacts:    {} ({})", status.status, status.dir.display());
        if let Some(proof) = &status.proof_status {
            let of = if status.status == Freshness::Stale { " (the published build, not these sources)" } else { "" };
            println!("proof status: {proof}{of}");
        }
        if let Some(unproved) = &status.unproved {
            println!("coverage:     {unproved}");
        }
        if let Some(outdated) = &status.outdated {
            println!("outdated:     {outdated}");
        }
        if !status.changed_inputs.is_empty() {
            println!("changed:      {}", status.changed_inputs.join(", "));
        }
    }
    let mut result = json!({
        "project": name,
        "status": status.status.as_str(),
        "dir": status.dir.display().to_string(),
        "proof_status": status.proof_status,
        "changed_inputs": status.changed_inputs,
    });
    if let Some(unproved) = status.unproved {
        result["unproved"] = unproved.into();
    }
    if let Some(outdated) = status.outdated {
        result["outdated"] = outdated.into();
    }
    Ok(CommandSuccess { verification_layer: VerificationLayer::none(), artifacts: Some(report), result })
}

/// `run_test`, whose result has to be about the sources and the test files as they are at its end. `watch` compares
/// them itself.
fn test_unchanged(
    target: &Target,
    tools: &Tools,
    build_opts: BuildOptions,
    record: Option<PathBuf>,
    format: OutputFormat,
) -> CmdResult {
    let files = TestFiles::of_matrix(&target.crate_dir).at_stage(Stage::Config)?;
    let mut tested = run_test(target, tools, build_opts, record, format)?;
    let (_, report) = require_current(target, Stage::EvmTest)?;
    files.check_unchanged().at_stage_with(Stage::EvmTest, || Some(report.clone()))?;
    tested.artifacts = Some(report);
    Ok(tested)
}

fn run_test(
    target: &Target,
    tools: &Tools,
    build_opts: BuildOptions,
    record: Option<PathBuf>,
    format: OutputFormat,
) -> CmdResult {
    if wrapper::is_program(&target.crate_dir).at_stage(Stage::Config)? {
        return Err(CommandFailure::from_diag(program::refuse_test(&target.crate_dir), None));
    }
    let mut proved = build(target, tools, build_opts, format)?;
    let artifacts_ok = ArtifactReport::current(&proved.built.dir, artifacts::PROVED);
    let current = || Some(artifacts_ok.clone());
    // The lock is released before Anvil runs, so another build can publish here before or during the run.
    let require_current = |built: &Published| {
        built.check_current().at_stage_with(Stage::EvmTest, || best_effort_failure_artifacts(target))
    };
    let evm = tools.evm_tools();

    let oracle = read_oracle(&proved.oracle_path).at_stage_with(Stage::Config, current)?;
    let vectors_path = proved.source_dir.join("VECTORS");
    let scenarios_path = proved.source_dir.join("SCENARIOS");
    let plan = match proved.wrapper.as_ref().map(|w| &w.wrapper) {
        Some(Wrapper::Contract(plan)) => Some(plan),
        _ => None,
    };

    if plan.is_some_and(|p| p.runner() == Runner::Scenarios) {
        // Release the workspace lock before multi-contract builds or Anvil scenario runs.
        proved.lock.take();
        if vectors_path.exists() || !scenarios_path.exists() {
            return Err(CommandFailure::new(
                Stage::Config,
                anyhow!(
                    "{} has a stateful contract plan: it needs {} and no VECTORS",
                    proved.krate.package,
                    scenarios_path.display()
                ),
                current(),
            ));
        }
        let text = fs::read_to_string(&scenarios_path)
            .with_context(|| format!("could not read {}", scenarios_path.display()))
            .at_stage_with(Stage::Config, current)?;
        if Deployments::is_multi(&text) {
            let evm_res = test_deployments(
                &proved,
                oracle,
                (&scenarios_path, &text, record.as_deref()),
                target,
                tools,
                build_opts.no_cache,
                format,
            )?;
            return Ok(CommandSuccess {
                verification_layer: VerificationLayer::checked_test(false),
                artifacts: Some(artifacts_ok),
                result: evm_res,
            });
        }
        let record = record
            .map(|r| record_path(&[&proved.built.dir], &r))
            .transpose()
            .at_stage_with(Stage::Publication, current)?;
        let scenarios = read_scenarios(&scenarios_path).at_stage_with(Stage::Config, current)?;
        if format == OutputFormat::Human {
            println!("Rattle host run: none (a stateful plan's items are not run in Rattle's interpreter)");
        }
        require_current(&proved.built)?;
        let evm_res =
            run_and_report_scenarios(&proved.built, &evm.anvil, &oracle, &scenarios, record.as_deref(), format)
                .at_stage_with(Stage::EvmTest, current)?;
        require_current(&proved.built)?;
        return Ok(CommandSuccess {
            verification_layer: VerificationLayer::checked_test(false),
            artifacts: Some(artifacts_ok),
            result: evm_res,
        });
    }

    if record.is_some() {
        return Err(CommandFailure::new(
            Stage::Config,
            anyhow!("--record applies only to a stateful contract plan, which {} is not", proved.krate.package),
            current(),
        ));
    }
    if scenarios_path.exists() {
        return Err(CommandFailure::new(
            Stage::Config,
            anyhow!("{} applies only to a stateful contract plan", scenarios_path.display()),
            current(),
        ));
    }

    let evm_res = if let Some(plan) = plan {
        if !vectors_path.exists() {
            return Err(CommandFailure::new(
                Stage::Config,
                anyhow!("{} has a contract plan but no {}", proved.krate.package, vectors_path.display()),
                current(),
            ));
        }
        let vectors = read_vectors(&vectors_path).at_stage_with(Stage::Config, current)?;
        // Hold `proved.lock` across `build -> word_host_table`, then release before Anvil runs.
        let host = word_host_table(&proved, plan, &oracle, &vectors, format).at_stage_with(Stage::HostRun, current)?;
        proved.lock.take();
        require_current(&proved.built)?;
        let result = evmtest::run_contract(&proved.built, &evm.anvil, &oracle, &vectors, Some(&host))
            .at_stage_with(Stage::EvmTest, current)?;
        report(result, format).at_stage_with(Stage::EvmTest, current)?
    } else {
        if vectors_path.exists() {
            return Err(CommandFailure::new(
                Stage::Config,
                anyhow!(
                    "{} applies only to an EVM.json version 2 contract plan; {} tests every admitted input",
                    vectors_path.display(),
                    proved.krate.package
                ),
                current(),
            ));
        }
        // Hold `proved.lock` across `build -> host_table`, then release before Anvil runs.
        let host = host_table(&proved, format).at_stage_with(Stage::HostRun, current)?;
        proved.lock.take();
        require_current(&proved.built)?;
        let result =
            evmtest::run(&proved.built, &evm.anvil, &oracle, Some(&host)).at_stage_with(Stage::EvmTest, current)?;
        report(result, format).at_stage_with(Stage::EvmTest, current)?
    };
    require_current(&proved.built)?;
    Ok(CommandSuccess {
        verification_layer: VerificationLayer::checked_test(true),
        artifacts: Some(artifacts_ok),
        result: evm_res,
    })
}

/// Tests only a build of the current sources, which must be there and current after the tests too. A workspace member
/// must also match the lock.
fn run_client_test(
    target: &Target,
    constructor_args: Option<&client::Arguments>,
    tools: &Tools,
    format: OutputFormat,
) -> CmdResult {
    let require_current = || require_locked_build(target, tools.module.as_deref(), Stage::ClientTest);
    let (inspected, report) = require_current()?;
    let (anvil, forge, solc) = (tools.anvil_path(), tools.forge_path(), tools.solc_path());
    let programs = client::Programs { anvil: &anvil, forge: &forge, solc: &solc };
    let passed = client::run(&target.crate_dir, &inspected.artifact_dir, constructor_args, &programs)
        .at_stage_with(Stage::ClientTest, || Some(report.clone()))?;
    let (_, report) = require_current()?;
    // Last, so that the build found current above is the one that was tested.
    passed.check_current().at_stage_with(Stage::ClientTest, || best_effort_failure_artifacts(target))?;
    if format == OutputFormat::Human {
        println!("deployed:     {} to {} on a disposable Anvil node", inspected.artifact_dir.display(), passed.address);
        for test in &passed.tests {
            println!("client test:  PASSED {test}");
        }
    }
    Ok(CommandSuccess {
        verification_layer: VerificationLayer::evm_only_test(),
        artifacts: Some(report),
        result: json!({ "passed": passed.tests.len(), "failed": 0, "address": passed.address, "tests": passed.tests }),
    })
}

fn run_watch(
    target: &Target,
    tools: &Tools,
    run_tests: bool,
    config: WatchConfig,
    format: OutputFormat,
) -> CmdResult<()> {
    let standalone = project::ProjectManifest::is_project(&target.crate_dir).at_stage(Stage::Watch)?;
    let root = project::canonical_dir(&target.crate_dir).at_stage(Stage::Watch)?;
    if config.max_runs == Some(0) {
        return Ok(());
    }
    let refresh_oracle = |root: &Path| {
        if standalone && run_tests { ProjectManifest::load(root).ok().map(|m| m.oracle) } else { None }
    };
    let mut watch_target =
        WatchTarget { oracle_rel: refresh_oracle(&root), root, standalone, include_tests: run_tests };
    let mut stat_cache = StatCache::default();

    let mut current = Snapshot::capture_cached(&watch_target, &mut stat_cache).at_stage(Stage::Watch)?;
    let mut seq = 0u64;
    let watch_cmd = if run_tests { "watch-test" } else { "watch" };

    loop {
        seq += 1;
        let started = Instant::now();
        let build_opts = BuildOptions { clean: false, no_cache: false };
        let outcome = if run_tests {
            run_test(target, tools, build_opts, None, format)
        } else {
            build_any(target, tools, build_opts, format)
        };
        let elapsed_ms = started.elapsed().as_millis() as u64;
        watch_target.oracle_rel = refresh_oracle(&watch_target.root);
        let after = Snapshot::capture_cached(&watch_target, &mut stat_cache).at_stage(Stage::Watch)?;
        let changed_during = current.diff(&after);
        let superseded = !changed_during.is_empty();

        let report = match outcome {
            Ok(mut success) => {
                if superseded {
                    mark_superseded(success.artifacts.as_mut(), &changed_during);
                }
                Report::success(
                    watch_cmd,
                    success.verification_layer,
                    tool_versions(tools.module.as_deref()),
                    success.artifacts,
                    success.result,
                )
            }
            Err(mut fail) => {
                if superseded {
                    mark_superseded(fail.artifacts.as_deref_mut(), &changed_during);
                }
                let diag = diagnostics::classify_error(fail.stage, &fail.error);
                Report::failure(watch_cmd, tool_versions(tools.module.as_deref()), fail.artifacts.map(|a| *a), diag)
            }
        };
        emit_watch_event(&report, seq, &current.digest, elapsed_ms, superseded, format);

        if config.max_runs.is_some_and(|max| seq >= max) {
            return Ok(());
        }

        current = if superseded {
            watch::settle_from_cached(&watch_target, after, config.debounce, &mut stat_cache).at_stage(Stage::Watch)?
        } else {
            watch::wait_for_change_cached(&watch_target, &current, &config, &mut stat_cache).at_stage(Stage::Watch)?
        };
        watch_target.oracle_rel = refresh_oracle(&watch_target.root);
    }
}

/// Never report outdated inputs as `current` when a newer edit arrived during the build or test run.
fn mark_superseded(artifacts: Option<&mut ArtifactReport>, changed_during: &[String]) {
    if let Some(art) = artifacts
        && art.status != Freshness::Absent.as_str()
    {
        if art.status == Freshness::Current.as_str() {
            art.preserved = true;
        }
        art.status = Freshness::Stale.as_str();
        art.changed_inputs = changed_during.to_vec();
    }
}

fn emit_watch_event(
    report: &Report,
    sequence: u64,
    input_digest: &str,
    elapsed_ms: u64,
    superseded: bool,
    format: OutputFormat,
) {
    match format {
        OutputFormat::Json => {
            let line = serde_json::to_string(&report.watch_event_json(sequence, input_digest, elapsed_ms))
                .expect("a watch event serializes");
            let mut stdout = io::stdout().lock();
            let _ = writeln!(stdout, "{line}");
            let _ = stdout.flush();
        }
        OutputFormat::Human => {
            if report.ok {
                let status = if superseded { "stale (newer edit pending)" } else { "current" };
                println!("[watch #{sequence}] ok in {elapsed_ms} ms — artifacts: {status}");
            } else if let Some(diag) = &report.diagnostic {
                eprintln!("[watch #{sequence}] failed in {elapsed_ms} ms:");
                eprint!("{}", diagnostics::format_human_error(diag, report.artifacts.as_ref()));
            }
            let _ = io::stdout().flush();
            let _ = io::stderr().flush();
        }
    }
}

fn preserved_unchecked_artifact(dir: &Path) -> Option<ArtifactReport> {
    if !dir.join("build.json").is_file() {
        return None;
    }
    let intact = artifacts::read_digests_of_any_version(dir).ok().filter(|m| !project::is_broken_program(dir, m));
    let proof_status = intact.as_ref().and_then(|v| v["proof"]["status"].as_str().map(ToOwned::to_owned));
    Some(ArtifactReport {
        status: Freshness::Stale.as_str(),
        dir: Some(dir.display().to_string()),
        proof_status,
        changed_inputs: vec![],
        preserved: intact.is_some(),
        unproved: intact.as_ref().and_then(publish::unproved_summary),
        outdated: intact
            .as_ref()
            .filter(|m| artifacts::is_old_program(m))
            .map(|m| artifacts::built_by_another_version(dir, &m["schema"]).advice()),
    })
}

fn run_translate(mir: &Path, out: &Path, solc_path: &Path, profile: Profile, format: OutputFormat) -> CmdResult {
    let bytes = fs::read(mir).with_context(|| format!("could not read {}", mir.display())).at_stage(Stage::Config)?;
    let export = parse_export(&bytes, mir).at_stage(Stage::Config)?;
    let existing_dir = out.join(&export.crate_name);
    let preserved = || preserved_unchecked_artifact(&existing_dir);
    validate_export(&export).at_stage_with(Stage::Validation, preserved)?;
    let built = artifacts::build(
        &artifacts::Options {
            export: &export,
            export_bytes: &bytes,
            out_root: out,
            solc: solc_path,
            profile,
            proof: json!({ "status": "unchecked", "note": "translated directly from a MIR export; no Rattle proof was bound" }),
            inputs: vec![],
        },
        None,
    )
    .at_stage_with(Stage::Solc, preserved)?;
    if format == OutputFormat::Human {
        println!("Rattle proof: UNCHECKED (translate does not run or bind a Rattle proof)");
        report_built(&built.built());
    }
    Ok(CommandSuccess {
        verification_layer: VerificationLayer::unchecked_translation(),
        artifacts: Some(ArtifactReport::current(&built.dir, "unchecked")),
        result: built_json(&export.crate_name, &export.target, &built.built()),
    })
}

/// RFC 0029: writes the published build in `dir` as a Foundry-shaped artifact.
fn run_foundry_artifact(
    dir: &Path,
    source: Option<&Path>,
    out: &Path,
    solc_path: &Path,
    format: OutputFormat,
) -> CmdResult {
    let manifest = artifacts::read_digests(dir).at_stage(Stage::Publication)?;
    let out = record_path(&[dir], out).at_stage(Stage::Publication)?;
    // `record_path` resolved every link in `out`.
    if source.and_then(|s| s.canonicalize().ok()).is_some_and(|s| s == out) {
        let error =
            anyhow!("--out {} is the --source file, which it would overwrite; name another file", out.display());
        return Err(CommandFailure::new(Stage::Config, error, None));
    }
    let (artifact, profile) = if manifest["schema"] == artifacts::SCHEMA_6 {
        program_artifact(dir, source, solc_path)?
    } else {
        contract_artifact(dir, source, solc_path, format)?
    };
    fs::write(&out, artifacts::pretty(&artifact))
        .with_context(|| format!("could not write {}", out.display()))
        .at_stage(Stage::Publication)?;
    if format == OutputFormat::Human {
        print_profile(profile);
        println!("artifact:     {}", out.display());
    }
    Ok(CommandSuccess {
        verification_layer: VerificationLayer::none(),
        artifacts: None,
        result: json!({
            "artifact": out.display().to_string(),
            "source": artifact["sourceName"],
            "profile": profile.name(),
        }),
    })
}

/// RFC 0031: explains a failing execution against published builds.
fn run_debug(
    input: &debug::Input,
    artifacts: &[PathBuf],
    sources: &[PathBuf],
    solc: &Path,
    format: OutputFormat,
) -> CmdResult {
    let report = debug::run(input, artifacts, sources, solc).at_stage(Stage::Debug)?;
    if format == OutputFormat::Human {
        print!("{}", report.text());
    }
    Ok(CommandSuccess {
        verification_layer: VerificationLayer::none(),
        artifacts: None,
        result: serde_json::to_value(&report).map_err(Into::into).at_stage(Stage::Debug)?,
    })
}

/// The Foundry-shaped artifact of a crate's build, and its profile.
fn contract_artifact(
    dir: &Path,
    source: Option<&Path>,
    solc_path: &Path,
    format: OutputFormat,
) -> CmdResult<(Value, Profile)> {
    let p = artifacts::published(dir).at_stage(Stage::Publication)?;
    let text = source
        .map(|s| fs::read_to_string(s).with_context(|| format!("could not read {}", s.display())))
        .transpose()
        .at_stage(Stage::Config)?;
    let name = source.and_then(Path::file_name).map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    let source = text.as_deref().map(|t| (name.as_str(), t));
    let artifact = foundry::artifact(&p, source, solc_path).at_stage(Stage::Solc)?;
    if format == OutputFormat::Human && source.is_some() && p.source_digest.is_none() {
        println!(
            "names:        UNCHECKED (build.json records no CONTRACT digest, so {name} may name parameters differently)"
        );
    }
    Ok((artifact, p.profile))
}

/// The Foundry-shaped artifact of a program's build, and its profile. No `CONTRACT` describes a program.
fn program_artifact(dir: &Path, source: Option<&Path>, solc_path: &Path) -> CmdResult<(Value, Profile)> {
    if source.is_some() {
        let error = anyhow!(
            "{} holds a program ({}), so --source, which takes a CONTRACT, does not apply; leave it out, and the \
             bytecode maps to the program's own files",
            dir.display(),
            artifacts::SCHEMA_6
        );
        return Err(CommandFailure::new(Stage::Config, error, None));
    }
    let p = publish::published(dir).at_stage(Stage::Publication)?;
    Ok((foundry::program_artifact(&p, solc_path).at_stage(Stage::Solc)?, p.profile))
}

struct ArtifactTestInputs<'a> {
    dir: &'a Path,
    oracle: &'a Path,
    vectors: Option<&'a Path>,
    scenarios: Option<&'a Path>,
    record: Option<&'a Path>,
}

fn run_test_artifacts(
    inputs: &ArtifactTestInputs<'_>,
    profile: Option<Profile>,
    evm: &EvmTools,
    format: OutputFormat,
) -> CmdResult {
    let dir = inputs.dir;
    let oracle = read_oracle(inputs.oracle).at_stage(Stage::Config)?;
    let p = artifacts::published(dir).at_stage(Stage::EvmTest)?;
    if let Some(requested) = profile {
        artifacts::require_profile(dir, p.profile, requested).at_stage(Stage::Config)?;
    }
    p.check_reproduced(&evm.solc).at_stage(Stage::Solc)?;
    if format == OutputFormat::Human {
        print_profile(p.profile);
    }
    let evm_res = if let Some(s) = inputs.scenarios {
        let record = inputs.record.map(|r| record_path(&[dir], r)).transpose().at_stage(Stage::Publication)?;
        let scenarios = read_scenarios(s).at_stage(Stage::Config)?;
        run_and_report_scenarios(&p, &evm.anvil, &oracle, &scenarios, record.as_deref(), format)
            .at_stage(Stage::EvmTest)?
    } else {
        let result = match inputs.vectors {
            Some(v) => {
                let vecs = read_vectors(v).at_stage(Stage::Config)?;
                evmtest::run_contract(&p, &evm.anvil, &oracle, &vecs, None).at_stage(Stage::EvmTest)?
            }
            None => evmtest::run(&p, &evm.anvil, &oracle, None).at_stage(Stage::EvmTest)?,
        };
        report(result, format).at_stage(Stage::EvmTest)?
    };
    Ok(CommandSuccess { verification_layer: VerificationLayer::evm_only_test(), artifacts: None, result: evm_res })
}

fn run_test_deployments(
    scenarios: &Path,
    sets: &[String],
    solidity_sets: &[String],
    record: Option<&Path>,
    evm: &EvmTools,
    profile: Profile,
    format: OutputFormat,
) -> CmdResult {
    let text = fs::read_to_string(scenarios)
        .with_context(|| format!("could not read {}", scenarios.display()))
        .at_stage(Stage::Config)?;
    let d = Deployments::parse(&text).with_context(|| format!("in {}", scenarios.display())).at_stage(Stage::Config)?;
    let mut artifact_sets = BTreeMap::new();
    let mut dirs = vec![];
    let mut add = |name: &String, set: ArtifactSet| -> Result<()> {
        if artifact_sets.insert(name.clone(), set).is_some() {
            bail!("set {name} is given twice");
        }
        Ok(())
    };
    for set in sets.chunks(3) {
        let [name, dir, oracle] = set else {
            return Err(CommandFailure::new(
                Stage::Config,
                anyhow!("--set takes a name, a directory and an ORACLE"),
                None,
            ));
        };
        let dir = PathBuf::from(dir);
        let parsed_oracle = read_oracle(Path::new(oracle)).at_stage(Stage::Config)?;
        let published =
            verified_published_set(name, &dir, &parsed_oracle, &evm.solc, profile).at_stage(Stage::EvmTest)?;
        add(name, published).at_stage(Stage::Config)?;
        dirs.push(dir);
    }
    for set in solidity_sets.chunks(3) {
        let [name, source, oracle] = set else {
            return Err(CommandFailure::new(
                Stage::Config,
                anyhow!("--solidity-set takes a name, a Solidity file and an ORACLE"),
                None,
            ));
        };
        let compiled = solidity_set(&evm.solc, name, Path::new(source), Path::new(oracle), profile, format)
            .at_stage(Stage::Solc)?;
        add(name, compiled).at_stage(Stage::Config)?;
    }
    let dirs: Vec<&Path> = dirs.iter().map(PathBuf::as_path).collect();
    let record = record.map(|r| record_path(&dirs, r)).transpose().at_stage(Stage::Publication)?;
    if format == OutputFormat::Human {
        print_profile(profile);
    }
    let evm_res = run_and_report_deployments(&artifact_sets, &evm.anvil, &d, record.as_deref(), format)
        .at_stage(Stage::EvmTest)?;
    Ok(CommandSuccess { verification_layer: VerificationLayer::evm_only_test(), artifacts: None, result: evm_res })
}

fn run_and_report_scenarios(
    p: &Published,
    anvil_path: &Path,
    oracle: &Oracle,
    scenarios: &Scenarios,
    record: Option<&Path>,
    format: OutputFormat,
) -> Result<Value> {
    match record {
        Some(path) => {
            let (result, steps) = evmtest::run_scenarios(p, anvil_path, oracle, scenarios)?;
            report_recorded(result, &steps, path, format)
        }
        None => report(evmtest::run_scenarios_report(p, anvil_path, oracle, scenarios)?, format),
    }
}

fn run_and_report_deployments(
    artifact_sets: &BTreeMap<String, ArtifactSet>,
    anvil_path: &Path,
    deployments: &Deployments,
    record: Option<&Path>,
    format: OutputFormat,
) -> Result<Value> {
    match record {
        Some(path) => {
            let (result, steps) = evmtest::run_deployments(artifact_sets, anvil_path, deployments)?;
            report_recorded(result, &steps, path, format)
        }
        None => report(evmtest::run_deployments_report(artifact_sets, anvil_path, deployments)?, format),
    }
}

/// RFC 0029: runs the conformance suite and fails if its gate does.
fn run_compat(args: CompatArgs, format: OutputFormat) -> CmdResult {
    let evm = EvmTools::resolve(args.solc.as_deref(), args.anvil.as_deref());
    let mut artifacts = BTreeMap::new();
    for (profile, dir) in args.artifacts {
        if artifacts.insert(profile, dir).is_some() {
            let error = anyhow!("--artifacts gives the {profile} profile twice");
            return Err(CommandFailure::new(Stage::Config, error, None));
        }
    }
    let summary = compat::run(&compat::Config {
        suite: args.suite,
        out: args.out,
        profiles: args.profile.map_or_else(|| Profile::ALL.to_vec(), |p| vec![p]),
        cases: args.cases,
        areas: args.areas,
        gate: args.gate,
        artifacts,
        freeze: args.freeze,
        solc: evm.solc,
        anvil: evm.anvil,
    })
    .at_stage(Stage::EvmTest)?;
    if format == OutputFormat::Human {
        print!("{}", summary.text);
    }
    if let [first, rest @ ..] = summary.problems.as_slice() {
        let more = if rest.is_empty() { String::new() } else { format!(" (and {} more)", rest.len()) };
        let error = anyhow!("the {} gate failed: {first}{more}", args.gate.name());
        return Err(CommandFailure::new(Stage::EvmTest, error, None));
    }
    let result = json!({ "gate": summary.report["gate"], "totals": summary.report["totals"] });
    Ok(CommandSuccess { verification_layer: compat_layer(summary.executed), artifacts: None, result })
}

/// What a conformance run or replay checked: the EVM only if a step ran there, because some cases only compile.
fn compat_layer(executed: bool) -> VerificationLayer {
    if executed { VerificationLayer::evm_only_test() } else { VerificationLayer::none() }
}

/// RFC 0022: runs a seeded differential testing campaign and prints its coverage summary.
fn run_diff(args: &DiffArgs, format: OutputFormat) -> CmdResult {
    let fault: Fault = args.fault.into();
    let module = if args.rattle_limit > 0 {
        Some(project::locate_module(args.tools.module.as_deref()).at_stage(Stage::Toolchain)?)
    } else {
        args.tools.module.clone()
    };
    let solc_path = args.tools.solc_path();
    let anvil_path = args.tools.anvil_path();
    let bazel_path = args.tools.bazel_path();
    let config = diff::CampaignConfig {
        seed: args.seed,
        count: args.count,
        input_mode: args.mode.into(),
        run_anvil: !args.no_anvil && args.anvil_limit > 0,
        anvil_limit: args.anvil_limit,
        run_rattle: args.rattle_limit > 0,
        rattle_limit: args.rattle_limit,
        fault,
        out_dir: args.out.clone(),
        solc: Some(solc_path.clone()),
        profile: args.profile,
        anvil: Some(anvil_path.clone()),
        bazel: Some(bazel_path.clone()),
        bazel_output_base: args.tools.bazel_output_base.clone(),
        rattle_module: module.clone(),
        per_program_timeout_ms: args.timeout_ms,
    };
    let report = diff::run_campaign(&config).map_err(|e| CommandFailure::new(Stage::EvmTest, e, None))?;
    if args.rattle_limit > 0 && fault == Fault::None {
        let module = module.as_deref().expect("resolved when rattle_limit > 0");
        let dc = diff::run_distinguishing_rattle_cases(
            module,
            &bazel_path,
            args.tools.bazel_output_base.as_deref(),
            Compiler { solc: &solc_path, profile: args.profile },
            &anvil_path,
        )
        .map_err(|e| CommandFailure::new(Stage::EvmTest, e, None))?;
        for (name, res) in &dc {
            if let Some(d) = &res.disagreement {
                return Err(CommandFailure::new(
                    Stage::EvmTest,
                    anyhow!("distinguishing Rattle case `{name}` disagreed at {} ({}): {}", d.layer, d.kind, d.detail),
                    None,
                ));
            }
        }
        if format == OutputFormat::Human {
            println!(
                "distinguishing Rattle cases: {} proved, guard-checked, host-executed and Anvil-verified (0 disagreements)",
                dc.len()
            );
        }
    }
    if format == OutputFormat::Human {
        println!(
            "diff campaign (seed={}, fault={}): {} distinct valid ({} attempted, {} duplicates, {} validator-rejected, {} outside-analysis, {} timeouts)",
            report.seed,
            report.fault,
            report.distinct_valid,
            report.attempted,
            report.duplicates,
            report.rejected_by_validator,
            report.rejected_by_analysis,
            report.timeouts,
        );
        println!(
            "layers: spec={} validator={} analysis={} interp={} yul={} solc={} anvil={} rattle-proof={} rattle-host={}",
            report.layers.reached_spec,
            report.layers.reached_validator,
            report.layers.reached_analysis,
            report.layers.reached_interp,
            report.layers.reached_yul,
            report.layers.reached_solc,
            report.layers.reached_anvil,
            report.layers.reached_rattle_proof,
            report.layers.reached_rattle_host,
        );
        println!(
            "checks: {} inputs, {} refactor pairs ({} disagreements), {} disagreements found",
            report.total_inputs_checked,
            report.refactor_pairs_checked,
            report.refactor_pair_disagreements,
            report.disagreements_found,
        );
        for r in &report.reproducers {
            println!(
                "reproducer: program #{} layer={} kind={} fault={} size {} -> {} ({} steps){}",
                r.program_index,
                r.failing_layer,
                r.disagreement_kind,
                r.fault,
                r.original_size,
                r.reduced_size,
                r.shrink_steps,
                r.path.as_deref().map_or(String::new(), |p| format!(" -> {p}")),
            );
        }
        if let Some(dir) = &args.out {
            println!("report: {}", dir.display());
        }
    }
    if report.disagreements_found > 0 || report.refactor_pair_disagreements > 0 {
        return Err(CommandFailure::new(
            Stage::EvmTest,
            anyhow!(
                "differential campaign detected {} disagreements and {} refactor pair disagreements",
                report.disagreements_found,
                report.refactor_pair_disagreements
            ),
            None,
        ));
    }
    let verification_layer = VerificationLayer {
        checked_build: report.layers.reached_rattle_proof > 0,
        unchecked_translation: false,
        host_run: report.layers.reached_rattle_host > 0,
        evm_test: report.layers.reached_anvil > 0,
        lean_proof: "none",
    };
    Ok(CommandSuccess { verification_layer, artifacts: None, result: report.to_json() })
}

/// RFC 0022: replays a saved `barchan.repro/1` bundle standalone.
fn run_replay(repro: &Path, expect_disagreement: bool, solc: &Path, anvil: &Path, format: OutputFormat) -> CmdResult {
    let bundle = Reproducer::read_file(repro)
        .with_context(|| {
            KnownFailure::config(
                format!("cannot replay {}", repro.display()),
                "Pass a `barchan.repro/1` file that `barchan diff` wrote.",
            )
        })
        .at_stage(Stage::EvmTest)?;
    let res = diff::repro::replay(&bundle, Some(solc), Some(anvil))
        .map_err(|e| CommandFailure::new(Stage::EvmTest, e, None))?;
    if format == OutputFormat::Human {
        println!(
            "replay {}: layer={} kind={} fault={} reproduced={} ({})",
            repro.display(),
            res.layer,
            bundle.disagreement_kind,
            bundle.fault,
            res.reproduced,
            res.detail,
        );
    }
    if expect_disagreement {
        if !res.reproduced {
            return Err(CommandFailure::new(
                Stage::EvmTest,
                anyhow!("expected recorded disagreement to reproduce, but it did not: {}", res.detail),
                None,
            ));
        }
    } else if res.reproduced || res.disagreement.is_some() {
        return Err(CommandFailure::new(
            Stage::EvmTest,
            anyhow!("reproducer disagreement still reproduces: {}", res.detail),
            None,
        ));
    }
    let verification_layer = VerificationLayer {
        checked_build: false,
        unchecked_translation: false,
        host_run: false,
        evm_test: res.layer == diff::exec::Layer::Anvil,
        lean_proof: "none",
    };
    Ok(CommandSuccess {
        verification_layer,
        artifacts: None,
        result: json!({
            "repro": repro.display().to_string(),
            "layer": res.layer.as_str(),
            "kind": bundle.disagreement_kind.as_str(),
            "fault": bundle.fault.as_str(),
            "reproduced": res.reproduced,
            "detail": res.detail,
        }),
    })
}

fn report_built(built: &Built) {
    for (signature, selector) in &built.functions {
        println!("function:     {signature} selector {selector}");
    }
    println!("bytecode:     {} bytes creation, {} bytes runtime", built.creation_len, built.runtime_len);
    print_profile(built.profile);
    println!("output:       {}", built.dir.display());
}

/// Prints `profile` with the optimizer value that build.json records for it, e.g. `false` for the default.
fn print_profile(profile: Profile) {
    println!("profile:      {} (solc optimizer {})", profile.name(), artifacts::recorded_optimizer(profile));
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
    fn from_outputs(outputs: &OutputGroups, target: &str, group: &str, what: &'static str) -> Result<Self> {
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

/// A crate or standalone project that `build` proved and published, with what `test` needs next.
struct Proved {
    krate: CrateDir,
    /// Directory where user-facing test inputs (`ORACLE`, `VECTORS`, `SCENARIOS`, `SETS`) live.
    source_dir: PathBuf,
    oracle_path: PathBuf,
    out_root: PathBuf,
    bazel: Bazel,
    export: Export,
    models: Vec<Model>,
    wrapper: Option<WrapperFile>,
    built: Published,
    timings: Timings,
    /// Workspace `gen/.lock` kept alive across `build -> host_table` so concurrent builds cannot race.
    lock: Option<File>,
    _temp_output_base: Option<TempOutputBase>,
}

/// Prepared build workspace, lock, snapshot, and parsed configuration before Bazel runs.
struct BuildContext {
    krate: CrateDir,
    /// Where the last build published, unless `--clean` discards it.
    earlier_build: Option<PathBuf>,
    /// The package of the exported crate: `krate`'s own, except that a program may export a shared crate.
    item_package: String,
    source_dir: PathBuf,
    oracle_path: PathBuf,
    out_root: PathBuf,
    remap_prefix: Option<String>,
    bazel: Bazel,
    pin_path: PathBuf,
    pin: CompilerHash,
    snapshot: Vec<(String, String)>,
    wrapper: Option<WrapperFile>,
    /// The program whose items the crate exports (RFC 0030). It has no wrapper.
    program: Option<lang::project::Source>,
    lock: File,
    temp_output_base: Option<TempOutputBase>,
    timings: Timings,
}

impl BuildContext {
    fn remap_error(&self, err: anyhow::Error) -> anyhow::Error {
        let Some(ref prefix) = self.remap_prefix else { return err };
        if let Some(diag) = err.downcast_ref::<Diagnostic>() {
            let mut d = diag.clone();
            d.remap_prefix(prefix);
            return d.into();
        }
        anyhow!(project::remap_staged_path(&format!("{err:#}"), prefix.trim_end_matches('/')))
    }

    /// Reports a failed Bazel build in terms of the sources it checked: the staged copy, which an edit made since
    /// cannot have changed.
    fn bazel_failure(&self, err: anyhow::Error, stage: Stage, target: &Target) -> CommandFailure {
        let artifacts = best_effort_failure_artifacts(target);
        let Some(failure) = err.downcast_ref::<BuildFailure>() else {
            return CommandFailure::new(stage, err, artifacts);
        };
        let prefix = self.remap_prefix.as_deref();
        let diag = diagnostics::parse_bazel_rattle_failure(&failure.output, stage, &failure.target, prefix);
        // A library's crate is named from the workspace's root, and a project's own from its directory.
        let package = format!("{}/", self.item_package);
        let shown_dir = package.strip_prefix(prefix.unwrap_or("")).unwrap_or(&package).trim_end_matches('/');
        let sources = self.krate.module.join(&self.item_package);
        let mut diag = blame::explain(diag, &failure.output, prefix, &sources, shown_dir);
        let mut timings = self.timings.clone();
        timings.lap(stage.as_str());
        if let Some(details) = &mut diag.details {
            details["timings"] = timings.json();
        }
        CommandFailure::from_diag(diag, artifacts)
    }
}

/// Verified MIR export, models, and fingerprinted Bazel outputs from step 1–2 of `build`.
struct CheckedExport {
    export_target: String,
    export: Export,
    export_bytes: Vec<u8>,
    models: Vec<Model>,
    theorem: Fingerprint,
    verified_mir: Fingerprint,
    harness_theorem: Fingerprint,
    crate_mir: Fingerprint,
    harness_label: String,
    proved_guard: Option<ProvedGuard>,
}

impl BuildContext {
    /// The build in `ws`, before its sources are read. `timings` started before `ws` was prepared. Fails if the
    /// module's compiler pin is unreadable.
    fn new(ws: PreparedWorkspace, timings: Timings) -> Result<BuildContext> {
        let pin_path = ws.krate.module.join("COMPILER_HASH");
        Ok(BuildContext {
            pin: CompilerHash::read_pin(&pin_path)?,
            pin_path,
            item_package: ws.krate.package.clone(),
            krate: ws.krate,
            earlier_build: ws.earlier_build,
            source_dir: ws.source_dir,
            oracle_path: ws.oracle_path,
            out_root: ws.out_root,
            remap_prefix: ws.remap_prefix,
            bazel: ws.bazel,
            snapshot: vec![],
            wrapper: None,
            program: None,
            lock: ws.lock,
            temp_output_base: ws.temp_output_base,
            timings,
        })
    }
}

/// Workspace state resolved for either a standalone `barchan.json` project or an in-repo crate.
struct PreparedWorkspace {
    krate: CrateDir,
    earlier_build: Option<PathBuf>,
    source_dir: PathBuf,
    oracle_path: PathBuf,
    out_root: PathBuf,
    remap_prefix: Option<String>,
    bazel: Bazel,
    lock: File,
    temp_output_base: Option<TempOutputBase>,
    precomputed_snapshot: Option<Vec<(String, String)>>,
}

fn build(target: &Target, tools: &Tools, build_opts: BuildOptions, format: OutputFormat) -> CmdResult<Proved> {
    let mut ctx = prepare_build(target, tools, build_opts)?;
    let checked = export_and_validate(&mut ctx, target)?;
    let (guard_target, guard_theorem) = prove_guards(&mut ctx, &checked, target)?;
    publish_proved(ctx, checked, guard_target, guard_theorem, target, tools, format)
}

fn prepare_standalone_workspace(
    target: &Target,
    tools: &Tools,
    build_opts: BuildOptions,
    program: Option<&lang::project::Source>,
) -> CmdResult<PreparedWorkspace> {
    let fail = || best_effort_failure_artifacts(target);
    let project_dir = project::canonical_dir(&target.crate_dir).at_stage_with(Stage::Config, fail)?;
    let mut manifest = ProjectManifest::load(&project_dir).at_stage_with(Stage::Config, fail)?;
    match program {
        // `Source::load` has compared the lock with what it read.
        Some(source) if manifest.functions.is_empty() => {
            manifest.functions = lang::project::item_names(&source.program);
        }
        Some(_) => {}
        None => {
            lock::require(&project_dir, tools.module.as_deref(), []).at_stage_with(Stage::Config, fail)?;
        }
    }
    let canonical_module = project::locate_module(tools.module.as_deref()).at_stage_with(Stage::Toolchain, fail)?;
    let lock = project::lock_project(&project_dir).at_stage_with(Stage::Toolchain, fail)?;
    let workspace_dir = project::overlay_workspace_dir(&project_dir);
    if build_opts.clean {
        let existing_module = workspace_dir.join("rattle");
        if existing_module.is_dir() {
            tools.bazel_for_overlay(&existing_module, build_opts.no_cache, None).shutdown();
        }
        if workspace_dir.symlink_metadata().is_ok() {
            fs::remove_dir_all(&workspace_dir)
                .with_context(|| format!("could not clean {}", workspace_dir.display()))
                .at_stage_with(Stage::Config, fail)?;
        }
    }
    let overlay_module =
        project::prepare_workspace_overlay(&workspace_dir, &canonical_module).at_stage_with(Stage::Toolchain, fail)?;
    let temp_output_base = if build_opts.no_cache {
        Some(TempOutputBase::create(&overlay_module, &tools.bazel_path()).at_stage_with(Stage::Toolchain, fail)?)
    } else {
        None
    };
    let bazel = tools.bazel_for_overlay(
        &overlay_module,
        build_opts.no_cache,
        temp_output_base.as_ref().map(TempOutputBase::path),
    );
    bazel.preflight().at_stage_with(Stage::Toolchain, fail)?;
    let StagedCrate { krate, inputs: staged } = match program.and_then(|p| p.library.as_ref()) {
        Some(library) => library.stage(&manifest, &overlay_module),
        None => project::stage(&project_dir, &manifest, &overlay_module, build_opts.clean),
    }
    .at_stage_with(Stage::Config, fail)?;
    let out_root = target.out.clone().unwrap_or_else(|| project_dir.join(&manifest.out));
    let oracle_path = project_dir.join(&manifest.oracle);
    // A library's files are named from the workspace's root, and a project's own from its directory.
    let is_member = krate.package.starts_with(workspace::STAGED_PREFIX);
    let prefix = if is_member { workspace::STAGED_PREFIX.to_owned() } else { format!("{}/", krate.package) };
    Ok(PreparedWorkspace {
        krate,
        earlier_build: (!build_opts.clean).then(|| out_root.join(&manifest.name)),
        source_dir: project_dir,
        oracle_path,
        out_root,
        remap_prefix: Some(prefix),
        bazel,
        lock,
        temp_output_base,
        precomputed_snapshot: Some(staged),
    })
}

/// `item_crate` is the crate that a program's package exports, which may be another package's. Without one, the target
/// is the exported crate itself.
fn prepare_repo_workspace(
    target: &Target,
    tools: &Tools,
    build_opts: BuildOptions,
    item_crate: Option<&CrateDir>,
) -> CmdResult<PreparedWorkspace> {
    let fail = || best_effort_failure_artifacts(target);
    let locate = if item_crate.is_some() { bazel::locate_package } else { bazel::locate };
    let krate = locate(&target.crate_dir).at_stage_with(Stage::Config, fail)?;
    let temp_output_base = if build_opts.no_cache {
        Some(TempOutputBase::create(&krate.module, &tools.bazel_path()).at_stage_with(Stage::Toolchain, fail)?)
    } else {
        None
    };
    let mut bazel = Bazel::new(krate.module.clone(), tools.bazel_path()).with_output_base(
        temp_output_base.as_ref().map(|t| t.path().to_path_buf()).or_else(|| tools.bazel_output_base.clone()),
    );
    if build_opts.no_cache {
        bazel = bazel.with_disk_cache(DiskCache::Disabled);
    } else if let Some(cache) = project::default_bazel_cache_dir() {
        bazel =
            bazel.with_repository_cache(Some(cache.join("repo"))).with_disk_cache(DiskCache::Dir(cache.join("disk")));
    }
    bazel.preflight().at_stage_with(Stage::Toolchain, fail)?;
    let lock = guard::lock_generated(&krate.module).at_stage_with(Stage::Toolchain, fail)?;
    let out_root = target.out.clone().unwrap_or_else(|| PathBuf::from("out"));
    let mut earlier_build = None;
    if let Some(name) = krate.dir.file_name().and_then(|n| n.to_str()) {
        if build_opts.clean {
            // The generated packages are named after the exported crate.
            let exported = item_crate.unwrap_or(&krate);
            let name = exported.dir.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
            let _ = fs::remove_dir_all(krate.module.join("gen").join(format!("{name}_evm_guard")));
            let _ = fs::remove_dir_all(krate.module.join("gen").join(format!("{name}_evm_table")));
        } else {
            earlier_build = Some(out_root.join(name));
        }
    }
    let source_dir = krate.dir.clone();
    let oracle_path = source_dir.join("ORACLE");
    Ok(PreparedWorkspace {
        krate,
        earlier_build,
        source_dir,
        oracle_path,
        out_root,
        remap_prefix: None,
        bazel,
        lock,
        temp_output_base,
        precomputed_snapshot: None,
    })
}

fn prepare_build(target: &Target, tools: &Tools, build_opts: BuildOptions) -> CmdResult<BuildContext> {
    let timings = Timings::start();
    let fail = || best_effort_failure_artifacts(target);
    let standalone = project::ProjectManifest::is_project(&target.crate_dir).at_stage_with(Stage::Config, fail)?;
    let mut ws = if standalone {
        prepare_standalone_workspace(target, tools, build_opts, None)?
    } else {
        prepare_repo_workspace(target, tools, build_opts, None)?
    };
    let precomputed_snapshot = ws.precomputed_snapshot.take();
    let mut ctx = BuildContext::new(ws, timings).at_stage_with(Stage::Toolchain, fail)?;
    let snapshot = match precomputed_snapshot {
        Some(inputs) => inputs,
        None => inputs::snapshot(&ctx.krate).map_err(|e| ctx.remap_error(e)).at_stage_with(Stage::Config, fail)?,
    };
    let wrapper = Wrapper::load(&ctx.krate.dir)
        .with_context(|| {
            format!("in {}", if standalone { ctx.source_dir.display().to_string() } else { ctx.krate.package.clone() })
        })
        .map_err(|e| ctx.remap_error(e))
        .at_stage_with(Stage::Config, fail)?;

    for source in Source::ALL {
        let config = format!("{}/{}", ctx.krate.package, source.file_name());
        let snapshotted = snapshot.iter().find(|(name, _)| *name == config).map(|(_, sha)| sha.clone());
        let used = wrapper.as_ref().filter(|w| w.source == source).map(|w| sha256_hex(&w.source_bytes));
        if snapshotted != used {
            return Err(CommandFailure::new(
                Stage::Config,
                anyhow!("{config} changed while it was read; run it again"),
                fail(),
            ));
        }
    }
    ctx.snapshot = snapshot;
    ctx.wrapper = wrapper;
    Ok(ctx)
}

/// Stages the guard of the last published build so that one Bazel run can prove it with the export.
///
/// Only when the crate has not changed since then. After an edit that guard may be stale, which costs a wasted
/// proof, and any failure repeats the whole run without it.
fn stage_early_guard(ctx: &BuildContext) -> Option<EarlyGuard> {
    let published = ctx.earlier_build.as_ref()?;
    let manifest: Value = serde_json::from_slice(&fs::read(published.join("build.json")).ok()?).ok()?;
    if !inputs::changed(&artifacts::recorded_source_inputs(&manifest), &ctx.snapshot).is_empty() {
        return None;
    }
    let earlier = export::parse(&fs::read_to_string(published.join("mir.txt")).ok()?).ok()?;
    earlier.require_compiler(&ctx.pin, &ctx.pin_path).ok()?;
    EarlyGuard::stage(&earlier, &ctx.item_package, &ctx.krate.module)
}

fn export_and_validate(ctx: &mut BuildContext, target: &Target) -> CmdResult<CheckedExport> {
    ctx.timings.lap("prepare");
    let fail = || best_effort_failure_artifacts(target);
    let export_target = format!("//{}:{EXPORT_TARGET}", ctx.krate.package);
    let (export_outputs, proved_guard) = guard::build_export(&ctx.bazel, &export_target, stage_early_guard(ctx))
        .map_err(|e| ctx.bazel_failure(e, Stage::SourceProof, target))?;

    let export_path =
        Bazel::single_output(&export_outputs, &export_target, "export").at_stage_with(Stage::MirExport, fail)?;
    let theorem = Fingerprint::from_outputs(&export_outputs, &export_target, "theorem", "theorem")
        .at_stage_with(Stage::MirExport, fail)?;
    let verified_mir = Fingerprint::from_outputs(&export_outputs, &export_target, "verified", "verified MIR")
        .at_stage_with(Stage::MirExport, fail)?;
    let harness_theorem =
        Fingerprint::from_outputs(&export_outputs, &export_target, "harness_theorem", "harness theorem")
            .at_stage_with(Stage::MirExport, fail)?;
    let crate_mir = Fingerprint::from_outputs(&export_outputs, &export_target, "mir", ".rtm")
        .at_stage_with(Stage::MirExport, fail)?;
    let harness_path =
        Bazel::single_output(&export_outputs, &export_target, "harness_label").at_stage_with(Stage::MirExport, fail)?;
    let harness_label = fs::read_to_string(&harness_path)
        .with_context(|| format!("could not read {}", harness_path.display()))
        .at_stage_with(Stage::MirExport, fail)?
        .trim()
        .to_owned();
    let export_bytes = fs::read(&export_path)
        .with_context(|| format!("could not read {}", export_path.display()))
        .at_stage_with(Stage::MirExport, fail)?;

    let export = parse_export(&export_bytes, &export_path).at_stage_with(Stage::MirExport, fail)?;
    export.require_compiler(&ctx.pin, &ctx.pin_path).at_stage_with(Stage::Toolchain, fail)?;
    if export.package() != ctx.item_package {
        return Err(CommandFailure::new(
            Stage::MirExport,
            anyhow!("{export_target} exported {}, which is not in {}", export.target, ctx.item_package),
            fail(),
        ));
    }
    validate_export(&export).at_stage_with(Stage::Validation, fail)?;
    let models = analysis::models(&export.functions).at_stage_with(Stage::Validation, fail)?;
    // The contract must fit the export before a second proof is spent on it.
    match &ctx.program {
        Some(source) => {
            publish::check_items(&source.program, &export)
                .map_err(anyhow::Error::from)
                .at_stage_with(Stage::Config, fail)?;
            // The profiles refuse the same programs.
            lang::yul::generate(&source.program, Some(&export), Profile::Default)
                .at_stage_with(Stage::Codegen, fail)?;
        }
        None => require_plan_fits(ctx, &export).at_stage_with(Stage::Codegen, fail)?,
    }

    ctx.timings.lap(Stage::SourceProof.as_str());
    Ok(CheckedExport {
        export_target,
        export,
        export_bytes,
        models,
        theorem,
        verified_mir,
        harness_theorem,
        crate_mir,
        harness_label,
        proved_guard,
    })
}

/// Fails unless the crate's configuration, or the pure ABI, resolves against `export`.
fn require_plan_fits(ctx: &BuildContext, export: &Export) -> Result<()> {
    // Both profiles accept the same plans.
    codegen::contract(export, ctx.wrapper.as_ref().map(|w| &w.wrapper), Profile::Default)
        .with_context(|| match &ctx.wrapper {
            Some(w) if w.source == Source::Declared => {
                format!(
                    "in {}: the plan declared in {} does not fit the export",
                    ctx.krate.package,
                    Source::Declared.file_name()
                )
            }
            _ => format!("in {}", ctx.krate.package),
        })
        .map_err(|e| ctx.remap_error(e))?;
    Ok(())
}

fn prove_guards(ctx: &mut BuildContext, checked: &CheckedExport, target: &Target) -> CmdResult<(String, PathBuf)> {
    let fail = || best_effort_failure_artifacts(target);
    let g = guard::guard_crate(&checked.export, &checked.models);
    let guard_target = g.proved_target();
    let theorem = |outputs: &OutputGroups| {
        Bazel::single_output(outputs, &guard_target, "theorem").at_stage_with(Stage::GuardProof, fail)
    };
    let guard_theorem = if let Some(outputs) = checked.proved_guard.as_ref().and_then(|p| p.outputs_for(&g)) {
        theorem(outputs)?
    } else {
        g.write(&ctx.krate.module).at_stage_with(Stage::GuardProof, fail)?;
        let outputs = ctx
            .bazel
            .build_outputs(&guard_target, &["theorem"])
            .map_err(|e| ctx.bazel_failure(e, Stage::GuardProof, target))?;
        theorem(&outputs)?
    };
    ctx.timings.lap(Stage::GuardProof.as_str());
    Ok((guard_target, guard_theorem))
}

/// Rechecks the export step's outputs, reports the proofs, and returns `build.json`'s `proof`.
fn proof_record(
    checked: &CheckedExport,
    guard_target: String,
    guard_theorem: &Path,
    target: &Target,
    format: OutputFormat,
) -> CmdResult<Value> {
    let fail = || best_effort_failure_artifacts(target);
    for f in [&checked.theorem, &checked.verified_mir, &checked.harness_theorem, &checked.crate_mir] {
        f.recheck(&checked.export.target).at_stage_with(Stage::Publication, fail)?;
    }
    if format == OutputFormat::Human {
        println!("Rattle proof: PASSED for {} and its dependencies", checked.export.target);
        for (f, m) in checked.export.functions.iter().zip(&checked.models) {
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
    }

    let guard_functions: Vec<_> =
        checked.export.functions.iter().zip(&checked.models).map(|(f, m)| guard::manifest_entry(f, m)).collect();
    let crate_proof = artifacts::crate_proof(
        &checked.theorem.recorded(checked.export_target.clone()),
        &checked.verified_mir.recorded(checked.export_target.clone()),
        &checked.harness_theorem.recorded(checked.harness_label.clone()),
    );
    let sha256 = digest(guard_theorem).at_stage_with(Stage::Publication, fail)?;
    let guard = artifacts::Recorded { target: guard_target, file: file_name(guard_theorem), sha256 };
    Ok(artifacts::proved_record(crate_proof, &guard, guard_functions))
}

fn publish_proved(
    mut ctx: BuildContext,
    checked: CheckedExport,
    guard_target: String,
    guard_theorem: PathBuf,
    target: &Target,
    tools: &Tools,
    format: OutputFormat,
) -> CmdResult<Proved> {
    let fail = || best_effort_failure_artifacts(target);
    let after_snapshot = inputs::snapshot(&ctx.krate).at_stage_with(Stage::Publication, fail)?;
    let changed = inputs::changed(&ctx.snapshot, &after_snapshot);
    if !changed.is_empty() {
        return Err(CommandFailure::new(
            Stage::Publication,
            anyhow!(
                "the sources of {} changed during the build ({}); run it again",
                ctx.krate.package,
                changed.join(", ")
            ),
            fail(),
        ));
    }
    let proof = proof_record(&checked, guard_target, &guard_theorem, target, format)?;
    let inputs = std::iter::once(("crate_mir".to_owned(), checked.crate_mir.sha256)).chain(ctx.snapshot).collect();
    let solc_path = tools.solc_path();
    let built = artifacts::build(
        &artifacts::Options {
            export: &checked.export,
            export_bytes: &checked.export_bytes,
            out_root: &ctx.out_root,
            solc: &solc_path,
            profile: target.profile.profile,
            proof,
            inputs,
        },
        ctx.wrapper.as_ref(),
    )
    .at_stage_with(Stage::Solc, fail)?;
    if format == OutputFormat::Human {
        report_built(&built.built());
    }
    ctx.timings.lap(Stage::Publication.as_str());
    Ok(Proved {
        krate: ctx.krate,
        source_dir: ctx.source_dir,
        oracle_path: ctx.oracle_path,
        out_root: ctx.out_root,
        bazel: ctx.bazel,
        export: checked.export,
        models: checked.models,
        wrapper: ctx.wrapper,
        built,
        timings: ctx.timings,
        lock: Some(ctx.lock),
        _temp_output_base: ctx.temp_output_base,
    })
}

fn read_oracle(path: &Path) -> Result<Oracle> {
    let text = fs::read_to_string(path).with_context(|| format!("could not read {}", path.display()))?;
    Oracle::parse(&text).with_context(|| format!("in {}", path.display()))
}

/// RFC 0018: compiles the set `name` from the hand-written Solidity file `path` under `profile`, under the
/// model of `oracle`.
fn solidity_set(
    solc: &Path,
    name: &str,
    path: &Path,
    oracle: &Path,
    profile: Profile,
    format: OutputFormat,
) -> Result<ArtifactSet> {
    let source = path.canonicalize().with_context(|| format!("set {name}: no file {}", path.display()))?;
    if format == OutputFormat::Human {
        println!("set {name}: compiling {} (hand-written Solidity, not proved)", source.display());
    }
    let compiled = solc::compile_solidity(solc, &source, profile)?;
    ArtifactSet::bytecode(compiled.creation, compiled.runtime, &read_oracle(oracle)?, profile)
}

/// Converts a freshly built `Published` snapshot into a verified [`ArtifactSet`] after rechecking on-disk digests.
fn freshly_built_set(name: &str, p: Published, oracle: &Oracle, profile: Profile) -> Result<ArtifactSet> {
    (|| -> Result<ArtifactSet> {
        p.check_current()?;
        ArtifactSet::from_published(p, oracle, profile)
    })()
    .with_context(|| format!("set {name}"))
}

/// Loads a prebuilt published set `name` from `dir`, checking its manifest, profile, and solc reproduction
/// before Anvil runs (RFC 0025).
fn verified_published_set(
    name: &str,
    dir: &Path,
    oracle: &Oracle,
    solc: &Path,
    profile: Profile,
) -> Result<ArtifactSet> {
    (|| -> Result<ArtifactSet> {
        let p = artifacts::published(dir)?;
        artifacts::require_profile(dir, p.profile, profile)?;
        p.check_reproduced(solc)?;
        ArtifactSet::from_published(p, oracle, profile)
    })()
    .with_context(|| format!("set {name}"))
}

/// RFC 0018: runs a multi-contract `SCENARIOS` file, read from `scenarios_path` as `text`, for the proved crate.
fn test_deployments(
    proved: &Proved,
    oracle: Oracle,
    scenarios_input: (&Path, &str, Option<&Path>),
    target: &Target,
    tools: &Tools,
    no_cache: bool,
    format: OutputFormat,
) -> CmdResult<Value> {
    let (scenarios_path, text, record) = scenarios_input;
    let current = || Some(ArtifactReport::current(&proved.built.dir, artifacts::PROVED));
    let evm = tools.evm_tools();
    let d = Deployments::parse(text)
        .with_context(|| format!("in {}", scenarios_path.display()))
        .at_stage_with(Stage::Config, current)?;
    // Every set is built, loaded or compiled under the profile of the crate under test (RFC 0025).
    let profile = target.profile.profile;
    let sets_path = proved.source_dir.join(sets::FILE);
    let sets_text = fs::read_to_string(&sets_path)
        .with_context(|| {
            format!(
                "could not read {}, which names the artifact set of each contract in SCENARIOS",
                sets_path.display()
            )
        })
        .at_stage_with(Stage::Config, current)?;
    let sets = Sets::parse(&sets_text)
        .with_context(|| format!("in {}", sets_path.display()))
        .at_stage_with(Stage::Config, current)?;
    // SETS can have changed since the build compared the lock.
    lock::require_sets(&proved.source_dir, &sets).at_stage_with(Stage::Config, current)?;
    sets.check_named(d.contracts.iter().map(|(_, set)| set.as_str()))
        .with_context(|| format!("in {}", proved.krate.package))
        .at_stage_with(Stage::Config, current)?;
    let mut artifact_sets = BTreeMap::new();
    let (mut builds, mut others) = (vec![], vec![]);
    let replaced = || best_effort_failure_artifacts(target);
    let mut oracle = Some(oracle);
    for (name, source) in &sets.0 {
        let set = match source {
            SetSource::This => {
                let oracle = oracle.take().expect("exactly one set is `this`");
                builds.push(proved.built.clone());
                freshly_built_set(name, proved.built.clone(), &oracle, profile)
                    .at_stage_with(Stage::EvmTest, replaced)?
            }
            SetSource::Crate(dir) => {
                if format == OutputFormat::Human {
                    println!("set {name}: building {}", dir.display());
                }
                let other = Target {
                    crate_dir: proved.source_dir.join(dir),
                    out: target.out.clone().or_else(|| Some(proved.out_root.clone())),
                    profile: target.profile,
                };
                let built = build(&other, tools, BuildOptions { clean: false, no_cache }, format)?;
                let oracle = read_oracle(&built.oracle_path).at_stage_with(Stage::Config, current)?;
                builds.push(built.built.clone());
                others.push(other);
                freshly_built_set(name, built.built, &oracle, profile).at_stage_with(Stage::EvmTest, replaced)?
            }
            SetSource::Solidity { source, oracle } => {
                let (source, oracle) = (proved.source_dir.join(source), proved.source_dir.join(oracle));
                solidity_set(&evm.solc, name, &source, &oracle, profile, format).at_stage_with(Stage::Solc, current)?
            }
        };
        artifact_sets.insert(name.clone(), set);
    }
    let dirs: Vec<&Path> = builds.iter().map(|b| b.dir.as_path()).collect();
    let record = record.map(|r| record_path(&dirs, r)).transpose().at_stage_with(Stage::Publication, current)?;
    if format == OutputFormat::Human {
        println!("Rattle host run: none (a stateful plan's items are not run in Rattle's interpreter)");
    }
    let result = run_and_report_deployments(&artifact_sets, &evm.anvil, &d, record.as_deref(), format)
        .at_stage_with(Stage::EvmTest, current)?;
    for other in &others {
        require_current(other, Stage::EvmTest)?;
    }
    for built in &builds {
        built.check_current().at_stage_with(Stage::EvmTest, replaced)?;
    }
    Ok(result)
}

fn read_scenarios(path: &Path) -> Result<Scenarios> {
    let text = fs::read_to_string(path).with_context(|| format!("could not read {}", path.display()))?;
    if Deployments::is_multi(&text) {
        bail!(
            "{} declares contracts (RFC 0018); run it with `barchan test-deployments` and an artifact set for each",
            path.display()
        );
    }
    Scenarios::parse(&text).with_context(|| format!("in {}", path.display()))
}

fn read_vectors(path: &Path) -> Result<Vectors> {
    let text = fs::read_to_string(path).with_context(|| format!("could not read {}", path.display()))?;
    Vectors::parse(&text).with_context(|| format!("in {}", path.display()))
}

/// Writes a generated host-table crate, builds its `:table` target in Bazel while the caller holds
/// `proved.lock`, and reads its output text.
fn run_host_table_crate_locked(bazel: &Bazel, module: &Path, table_crate: &guard::GeneratedCrate) -> Result<String> {
    table_crate.write(module)?;
    let table_target = format!("{}:table", table_crate.package());
    let table_outputs = bazel.build_outputs(&table_target, &["table"])?;
    let table = Bazel::single_output(&table_outputs, &table_target, "table")?;
    fs::read_to_string(&table).with_context(|| format!("could not read {}", table.display()))
}

/// RFC 0010: runs each item in Rattle's interpreter on the limbs of every vector input the oracle admits.
fn word_host_table(
    proved: &Proved,
    plan: &Plan,
    oracle: &Oracle,
    vectors: &Vectors,
    format: OutputFormat,
) -> Result<Vec<HostRows>> {
    let rows = word_plan::host_inputs(&proved.export, plan, oracle, vectors)?;
    let table_text = run_host_table_crate_locked(
        &proved.bazel,
        &proved.krate.module,
        &guard::word_table_crate(&proved.export, &rows),
    )?;
    let values = guard::parse_word_table(&table_text, &rows)?;
    let mut host = vec![];
    for ((f, args), results) in rows.into_iter().zip(values) {
        if format == OutputFormat::Human {
            println!("Rattle host run: {} on {} admitted inputs in Rattle's interpreter", f.name(), args.len());
        }
        host.push(HostRows { item: f.name().to_owned(), rows: args.into_iter().zip(results).collect() });
    }
    Ok(host)
}

/// Runs each exported function in Rattle's interpreter on every input its guard admits.
fn host_table(proved: &Proved, format: OutputFormat) -> Result<Vec<Vec<u128>>> {
    let shapes: Vec<analysis::Shape> = proved
        .models
        .iter()
        .map(|m| match m {
            Model::Shape(s) => *s,
            Model::Paths(_) => unreachable!("a word function is exported only with a contract plan"),
        })
        .collect();
    let table_text =
        run_host_table_crate_locked(&proved.bazel, &proved.krate.module, &guard::table_crate(&proved.export, &shapes))?;
    let expected: Vec<(&str, u128)> =
        proved.export.functions.iter().zip(&shapes).map(|(f, s)| (f.name(), s.max_input())).collect();
    let values = guard::parse_table(&table_text, &expected)?;
    if format == OutputFormat::Human {
        for (name, max) in &expected {
            println!("Rattle host run: {name} on {} inputs (0..={max}) in Rattle's interpreter", max + 1);
        }
    }
    Ok(values)
}

/// How many failed checks of a call matrix are printed.
const MAX_SHOWN_FAILURES: usize = 10;

fn report(report: evmtest::Report, format: OutputFormat) -> Result<Value> {
    if format == OutputFormat::Human {
        let mut out = BufWriter::new(io::stdout().lock());
        for p in &report.passed {
            writeln!(out, "PASS {p}")?;
        }
        // One wrong expectation can fail every input.
        for f in report.failed.iter().take(MAX_SHOWN_FAILURES) {
            writeln!(out, "FAIL {f}")?;
        }
        let hidden = report.failed.len().saturating_sub(MAX_SHOWN_FAILURES);
        if hidden > 0 {
            writeln!(out, "and {hidden} more failures")?;
        }
        writeln!(out, "EVM tests: {} passed, {} failed", report.passed.len(), report.failed.len())?;
        out.flush()?;
    }
    if !report.failed.is_empty() {
        let preview = report.failed.iter().take(5).cloned().collect::<Vec<_>>().join("; ");
        bail!("{} EVM checks failed: {preview}", report.failed.len());
    }
    Ok(json!({ "passed": report.passed.len(), "failed": 0 }))
}

/// RFC 0020: validates benchmark output paths before starting Anvil, runs both equivalent-work comparisons,
/// and writes JSON (and optional Markdown) only when every model and equivalence check passes.
fn run_benchmark(cfg: &benchmark::Config<'_>, out: &Path, markdown: Option<&Path>, format: OutputFormat) -> CmdResult {
    let dirs = [cfg.pool, cfg.token, cfg.token_alt];
    let out_path = record_path(&dirs, out).at_stage(Stage::Publication)?;
    if out_path.is_dir() {
        return Err(CommandFailure::new(
            Stage::Config,
            anyhow!("{} is a directory; pass a file path for --out", out.display()),
            None,
        ));
    }
    let md_path = markdown.map(|p| record_path(&dirs, p)).transpose().at_stage(Stage::Publication)?;
    if let Some(p) = &md_path
        && p.is_dir()
    {
        return Err(CommandFailure::new(
            Stage::Config,
            anyhow!("{} is a directory; pass a file path for --markdown", p.display()),
            None,
        ));
    }
    if md_path.as_ref() == Some(&out_path) {
        return Err(CommandFailure::new(
            Stage::Config,
            anyhow!("--out and --markdown must name different files"),
            None,
        ));
    }
    let report = benchmark::run(cfg).at_stage(Stage::EvmTest)?;
    fs::write(&out_path, artifacts::pretty(&report.json()))
        .with_context(|| format!("could not write {}", out_path.display()))
        .at_stage(Stage::Publication)?;
    if format == OutputFormat::Human {
        println!("benchmark JSON: {}", out_path.display());
    }
    if let Some(md_path) = &md_path {
        fs::write(md_path, report.markdown())
            .with_context(|| format!("could not write {}", md_path.display()))
            .at_stage(Stage::Publication)?;
        if format == OutputFormat::Human {
            println!("benchmark MD:   {}", md_path.display());
        }
    }
    Ok(CommandSuccess {
        verification_layer: VerificationLayer::evm_only_test(),
        artifacts: None,
        result: json!({
            "out": out_path.display().to_string(),
            "markdown": md_path.as_ref().map(|p| p.display().to_string()),
        }),
    })
}

/// Where a deployment record for the artifacts in `dirs` will be written, checked before any transaction.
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
            bail!(KnownFailure::conflict(
                format!("{} is inside the artifact directory {}", path.display(), dir.display()),
                "Write the file outside the artifact directory, whose files are only those of its build.",
            ));
        }
    }
    Ok(resolved)
}

/// Reports a scenario run, then writes its deployment record to `path` only if every check passed.
fn report_recorded(result: evmtest::Report, record: &Value, path: &Path, format: OutputFormat) -> Result<Value> {
    let mut summary = report(result, format)?;
    fs::write(path, artifacts::pretty(record)).with_context(|| format!("could not write {}", path.display()))?;
    if format == OutputFormat::Human {
        println!("record:       {}", path.display());
    }
    summary["record"] = json!(path.display().to_string());
    Ok(summary)
}

/// One doctor check entry with its recovery action and tool-vs-config classification flag.
struct DoctorCheck {
    name: String,
    result: Result<()>,
    next_action: String,
    is_tool: bool,
}

impl DoctorCheck {
    fn tool(name: impl Into<String>, result: Result<()>, next_action: impl Into<String>) -> Self {
        Self { name: name.into(), result, next_action: next_action.into(), is_tool: true }
    }

    fn config(name: impl Into<String>, result: Result<()>, next_action: impl Into<String>) -> Self {
        Self { name: name.into(), result, next_action: next_action.into(), is_tool: false }
    }
}

fn run_doctor(tools: &Tools, format: OutputFormat) -> CmdResult {
    let module = project::locate_module(tools.module.as_deref())
        .unwrap_or_else(|_| tools.module.clone().unwrap_or_else(|| PathBuf::from("rattle")));
    let solc_path = tools.solc_path();
    let anvil_path = tools.anvil_path();
    let forge_path = tools.forge_path();
    let formatter_path = tools.formatter.path();
    let bazel_path = tools.bazel_path();
    let bazel = Bazel::new(module.clone(), bazel_path.clone());
    let bazel_version = bazel.pinned_version();
    let rattle_dir = bazel.rattle_module();
    let install_prefix = bazel::module_install_prefix(&module);

    // Run subprocess version/git checks in parallel so doctor latency is max(checks) rather than sum.
    let (revision, solc_res, anvil_res, forge_res, bazel_res, formatter_res) = std::thread::scope(|s| {
        let solc_h = s.spawn(|| solc::check_version(&solc_path));
        let anvil_h = s.spawn(|| anvil::check_version(&anvil_path));
        let forge_h = s.spawn(|| forge::check_version(&forge_path));
        let bazel_h = s.spawn(|| bazel::check_version(&bazel_path, &bazel_version));
        let formatter_h = s.spawn(|| formatter::check(&formatter_path));
        let revision = bazel.rattle_revision();
        (
            revision,
            solc_h.join().expect("solc check thread"),
            anvil_h.join().expect("anvil check thread"),
            forge_h.join().expect("forge check thread"),
            bazel_h.join().expect("bazel check thread"),
            formatter_h.join().expect("formatter check thread"),
        )
    });

    // An installed prefix is repaired by reinstalling it; a checkout has a command for each problem.
    let install = install_prefix.map(|prefix| format!("scripts/setup-toolchain.sh --install {}", prefix.display()));
    let fix = |in_checkout: &str| install.clone().unwrap_or_else(|| in_checkout.to_owned());
    let hint = |in_checkout: &str| match &install {
        Some(cmd) => format!("; re-run `{cmd}`"),
        None => in_checkout.to_owned(),
    };
    let submodule = "; run `git submodule update --init`";
    let compiler = rattle_dir.join("build/rattle");
    let pin = CompilerHash::read_pin(&module.join("COMPILER_HASH")).map(|_| ());

    let checks = [
        DoctorCheck::config(
            format!("vendor/rattle is at {RATTLE_REVISION}"),
            match revision {
                Some(r) if r == RATTLE_REVISION => Ok(()),
                Some(r) => Err(anyhow!("it is at {r}{}", hint(submodule))),
                None if install.is_some() => Err(anyhow!("missing or invalid revision stamp{}", hint(submodule))),
                None => Err(anyhow!("not checked out{}", hint(submodule))),
            },
            fix("git submodule update --init"),
        ),
        DoctorCheck::tool(
            "Rattle compiler is bootstrapped",
            if !rattle_dir.join("MODULE.bazel").is_file() {
                let absent = if install.is_some() { "installed" } else { "checked out" };
                Err(anyhow!("{} is not {absent}{}", rattle_dir.display(), hint("")))
            } else if !compiler.is_file() {
                let bootstrap = "; run `scripts/setup-toolchain.sh --only rattle`";
                Err(anyhow!("{} is missing{}", compiler.display(), hint(bootstrap)))
            } else {
                Ok(())
            },
            fix("scripts/setup-toolchain.sh --only rattle"),
        ),
        DoctorCheck::config(
            "rattle/setup.bazelrc is present",
            if module.join("setup.bazelrc").is_file() {
                Ok(())
            } else {
                Err(anyhow!("{} has no setup.bazelrc{}", module.display(), hint("")))
            },
            fix("scripts/setup-toolchain.sh --only bazelrc"),
        ),
        DoctorCheck::config(
            "rattle/COMPILER_HASH is a pin",
            match &install {
                Some(cmd) => pin.with_context(|| format!("re-run `{cmd}`")),
                None => pin,
            },
            fix("git checkout -- rattle/COMPILER_HASH"),
        ),
        DoctorCheck::tool(format!("solc is {}", solc::VERSION), solc_res, "scripts/setup-toolchain.sh --only solc"),
        DoctorCheck::tool(
            format!("anvil is {}", anvil::VERSION),
            anvil_res,
            "scripts/setup-toolchain.sh --only foundry",
        ),
        DoctorCheck::tool(
            format!("forge is {}", forge::VERSION),
            forge_res,
            "scripts/setup-toolchain.sh --only foundry",
        ),
        DoctorCheck::tool(format!("bazel is {bazel_version}"), bazel_res, "scripts/setup-toolchain.sh --only bazel"),
        DoctorCheck::tool(
            "Rattle's formatter lays out source",
            formatter_res,
            "scripts/setup-toolchain.sh --only rattle-format",
        ),
    ];

    let mut failed = 0usize;
    let mut first_category = Category::ToolchainConfig;
    let mut actions: Vec<String> = vec![];
    let mut failed_summary: Vec<String> = vec![];
    let mut check_json = vec![];

    for c in checks {
        match c.result {
            Ok(()) => {
                if format == OutputFormat::Human {
                    println!("ok   {}", c.name);
                }
                check_json.push(json!({ "check": c.name, "ok": true }));
            }
            Err(e) => {
                let err_text = format!("{e:#}");
                let cat = diagnostics::classify_doctor_check(&err_text, c.is_tool);
                if failed == 0 {
                    first_category = cat;
                }
                failed += 1;
                if !actions.contains(&c.next_action) {
                    actions.push(c.next_action.clone());
                }
                failed_summary.push(format!("{}: {err_text}", c.name));
                if format == OutputFormat::Human {
                    println!("FAIL {}: {err_text} (fix: `{}`)", c.name, c.next_action);
                }
                check_json.push(json!({
                    "check": c.name,
                    "ok": false,
                    "category": cat.as_str(),
                    "error": err_text,
                    "next_action": c.next_action,
                }));
            }
        }
    }

    if failed > 0 {
        let diag = Diagnostic::new(
            first_category,
            Stage::Doctor,
            format!("{failed} toolchain check(s) failed"),
            format!("Run `{}` then re-run `barchan doctor`.", actions.join(" && ")),
        )
        .with_cause(failed_summary.join("\n"))
        .with_details(Some(json!({ "module": module.display().to_string(), "checks": check_json })));
        return Err(CommandFailure::from_diag(diag, None));
    }

    Ok(CommandSuccess {
        verification_layer: VerificationLayer::none(),
        artifacts: None,
        result: json!({ "module": module.display().to_string(), "checks": check_json }),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn doctor_uses_prefix_reinstall_outside_git_and_git_recovery_inside_git() {
        let tmp = tempfile::tempdir().unwrap();

        let prefix = tmp.path().join("standalone-prefix");
        let prefix_mod = prefix.join("rattle");
        fs::create_dir_all(&prefix_mod).unwrap();
        fs::write(prefix_mod.join("MODULE.bazel"), "module(name = \"barchan\")\n").unwrap();

        let tools_prefix = Tools {
            solc: Some(PathBuf::from("/nonexistent/solc")),
            bazel: Some(PathBuf::from("/nonexistent/bazel")),
            anvil: Some(PathBuf::from("/nonexistent/anvil")),
            forge: Some(PathBuf::from("/nonexistent/forge")),
            formatter: FormatterArg { formatter: Some(PathBuf::from("/nonexistent/rattle-format")) },
            module: Some(prefix_mod),
            bazel_output_base: None,
        };
        let fail_prefix = run_doctor(&tools_prefix, OutputFormat::Json).err().expect("doctor should fail");
        let diag_prefix = diagnostics::classify_error(fail_prefix.stage, &fail_prefix.error);
        assert!(diag_prefix.cause.contains("setup-toolchain.sh --install"), "{}", diag_prefix.cause);
        assert!(!diag_prefix.cause.contains("git submodule"), "{}", diag_prefix.cause);
        assert!(!diag_prefix.next_action.contains("git checkout"), "{}", diag_prefix.next_action);

        let repo = tmp.path().join("git-repo");
        let repo_mod = repo.join("rattle");
        fs::create_dir_all(&repo_mod).unwrap();
        fs::write(repo.join(".git"), "gitdir: .git\n").unwrap();
        fs::write(repo_mod.join("MODULE.bazel"), "module(name = \"barchan\")\n").unwrap();

        let tools_repo = Tools { module: Some(repo_mod), ..tools_prefix };
        let fail_repo = run_doctor(&tools_repo, OutputFormat::Json).err().expect("doctor should fail");
        let diag_repo = diagnostics::classify_error(fail_repo.stage, &fail_repo.error);
        assert!(diag_repo.cause.contains("git submodule update --init"), "{}", diag_repo.cause);
        assert!(diag_repo.next_action.contains("git checkout -- rattle/COMPILER_HASH"), "{}", diag_repo.next_action);
    }

    #[test]
    fn an_early_guard_is_staged_only_for_an_unchanged_crate_of_the_same_package() {
        let tmp = tempfile::tempdir().unwrap();
        let module = tmp.path().join("rattle");
        let crate_dir = module.join("examples/counter");
        let out_root = tmp.path().join("out");
        fs::create_dir_all(&crate_dir).unwrap();
        fs::create_dir_all(out_root.join("counter")).unwrap();

        let pin_path = module.join("COMPILER_HASH");
        fs::write(&pin_path, "178810e5606b0129\n").unwrap();
        let pin = CompilerHash::read_pin(&pin_path).unwrap();

        let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/real-counter.txt");
        fs::copy(&fixture, out_root.join("counter/mir.txt")).unwrap();
        let source = |package: &str, sha: &str| {
            ["src/lib.rt", "proofs/Lib.antt"].map(|file| (format!("{package}/{file}"), sha.to_owned())).to_vec()
        };
        let write_manifest = |package: &str| {
            let inputs: serde_json::Map<String, Value> =
                source(package, "a").into_iter().map(|(name, sha)| (name, json!({ "sha256": sha }))).collect();
            fs::write(out_root.join("counter/build.json"), json!({ "inputs": inputs }).to_string()).unwrap();
        };

        let mk_ctx = |package: &str| BuildContext {
            krate: CrateDir { dir: crate_dir.clone(), module: module.clone(), package: package.into() },
            earlier_build: Some(out_root.join("counter")),
            source_dir: crate_dir.clone(),
            oracle_path: crate_dir.join("ORACLE"),
            out_root: out_root.clone(),
            remap_prefix: None,
            bazel: Bazel::new(module.clone(), PathBuf::from("bazel")),
            pin_path: pin_path.clone(),
            pin: pin.clone(),
            snapshot: source(package, "a"),
            wrapper: None,
            program: None,
            item_package: package.to_owned(),
            lock: File::create(tmp.path().join(".lock")).unwrap(),
            temp_output_base: None,
            timings: Timings::start(),
        };

        // The manifest matches, but the published MIR belongs to another package.
        write_manifest("gen/project/counter");
        assert!(stage_early_guard(&mk_ctx("gen/project/counter")).is_none());

        write_manifest("examples/counter");
        // An edit to the source or its proofs turns the reuse off.
        for file in 0..2 {
            let mut edited = mk_ctx("examples/counter");
            edited.snapshot[file].1 = "b".into();
            assert!(stage_early_guard(&edited).is_none());
        }
        let clean = BuildContext { earlier_build: None, ..mk_ctx("examples/counter") };
        assert!(stage_early_guard(&clean).is_none());
        assert!(!module.join("gen/counter_evm_guard").exists());

        assert!(stage_early_guard(&mk_ctx("examples/counter")).is_some());
        assert!(module.join("gen/counter_evm_guard/src/lib.rt").is_file());
    }
}
