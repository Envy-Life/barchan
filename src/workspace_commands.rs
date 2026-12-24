//! `barchan workspace`: the lock, and the builds and tests of every member (RFC 0031).

use std::path::{Path, PathBuf};

use clap::{Args, Subcommand};
use serde_json::{Value, json};

use barchan::diagnostics::{OutputFormat, Stage, VerificationLayer, classify_error};
use barchan::project;
use barchan::tools::bazel::{self, Bazel};
use barchan::tools::solc;
use barchan::workspace::run::{self, Commands, Options, Outcome, Report, Step};
use barchan::workspace::{Workspace, lock};

use crate::{
    BuildOptions, CmdResult, CommandFailure, CommandSuccess, ProfileArg, ResultExt, Target, Tools, build_any,
    run_client_test, test_unchanged,
};

#[derive(Subcommand)]
pub(crate) enum WorkspaceCmd {
    /// Record every library file and tool version in barchan.lock. Nothing else changes the lock.
    Lock {
        #[command(flatten)]
        root: Root,
        /// Change nothing, and fail if the lock doesn't describe the workspace as it is.
        #[arg(long)]
        check: bool,
        /// Compiler `rattle/` Bazel module (auto-discovered when omitted).
        #[arg(long, env = "BARCHAN_MODULE")]
        module: Option<PathBuf>,
    },
    /// Build every member that changed since its last build here.
    Build(MembersArgs),
    /// Build every member that changed. Then run each crate's call matrix and every member's own Foundry tests.
    Test(MembersArgs),
}

#[derive(Args)]
pub(crate) struct Root {
    /// A directory of the workspace. Its nearest `barchan-workspace.json`, from there upwards, applies.
    #[arg(default_value = ".")]
    dir: PathBuf,
}

#[derive(Args)]
pub(crate) struct MembersArgs {
    #[command(flatten)]
    root: Root,
    #[command(flatten)]
    profile: ProfileArg,
    #[command(flatten)]
    tools: Tools,
    /// How many members to build and test at the same time. Each runs its own Bazel.
    #[arg(long, default_value_t = 1, value_parser = clap::value_parser!(u16).range(1..))]
    jobs: u16,
    /// Build every member again, from a new Bazel workspace.
    #[arg(long)]
    clean: bool,
}

impl WorkspaceCmd {
    pub(crate) fn module(&self) -> Option<PathBuf> {
        match self {
            WorkspaceCmd::Lock { module, .. } => module.clone(),
            WorkspaceCmd::Build(args) | WorkspaceCmd::Test(args) => args.tools.module.clone(),
        }
    }
}

pub(crate) fn run(cmd: WorkspaceCmd, format: OutputFormat) -> CmdResult {
    match cmd {
        WorkspaceCmd::Lock { root, check, module } => run_lock(&root, check, module.as_deref(), format),
        WorkspaceCmd::Build(args) => run_members(&args, false, format),
        WorkspaceCmd::Test(args) => run_members(&args, true, format),
    }
}

fn find(root: &Root) -> CmdResult<Workspace> {
    let dir = project::canonical_dir(&root.dir).at_stage(Stage::Config)?;
    Workspace::nearest(&dir).at_stage(Stage::Config)
}

fn run_lock(root: &Root, check: bool, module: Option<&Path>, format: OutputFormat) -> CmdResult {
    let workspace = find(root)?;
    let path = workspace.root.join(lock::FILE);
    let changes = if check {
        lock::require_all(&workspace, module).at_stage(Stage::Config)?;
        vec![]
    } else {
        lock::update(&workspace, module).at_stage(Stage::Config)?
    };
    if format == OutputFormat::Human {
        println!("lock:         {} ({})", path.display(), if changes.is_empty() { "current" } else { "updated" });
        for change in &changes {
            println!("  {change}");
        }
    }
    let changes: Vec<Value> = changes.iter().map(lock::Change::json).collect();
    Ok(success(json!({ "lock": path.display().to_string(), "changes": changes })))
}

fn success(result: Value) -> CommandSuccess {
    CommandSuccess { verification_layer: VerificationLayer::none(), artifacts: None, result }
}

struct Members<'a> {
    args: &'a MembersArgs,
}

impl Members<'_> {
    fn target(&self, dir: &Path) -> Target {
        Target { crate_dir: dir.to_path_buf(), out: None, profile: self.args.profile }
    }
}

fn step<T>(result: CmdResult<T>) -> Step {
    result.map(|_| ()).map_err(|fail| Box::new(classify_error(fail.stage, &fail.error)))
}

// Members run with the JSON format, which prints nothing here: each has one line in the workspace's own report.
impl Commands for Members<'_> {
    fn check_tools(&self, needs_rattle: bool) -> Step {
        let tools = &self.args.tools;
        step(solc::check_version(&tools.solc_path()).at_stage(Stage::Toolchain))?;
        if needs_rattle {
            let module = project::locate_module(tools.module.as_deref());
            let pinned = module.map(|module| Bazel::new(module, tools.bazel_path()).pinned_version());
            let checked = pinned.and_then(|version| bazel::check_version(&tools.bazel_path(), &version));
            step(checked.at_stage(Stage::Toolchain))?;
        }
        Ok(())
    }

    fn build(&self, dir: &Path) -> Step {
        let options = BuildOptions { clean: self.args.clean, no_cache: false };
        step(build_any(&self.target(dir), &self.args.tools, options, OutputFormat::Json))
    }

    fn test_matrix(&self, dir: &Path) -> Step {
        // It proves the crate again, from Bazel's cache.
        let options = BuildOptions { clean: false, no_cache: false };
        step(test_unchanged(&self.target(dir), &self.args.tools, options, None, OutputFormat::Json))
    }

    fn test_clients(&self, dir: &Path) -> Step {
        step(run_client_test(&self.target(dir), None, &self.args.tools, OutputFormat::Json))
    }
}

fn run_members(args: &MembersArgs, test: bool, format: OutputFormat) -> CmdResult {
    let workspace = find(&args.root)?;
    let options = Options {
        test,
        force: args.clean,
        jobs: args.jobs.into(),
        profile: args.profile.profile,
        module: args.tools.module.as_deref(),
    };
    let reports = run::run(&workspace, options, &Members { args }).at_stage(Stage::Config)?;
    if format == OutputFormat::Human {
        for report in &reports {
            println!("{report}");
        }
        let count = |outcome| reports.iter().filter(|r| r.build.outcome == outcome).count();
        let tested = |r: &&Report| [&r.matrix, &r.client_tests].iter().any(|part| part.outcome == Outcome::Passed);
        println!(
            "{} members: {} built, {} reused, {} tested, {} failed",
            reports.len(),
            count(Outcome::Built),
            count(Outcome::Reused),
            reports.iter().filter(tested).count(),
            reports.iter().filter(|r| r.failure.is_some()).count()
        );
    }
    let result = json!({
        "workspace": workspace.root.display().to_string(),
        "members": reports.iter().map(Report::json).collect::<Vec<_>>(),
    });
    let failed: Vec<&str> = reports.iter().filter(|r| r.failure.is_some()).map(|r| r.path.as_str()).collect();
    let Some(first) = reports.iter().find_map(|r| r.failure.clone()) else { return Ok(success(result)) };
    // The exit code is the first failure's. `details` has every member's.
    let cause = format!("{} failed; {}: {}", failed.join(", "), failed[0], first.cause);
    Err(CommandFailure::from_diag(first.with_cause(cause).with_details(Some(result)), None))
}
