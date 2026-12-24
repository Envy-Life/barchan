//! Builds the members of a workspace whose builds aren't current, and tests them all (RFC 0031).
//!
//! Members don't depend on each other: each stages and proves its own copy of a library, and Bazel's shared cache
//! keeps the second proof cheap. This module decides what to run and why. The caller supplies the build and the tests,
//! which are the ones that `barchan build` and `test` run.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, PoisonError};
use std::thread;
use std::time::Instant;

use anyhow::{Result, bail};
use serde_json::{Value, json};

use super::receipt::{self, Digests, Receipt, changed};
use super::{Workspace, lock};
use crate::artifacts;
use crate::client::FOUNDRY_TOML;
use crate::diagnostics::{Category, Diagnostic, KnownFailure, Stage, classify_error};
use crate::inputs;
use crate::lang::publish;
use crate::project::{self, Freshness, TargetArtifacts};
use crate::tools::solc::Profile;
use crate::wrapper;

const ALWAYS_RUN: &str = "always run";

/// Success, or the failure of one member.
pub type Step = std::result::Result<(), Box<Diagnostic>>;

/// The checked build and the tests of one member.
pub trait Commands: Sync {
    /// Fails if a tool that builds a member isn't the pinned version, so that a reused build needs the same tools as a
    /// new one. `needs_rattle` says whether Rattle proves something for the member.
    fn check_tools(&self, needs_rattle: bool) -> Step;
    /// Proves the member in `dir` and publishes its artifacts.
    fn build(&self, dir: &Path) -> Step;
    /// Runs `barchan test`'s call matrix on the crate in `dir`.
    fn test_matrix(&self, dir: &Path) -> Step;
    /// Runs the member's own Foundry tests on the artifacts that `build` published.
    fn test_clients(&self, dir: &Path) -> Step;
}

/// What to do with each member.
#[derive(Debug, Clone, Copy)]
pub struct Options<'a> {
    /// Test the members after building them.
    pub test: bool,
    /// Repeat every build, whether or not it is current.
    pub force: bool,
    /// How many members may run at the same time.
    pub jobs: usize,
    pub profile: Profile,
    /// The Rattle module that the builds use, if the command names one.
    pub module: Option<&'a Path>,
}

/// What happened to a member's build or to one kind of its tests. Only a build can be `Built` or `Reused`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    Built,
    Passed,
    /// Everything that the build depends on is as it was when it was made.
    Reused,
    Failed,
    /// There was nothing to do, or something before it failed.
    None,
}

impl Outcome {
    /// The spelling in reports.
    pub fn as_str(self) -> &'static str {
        match self {
            Outcome::Built => "built",
            Outcome::Passed => "passed",
            Outcome::Reused => "reused",
            Outcome::Failed => "failed",
            Outcome::None => "none",
        }
    }
}

/// An outcome and why it was so. The reason is empty for what wasn't reached.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Part {
    pub outcome: Outcome,
    pub reason: String,
}

impl Part {
    fn new(outcome: Outcome, reason: impl Into<String>) -> Part {
        Part { outcome, reason: reason.into() }
    }

    /// Does `step`, for this `reason`.
    fn run(&mut self, reason: impl Into<String>, passed: Outcome, step: impl FnOnce() -> Step) -> Step {
        *self = Part::new(Outcome::Failed, reason);
        step()?;
        self.outcome = passed;
        Ok(())
    }
}

/// The result for one member.
#[derive(Debug, Clone)]
pub struct Report {
    /// The member's directory relative to the workspace root.
    pub path: String,
    /// The artifact directory, once the manifest was read.
    pub artifact_dir: Option<PathBuf>,
    pub build: Part,
    /// `barchan test`'s call matrix, for a crate.
    pub matrix: Part,
    /// The member's own Foundry tests.
    pub client_tests: Part,
    pub elapsed_ms: u64,
    pub failure: Option<Diagnostic>,
}

impl Report {
    /// This report as a JSON object.
    pub fn json(&self) -> Value {
        json!({
            "path": self.path,
            "dir": self.artifact_dir.as_ref().map(|dir| dir.display().to_string()),
            "build": self.build.outcome.as_str(),
            "build_reason": self.build.reason,
            "matrix": self.matrix.outcome.as_str(),
            "matrix_reason": self.matrix.reason,
            "client_tests": self.client_tests.outcome.as_str(),
            "client_tests_reason": self.client_tests.reason,
            "elapsed_ms": self.elapsed_ms,
            "failure": self.failure.as_ref().map(Diagnostic::json),
        })
    }
}

impl std::fmt::Display for Report {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {} ({})", self.path, self.build.outcome.as_str(), self.build.reason)?;
        for (name, part) in [("call matrix", &self.matrix), ("client tests", &self.client_tests)] {
            if !part.reason.is_empty() {
                write!(f, ", {name} {} ({})", part.outcome.as_str(), part.reason)?;
            }
        }
        Ok(())
    }
}

/// Builds, and tests if asked to, every member of `workspace`, and reports on each in the workspace file's order.
/// Fails before the first build unless the lock describes the workspace as it is.
pub fn run(workspace: &Workspace, options: Options<'_>, commands: &dyn Commands) -> Result<Vec<Report>> {
    lock::require_all(workspace, options.module)?;
    let tools = receipt::tools(options.module)?;

    let count = workspace.members.len();
    let next = AtomicUsize::new(0);
    let reports: Mutex<BTreeMap<usize, Report>> = Mutex::new(BTreeMap::new());
    thread::scope(|scope| {
        for _ in 0..options.jobs.clamp(1, count) {
            scope.spawn(|| {
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some(path) = workspace.members.get(i) else { break };
                    let report = run_member(&workspace.root, path, &tools, options, commands);
                    reports.lock().unwrap_or_else(PoisonError::into_inner).insert(i, report);
                }
            });
        }
    });
    Ok(reports.into_inner().unwrap_or_else(PoisonError::into_inner).into_values().collect())
}

fn run_member(root: &Path, path: &str, tools: &Digests, options: Options<'_>, commands: &dyn Commands) -> Report {
    let started = Instant::now();
    let nothing = Part::new(Outcome::None, "");
    let mut report = Report {
        path: path.to_owned(),
        artifact_dir: None,
        build: nothing.clone(),
        matrix: nothing.clone(),
        client_tests: nothing,
        elapsed_ms: 0,
        failure: None,
    };
    let result = build_and_test(&root.join(path), tools, options, commands, &mut report);
    report.failure = result.err().map(|failure| *failure);
    report.elapsed_ms = started.elapsed().as_millis() as u64;
    report
}

fn build_and_test(
    dir: &Path,
    tools: &Digests,
    options: Options<'_>,
    commands: &dyn Commands,
    report: &mut Report,
) -> Step {
    let internal = |e: anyhow::Error| Box::new(classify_error(Stage::Status, &e));
    let is_crate = !wrapper::is_program(dir).map_err(internal)?;
    let needs_rattle = is_crate || inputs::program_files(dir).map_err(internal)?.has_items;
    report.build.run("the tools are not the pinned ones", Outcome::None, || commands.check_tools(needs_rattle))?;

    report.build = Part::new(Outcome::Failed, "its last build can't be read");
    let mut found = LastBuild::find(dir, options.profile).map_err(internal)?;
    report.artifact_dir = Some(found.artifact_dir.clone());
    let stale = if options.force { Some("--clean".to_owned()) } else { found.why_build(dir, tools, options.profile) };
    if let Some(reason) = stale {
        report.build.run(reason, Outcome::Built, || commands.build(dir))?;
        // The build read the manifest again, which decides where it published.
        found = LastBuild::find(dir, options.profile).map_err(internal)?;
        report.artifact_dir = Some(found.artifact_dir.clone());
        let build = found.sha256.clone().map_err(|why| changed_meanwhile(&report.path, &why))?;
        Receipt::new(build, tools.clone()).write(dir, options.profile).map_err(internal)?;
    } else {
        // `run` compared the lock before the first member. The libraries may have changed since.
        let locked = || lock::require_build(dir, options.module, &found.artifact_dir).map_err(internal);
        report.build.run("the lock refuses its last build", Outcome::Reused, locked)?;
        report.build.reason = "sources, tools and artifacts are unchanged".to_owned();
    }
    if !options.test {
        return Ok(());
    }

    // No result of a test is reused: tests also depend on Anvil, Forge, and files and settings outside the member.
    if is_crate {
        report.matrix.run(ALWAYS_RUN, Outcome::Passed, || commands.test_matrix(dir))?;
    } else {
        report.matrix = Part::new(Outcome::None, "a program has none");
    }
    if wrapper::present_named(dir, FOUNDRY_TOML).map_err(internal)? {
        report.client_tests.run(ALWAYS_RUN, Outcome::Passed, || commands.test_clients(dir))?;
    } else {
        report.client_tests = Part::new(Outcome::None, format!("no {FOUNDRY_TOML}"));
    }
    // Each step reads the manifest and the sources itself. They were all about one build if it is still the last one.
    let after = LastBuild::find(dir, options.profile).map_err(internal)?;
    if after == found {
        return Ok(());
    }
    let why = after.sha256.err().unwrap_or_else(|| "another build was published".to_owned());
    Err(changed_meanwhile(&report.path, &why))
}

/// What a member's artifact directory holds.
#[derive(PartialEq, Eq)]
struct LastBuild {
    artifact_dir: PathBuf,
    /// The digest of `build.json`, if the build is intact, checked, and of the sources as they are. Otherwise why it
    /// isn't.
    sha256: std::result::Result<String, String>,
}

impl LastBuild {
    /// Fails if the artifact directory of the member in `dir` may also be another member's.
    fn find(dir: &Path, profile: Profile) -> Result<LastBuild> {
        let TargetArtifacts { artifact_dir, status, .. } = project::inspect_target(dir, None, Some(profile), false)?;
        // The manifest can't name a directory outside the member, so only a link leads to one.
        if let Some(link) = artifact_dir.ancestors().take_while(|path| *path != dir).find(|path| path.is_symlink()) {
            bail!(KnownFailure::config(
                format!(
                    "{} is a link, and members that share an output directory replace each other's builds",
                    link.display()
                ),
                "Replace the link with a directory, or change `out` in the member's barchan.json.",
            ));
        }
        let sha256 = match (status.status, status.proof_status.as_deref()) {
            (Freshness::Current, Some(artifacts::PROVED | publish::UNPROVED)) => {
                Ok(inputs::digest(&artifact_dir.join("build.json"))?)
            }
            (Freshness::Current, _) => Err("its proof was not checked".to_owned()),
            (Freshness::Stale, _) => Err(format!("changed: {}", status.changed_inputs.join(", "))),
            (Freshness::Absent, _) => Err("no earlier build here".to_owned()),
        };
        Ok(LastBuild { artifact_dir, sha256 })
    }

    /// Why the member in `dir` has to be built, or `None` if this build is current.
    fn why_build(&self, dir: &Path, tools: &Digests, profile: Profile) -> Option<String> {
        let build = match &self.sha256 {
            Ok(build) => build,
            Err(why) => return Some(why.clone()),
        };
        let Some(earlier) = Receipt::read(dir, profile).filter(|earlier| earlier.build == *build) else {
            return Some("no record of the tools that made this build".to_owned());
        };
        let tools = changed(&earlier.tools, tools);
        (!tools.is_empty()).then(|| format!("changed tools: {}", tools.join(", ")))
    }
}

fn changed_meanwhile(member: &str, why: &str) -> Box<Diagnostic> {
    let problem = format!("{member} changed during the run ({why})");
    Box::new(Diagnostic::new(Category::StaleArtifacts, Stage::Status, problem, "Run the command again."))
}
