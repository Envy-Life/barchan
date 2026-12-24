//! An author's own Foundry tests, run against the build of the current sources (RFC 0031).
//!
//! `barchan init` writes one editable test beside the contract. `run` deploys the published creation code to a
//! disposable loopback Anvil node, checks the installed runtime against `runtime.hex`, and runs `forge test` on a
//! fork of that node. Forge cannot see whether the build matches the sources, so the caller compares them before and
//! after `run`, and then asks `Passed` whether that build and the tests are still the ones that ran.

use std::env;
use std::ffi::OsString;
use std::fs;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, bail, ensure};
use serde_json::Value;

use crate::diagnostics::{Category, KnownFailure};
use crate::lang::publish;
use crate::test_files::TestFiles;
use crate::tools::{anvil, forge, solc};
use crate::{artifacts, wrapper};

/// Tells the tests the address of the deployment under test. The scaffolded test fails without it, so a bare
/// `forge test` cannot pass on an outdated build.
pub const ADDRESS_ENV: &str = "BARCHAN_ADDRESS";

/// A project with this file has client tests.
pub const FOUNDRY_TOML: &str = "foundry.toml";

/// The Foundry files of a new project.
pub(crate) const SCAFFOLD: [(&str, &str); 2] = [
    (FOUNDRY_TOML, include_str!("client/foundry.toml")),
    ("test/Increment.t.sol", include_str!("client/Increment.t.sol")),
];

/// The external programs that `run` needs.
pub struct Programs<'a> {
    pub anvil: &'a Path,
    pub forge: &'a Path,
    pub solc: &'a Path,
}

/// ABI-encoded constructor arguments.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arguments(Vec<u8>);

/// Reads `0x`-prefixed or bare hex.
pub fn parse_arguments(text: &str) -> Result<Arguments, hex::FromHexError> {
    hex::decode(text.strip_prefix("0x").unwrap_or(text)).map(Arguments)
}

/// The outcome of a run in which every test passed.
pub struct Passed {
    /// Where the contract was deployed on the disposable node.
    pub address: String,
    /// `<file>:<contract>::<test>` of each test, sorted.
    pub tests: Vec<String>,
    build: Build,
    files: TestFiles,
}

impl Passed {
    /// Fails if the artifact directory no longer holds the build that was tested, or if the tests are no longer those
    /// that ran.
    pub fn check_current(&self) -> Result<()> {
        match &self.build {
            Build::Crate(build) => build.check_current()?,
            Build::Program(build) => build.check_current()?,
        }
        self.files.check_unchanged()
    }
}

/// An intact build, as it was read before its deployment.
enum Build {
    Crate(Box<artifacts::Published>),
    Program(Box<publish::Published>),
}

impl Build {
    fn read(project_dir: &Path, artifact_dir: &Path) -> Result<Self> {
        Ok(if wrapper::is_program(project_dir)? {
            Build::Program(Box::new(publish::published(artifact_dir)?))
        } else {
            Build::Crate(Box::new(artifacts::published(artifact_dir)?))
        })
    }

    /// The creation and the runtime code.
    fn code(&self) -> (&[u8], &[u8]) {
        match self {
            Build::Crate(build) => (&build.creation, &build.runtime),
            Build::Program(build) => (&build.creation, &build.runtime),
        }
    }
}

fn did_not_run(why: &str, next_action: &str) -> KnownFailure {
    KnownFailure::new(Category::TestFailure, format!("client tests did not run: {why}"), next_action)
}

/// Deploys the build in `artifact_dir` with `arguments` and runs the tests of `project_dir` against the deployment.
/// Fails unless at least one test ran and all passed.
pub fn run(
    project_dir: &Path,
    artifact_dir: &Path,
    arguments: Option<&Arguments>,
    programs: &Programs<'_>,
) -> Result<Passed> {
    let config = project_dir.join(FOUNDRY_TOML);
    ensure!(
        config.is_file(),
        did_not_run(
            &format!("{} does not exist", config.display()),
            "Add a `foundry.toml` and tests in `test/`. `barchan init` in an empty directory writes a pair to copy.",
        )
    );
    forge::check_version(programs.forge)?;
    solc::check_version(programs.solc)?;

    let files = TestFiles::of_clients(project_dir)?;
    let build = Build::read(project_dir, artifact_dir)?;
    let (creation, runtime) = build.code();
    let mut creation = creation.to_vec();
    match (constructor_has_inputs(artifact_dir)?, arguments) {
        (true, None) => bail!(did_not_run(
            "the constructor takes arguments; give --constructor-args",
            "Run `barchan client-test --constructor-args HEX` with the ABI-encoded arguments, which `cast abi-encode` \
             prints.",
        )),
        (false, Some(_)) => bail!(did_not_run(
            "the constructor takes no arguments",
            "Run `barchan client-test` without --constructor-args.",
        )),
        (true, Some(Arguments(bytes))) => creation.extend(bytes),
        (false, None) => {}
    }
    let node = anvil::Node::start_without_tracing(programs.anvil)?;
    let (address, installed) = node.deploy(&creation)?;
    ensure!(
        installed == runtime,
        "the runtime deployed at {address} differs from {}",
        artifact_dir.join("runtime.hex").display()
    );

    let mut command = Command::new(programs.forge);
    remove_settings(&mut command, env::vars_os().map(|(name, _)| name));
    let out = command
        .args(["test", "--json", "--offline", "--fork-url", node.url(), "--use"])
        .arg(programs.solc)
        .env(ADDRESS_ENV, &address)
        .current_dir(project_dir)
        .output()
        .with_context(|| format!("could not run {}", programs.forge.display()))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    // Forge prints compiler errors instead of a report.
    let Some(report) = stdout.lines().rev().find_map(|l| serde_json::from_str::<Value>(l).ok()) else {
        bail!("client tests did not run: {}{}", stdout.trim(), String::from_utf8_lossy(&out.stderr).trim());
    };
    let tests = passed(&report)?;
    ensure!(out.status.success(), "client tests failed: forge ended with {}", out.status);
    Ok(Passed { address, tests, build, files })
}

/// Keeps the caller's own Foundry settings, among the variables `names`, from `forge`. They could leave tests out. The
/// project's files still can, and so can `~/.foundry/foundry.toml`, which Forge gives no way to ignore.
fn remove_settings(forge: &mut Command, names: impl IntoIterator<Item = OsString>) {
    for name in names {
        if ["FOUNDRY_", "DAPP_"].iter().any(|prefix| name.to_string_lossy().starts_with(prefix)) {
            forge.env_remove(name);
        }
    }
}

fn constructor_has_inputs(artifact_dir: &Path) -> Result<bool> {
    let path = artifact_dir.join("abi.json");
    let text = fs::read(&path).with_context(|| format!("could not read {}", path.display()))?;
    let abi: Vec<Value> = serde_json::from_slice(&text).with_context(|| path.display().to_string())?;
    Ok(abi.iter().any(|e| e["type"] == "constructor" && e["inputs"].as_array().is_some_and(|i| !i.is_empty())))
}

/// The names of the tests in Forge's JSON report, or an error with the reason of each that did not pass.
fn passed(report: &Value) -> Result<Vec<String>> {
    let suites = report.as_object().context("forge's report is not an object")?;
    let (mut passed, mut failed) = (vec![], vec![]);
    for (suite, result) in suites {
        let results = result["test_results"].as_object().with_context(|| format!("{suite} has no test results"))?;
        for (test, outcome) in results {
            let name = format!("{suite}::{test}");
            if outcome["status"] == "Success" {
                passed.push(name);
            } else {
                failed.push(format!("{name}: {}", outcome["reason"].as_str().unwrap_or("no reason given")));
            }
        }
    }
    failed.sort();
    if !failed.is_empty() {
        bail!("client tests failed: {} of {}\n{}", failed.len(), failed.len() + passed.len(), failed.join("\n"));
    }
    ensure!(!passed.is_empty(), "client tests failed: `forge test` found no tests");
    passed.sort();
    Ok(passed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn the_callers_foundry_settings_do_not_reach_forge() {
        let names = ["FOUNDRY_NO_MATCH_TEST", "DAPP_NO_MATCH_TEST", "FOUNDRY_PROFILE", "HOME", "MY_FOUNDRY_KEY"];
        let mut forge = Command::new("forge");
        remove_settings(&mut forge, names.map(OsString::from));
        let removed: Vec<_> = forge.get_envs().filter(|(_, value)| value.is_none()).map(|(name, _)| name).collect();
        assert_eq!(removed, ["DAPP_NO_MATCH_TEST", "FOUNDRY_NO_MATCH_TEST", "FOUNDRY_PROFILE"]);
    }

    #[test]
    fn only_a_report_with_passing_tests_alone_passes() {
        let suite = |results: Value| json!({ "test/A.t.sol:A": { "test_results": results } });
        let ok = suite(json!({ "test_b()": { "status": "Success" }, "test_a()": { "status": "Success" } }));
        assert_eq!(passed(&ok).unwrap(), ["test/A.t.sol:A::test_a()", "test/A.t.sol:A::test_b()"]);

        let bad = suite(json!({
            "test_a()": { "status": "Success" },
            "test_b()": { "status": "Failure", "reason": "increment(254) should revert" },
        }));
        let err = passed(&bad).unwrap_err().to_string();
        assert!(err.contains("1 of 2") && err.contains("test_b(): increment(254) should revert"), "{err}");

        // A skipped test says nothing, whatever the others say.
        let skipped = suite(json!({ "test_a()": { "status": "Success" }, "test_b()": { "status": "Skipped" } }));
        let err = passed(&skipped).unwrap_err().to_string();
        assert!(err.contains("1 of 2") && err.contains("test_b(): "), "{err}");

        for none in [json!({}), suite(json!({})), suite(json!({ "test_a()": { "status": "Skipped" } }))] {
            assert!(passed(&none).is_err(), "{none}");
        }
    }
}
