//! RFC 0020: equivalent-work gas benchmark comparing the Rattle pool and tokens against Solidity references on
//! fresh Anvil deployments.
//!
//! Two comparisons run on the same multi-contract `SCENARIOS` script (`suite`) under pinned `solc` (`0.8.30`,
//! `cancun`) and Anvil (`1.5.1`), with one solc profile (RFC 0025) for every contract on both sides: by default
//! `optimizer: false`, and under `Profile::Optimized` the Solidity references get the same optimizer settings
//! as the Rattle artifacts:
//!
//! 1. `pool_over_rattle_tokens`: Rattle `pool` vs Solidity `ReferencePool` over the same Rattle tokens
//!    (`token` and `token_alt`).
//! 2. `full_deployment`: Rattle `(pool, token, token_alt)` vs Solidity `(ReferencePool, ReferenceToken,
//!    ReferenceToken)`.
//!
//! Every side runs through `evmtest::run_deployments` against the independent `oracle::world::World` model.
//! Any model disagreement — such as a fee-free pool paying 909 Y instead of 906 Y — fails the run and refuses
//! to publish a comparison. Before building the comparison tables, `compare_records` explicitly checks that
//! chain metadata, deployed contract addresses, constructor argument byte strings, call targets, calldata,
//! return data and emitted logs matched between the two sides.

mod report;
mod suite;

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context, Result, anyhow, bail, ensure};
use serde_json::Value;

use crate::artifacts;
use crate::evmtest::{self, ArtifactSet, DEPLOYMENTS_SCHEMA};
use crate::oracle::Oracle;
use crate::scenarios::Deployments;
use crate::tools::anvil;
use crate::tools::solc::{self, Profile};

pub use suite::{MeasuredStep, Suite, suite};

/// The schema of the structured JSON report written by `rattle-evm benchmark`.
pub const BENCHMARK_SCHEMA: &str = "rattle-evm.benchmark/1";

/// Independent RFC 0018 oracle for the pool and `ReferencePool.sol`.
pub const POOL_ORACLE: &str = "pool tokenX 0 tokenY 1 reserveX 2 reserveY 3 totalShares 4 shares 5";
/// Independent RFC 0007 oracle for `token` and `ReferenceToken.sol`.
pub const TOKEN_ORACLE: &str = "token supply 0 balances 1 allowances 2";
/// Independent RFC 0007 oracle for `token_alt`.
pub const TOKEN_ALT_ORACLE: &str = "token supply 7 balances 3 allowances 5";

const SET_POOL: &str = "pool";
const SET_TOKEN: &str = "token";
const SET_TOKEN_ALT: &str = "token_alt";

const DEPLOY_TOKEN_X: &str = "deploy_token_x";
const DEPLOY_TOKEN_Y: &str = "deploy_token_y";
const DEPLOY_POOL: &str = "deploy_pool";

/// Inputs for running the RFC 0020 benchmark suite.
pub struct Config<'a> {
    /// Published artifact directory for the Rattle `pool` contract.
    pub pool: &'a Path,
    /// Published artifact directory for the Rattle `token` contract (`X`).
    pub token: &'a Path,
    /// Published artifact directory for the alternate-layout Rattle `token_alt` contract (`Y`).
    pub token_alt: &'a Path,
    /// Path to `ReferencePool.sol`.
    pub reference_pool: &'a Path,
    /// Path to `ReferenceToken.sol`.
    pub reference_token: &'a Path,
    /// Path to the pinned `solc` binary.
    pub solc: &'a Path,
    /// Path to the pinned `anvil` binary.
    pub anvil: &'a Path,
    /// The solc profile every Rattle artifact must record and the Solidity references are compiled with.
    pub profile: Profile,
}

/// Operation grouping for the RFC 0020 benchmark tables.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Category {
    Deployment,
    Swaps,
    Reverts,
    Transfers,
    Deposits,
    Withdrawals,
}

impl Category {
    /// All categories in report presentation order.
    pub const ALL: [Category; 6] = [
        Category::Deployment,
        Category::Swaps,
        Category::Reverts,
        Category::Transfers,
        Category::Deposits,
        Category::Withdrawals,
    ];

    /// Machine-readable JSON spelling.
    pub fn as_str(self) -> &'static str {
        match self {
            Category::Deployment => "deployment",
            Category::Swaps => "swaps",
            Category::Reverts => "reverts",
            Category::Transfers => "transfers",
            Category::Deposits => "deposits",
            Category::Withdrawals => "withdrawals",
        }
    }

    /// Human-readable table label.
    pub fn title(self) -> &'static str {
        match self {
            Category::Deployment => "Deployment",
            Category::Swaps => "Swaps",
            Category::Reverts => "Reverts",
            Category::Transfers => "Transfers",
            Category::Deposits => "Deposits",
            Category::Withdrawals => "Withdrawals",
        }
    }
}

/// Bytecode size, digests and deployment gas for one measured contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContractMetrics {
    /// Contract name (`pool`, `token`, `token_alt`, `ReferencePool`, `ReferenceToken`).
    pub name: String,
    /// Implementation kind (`rattle` or `solidity`).
    pub language: String,
    /// Deployed contract address from Case 1 (identical across both compared sides).
    pub address: String,
    /// Creation bytecode length in bytes.
    pub creation_bytes: usize,
    /// Deployed runtime bytecode length in bytes.
    pub runtime_bytes: usize,
    /// SHA-256 hex digest of creation bytecode.
    pub creation_sha256: String,
    /// SHA-256 hex digest of runtime bytecode.
    pub runtime_sha256: String,
    /// Receipt `gasUsed` of the deployment transaction.
    pub deploy_gas: u64,
}

/// Receipt `gasUsed` comparison for one benchmarked operation.
#[derive(Debug, Clone, PartialEq)]
pub struct StepComparison {
    /// Stable identifier from `MeasuredStep::id`.
    pub id: String,
    /// Human-readable label from `MeasuredStep::label`.
    pub label: String,
    /// Operation category.
    pub category: Category,
    /// Zero-based index into `Deployments::steps`.
    pub step_index: usize,
    /// One-based line number in the benchmark scenario script.
    pub line: usize,
    /// Scenario step text.
    pub text: String,
    /// Expected transaction status (`true` = success, `false` = revert).
    pub expected_success: bool,
    /// Receipt `gasUsed` on the Rattle side.
    pub rattle_gas: u64,
    /// Receipt `gasUsed` on the Solidity side.
    pub solidity_gas: u64,
    /// Signed gas difference (`rattle_gas - solidity_gas`).
    pub delta: i64,
    /// Ratio `rattle_gas / solidity_gas`, rounded to four decimal places.
    pub ratio: f64,
}

/// Verification summary proving both sides ran equivalent work against the independent model.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EquivalenceProof {
    /// Total scenario transactions compared across both sides.
    pub steps_compared: usize,
    /// Every deployed contract address and call target matched byte-for-byte.
    pub addresses_matched: bool,
    /// Every constructor argument byte string and call calldata matched byte-for-byte.
    pub calldata_matched: bool,
    /// Every receipt status, return/revert data and log list matched byte-for-byte.
    pub outcomes_matched: bool,
    /// Independent-model checks passed on the Rattle side.
    pub rattle_checks_passed: usize,
    /// Independent-model checks passed on the Solidity side.
    pub solidity_checks_passed: usize,
    /// Total independent-model failures across both sides (must be 0 to publish).
    pub model_failures: usize,
}

impl EquivalenceProof {
    fn verified(steps_compared: usize, rattle_checks_passed: usize, solidity_checks_passed: usize) -> Self {
        Self {
            steps_compared,
            addresses_matched: true,
            calldata_matched: true,
            outcomes_matched: true,
            rattle_checks_passed,
            solidity_checks_passed,
            model_failures: 0,
        }
    }
}

/// One side-by-side gas comparison (`pool_over_rattle_tokens` or `full_deployment`).
#[derive(Debug, Clone, PartialEq)]
pub struct Comparison {
    /// Comparison key.
    pub name: String,
    /// Human-readable description of the two sides compared.
    pub description: String,
    /// Proof that addresses, calldata, outcomes and model checks all matched.
    pub equivalence: EquivalenceProof,
    /// Per-operation gas measurements.
    pub operations: Vec<StepComparison>,
}

/// Complete RFC 0020 benchmark output covering both comparisons and per-contract bytecode metrics.
#[derive(Debug, Clone, PartialEq)]
pub struct BenchmarkReport {
    /// Schema version (`BENCHMARK_SCHEMA`).
    pub schema: String,
    /// Pinned `solc` version used for both Yul and Solidity compilation.
    pub solc_version: String,
    /// EVM hardfork target (`cancun`).
    pub evm_version: String,
    /// The solc profile of every compared contract, which fixes the optimizer settings.
    pub profile: Profile,
    /// Pinned Anvil version.
    pub anvil_version: String,
    /// Anvil chain id observed during the runs.
    pub chain_id: u64,
    /// Bytecode sizes, digests and deployment gas per contract.
    pub contracts: Vec<ContractMetrics>,
    /// Comparison 1: Rattle `pool` vs Solidity `ReferencePool` over the same Rattle tokens.
    pub pool_over_rattle_tokens: Comparison,
    /// Comparison 2: full Rattle deployment vs full Solidity deployment.
    pub full_deployment: Comparison,
}

/// Runs both RFC 0020 benchmark comparisons on fresh Anvil deployments, checks every side against the
/// independent `oracle::world::World` model, verifies address and calldata equivalence, and returns the
/// structured report. Refuses to return a report if any model check or equivalence check fails.
pub fn run(cfg: &Config<'_>) -> Result<BenchmarkReport> {
    solc::check_version(cfg.solc)?;
    anvil::check_version(cfg.anvil)?;
    check_published_settings(&[cfg.pool, cfg.token, cfg.token_alt], cfg.profile)?;

    // "Match optimizer settings for any Solidity comparison" (RFC 0025): the references get the Rattle profile.
    let reference = |path: &Path, oracle_spec: &str| -> Result<ArtifactSet> {
        let oracle = Oracle::parse(oracle_spec).expect("built-in benchmark oracle is valid");
        let compiled = solc::compile_solidity(cfg.solc, path, cfg.profile)
            .with_context(|| format!("could not compile {}", path.display()))?;
        ArtifactSet::bytecode(compiled.creation, compiled.runtime, &oracle, cfg.profile)
    };
    let (rattle_pool, rattle_token, rattle_token_alt, sol_pool, sol_token) =
        std::thread::scope(|scope| -> Result<_> {
            let pool = scope.spawn(|| load_rattle_set(cfg, cfg.pool, SET_POOL, POOL_ORACLE));
            let token = scope.spawn(|| load_rattle_set(cfg, cfg.token, SET_TOKEN, TOKEN_ORACLE));
            let token_alt = scope.spawn(|| load_rattle_set(cfg, cfg.token_alt, SET_TOKEN_ALT, TOKEN_ALT_ORACLE));
            let sol_pool = scope.spawn(|| reference(cfg.reference_pool, POOL_ORACLE));
            let sol_token = scope.spawn(|| reference(cfg.reference_token, TOKEN_ORACLE));
            Ok((join(pool)?, join(token)?, join(token_alt)?, join(sol_pool)?, join(sol_token)?))
        })?;

    let s = suite();

    // Run all three fresh Anvil comparisons concurrently, unwrapping results in fixed order.
    let rattle_sets = deployment_sets(rattle_pool, rattle_token.clone(), rattle_token_alt.clone());
    let mixed_sets = deployment_sets(sol_pool.clone(), rattle_token, rattle_token_alt);
    let sol_full_sets = deployment_sets(sol_pool, sol_token.clone(), sol_token);
    let ((rattle_passed, rattle_record), (mixed_passed, mixed_record), (sol_full_passed, sol_full_record)) =
        std::thread::scope(|scope| -> Result<_> {
            let rattle =
                scope.spawn(|| run_side("rattle (pool + token + token_alt)", &rattle_sets, cfg.anvil, &s.deployments));
            let mixed = scope.spawn(|| {
                run_side("solidity (ReferencePool over Rattle tokens)", &mixed_sets, cfg.anvil, &s.deployments)
            });
            let sol_full = scope.spawn(|| {
                run_side("solidity (ReferencePool + ReferenceToken)", &sol_full_sets, cfg.anvil, &s.deployments)
            });
            Ok((join(rattle)?, join(mixed)?, join(sol_full)?))
        })?;

    let pool_over_rattle_tokens = compare_records(
        "pool_over_rattle_tokens",
        "Rattle pool vs Solidity ReferencePool over the same Rattle tokens (token and token_alt)",
        &s.measured,
        rattle_passed,
        &rattle_record,
        mixed_passed,
        &mixed_record,
    )?;
    let full_deployment = compare_records(
        "full_deployment",
        "Full Rattle deployment (pool, token, token_alt) vs full Solidity deployment (ReferencePool, ReferenceToken)",
        &s.measured,
        rattle_passed,
        &rattle_record,
        sol_full_passed,
        &sol_full_record,
    )?;

    let chain_id = req_u64(&rattle_record["chain"], "id", "rattle record chain")?;
    let contract_specs = [
        ("pool", "rattle", &rattle_record, SET_POOL, DEPLOY_POOL),
        ("token", "rattle", &rattle_record, SET_TOKEN, DEPLOY_TOKEN_X),
        ("token_alt", "rattle", &rattle_record, SET_TOKEN_ALT, DEPLOY_TOKEN_Y),
        ("ReferencePool", "solidity", &sol_full_record, SET_POOL, DEPLOY_POOL),
        ("ReferenceToken", "solidity", &sol_full_record, SET_TOKEN, DEPLOY_TOKEN_X),
    ];
    let contracts = contract_specs
        .into_iter()
        .map(|(name, lang, rec, set_key, deploy_id)| contract_metrics(name, lang, rec, set_key, &s.measured, deploy_id))
        .collect::<Result<Vec<_>>>()?;

    Ok(BenchmarkReport {
        schema: BENCHMARK_SCHEMA.to_owned(),
        solc_version: solc::VERSION.to_owned(),
        evm_version: solc::EVM_VERSION.to_owned(),
        profile: cfg.profile,
        anvil_version: anvil::VERSION.to_owned(),
        chain_id,
        contracts,
        pool_over_rattle_tokens,
        full_deployment,
    })
}

/// Checks that two `rattle-evm.deployments/1` records ran identical chain metadata, addresses, constructor
/// arguments, calldata, statuses, outputs and logs on every step, and builds the per-operation gas comparison.
pub fn compare_records(
    name: &str,
    description: &str,
    measured: &[MeasuredStep],
    rattle_passed: usize,
    rattle_record: &Value,
    solidity_passed: usize,
    solidity_record: &Value,
) -> Result<Comparison> {
    ensure!(
        rattle_record["schema"] == DEPLOYMENTS_SCHEMA && solidity_record["schema"] == DEPLOYMENTS_SCHEMA,
        "{name}: expected {DEPLOYMENTS_SCHEMA} records"
    );
    ensure!(
        rattle_record["chain"].is_object() && rattle_record["chain"] == solidity_record["chain"],
        "{name}: chain metadata differs or is missing (rattle {}, solidity {})",
        rattle_record["chain"],
        solidity_record["chain"]
    );
    let r_profile = record_profile(rattle_record, name, "rattle")?;
    let s_profile = record_profile(solidity_record, name, "solidity")?;
    ensure!(
        r_profile == s_profile,
        "{name}: profile mismatch between records (rattle {}, solidity {})",
        r_profile.unwrap_or("default"),
        s_profile.unwrap_or("default")
    );
    ensure!(
        rattle_passed > 0 && solidity_passed > 0,
        "{name}: expected positive model check counts (rattle {rattle_passed}, solidity {solidity_passed})"
    );
    let r_steps = rattle_record["steps"].as_array().with_context(|| format!("{name}: rattle record has no steps"))?;
    let s_steps =
        solidity_record["steps"].as_array().with_context(|| format!("{name}: solidity record has no steps"))?;
    ensure!(!r_steps.is_empty(), "{name}: benchmark records contain no steps");
    ensure!(
        r_steps.len() == s_steps.len(),
        "{name}: step count mismatch (rattle {}, solidity {})",
        r_steps.len(),
        s_steps.len()
    );

    for (i, (r, s)) in r_steps.iter().zip(s_steps).enumerate() {
        check_step_equivalent(name, i, r, s)?;
    }

    let operations = measured.iter().map(|m| measure_step(name, m, r_steps, s_steps)).collect::<Result<Vec<_>>>()?;

    Ok(Comparison {
        name: name.to_owned(),
        description: description.to_owned(),
        equivalence: EquivalenceProof::verified(r_steps.len(), rattle_passed, solidity_passed),
        operations,
    })
}

/// The single `profile` recorded across every set of `record["sets"]`: `None` when absent on every set
/// (default), or `Some(name)` when every set records that string. Rejects missing `sets`, non-string values
/// or mixed profiles within a record.
fn record_profile<'a>(record: &'a Value, name: &str, side: &str) -> Result<Option<&'a str>> {
    let sets = record["sets"].as_object().with_context(|| format!("{name}: {side} record has no sets"))?;
    let mut seen: Option<Option<&'a str>> = None;
    for (set_name, entry) in sets {
        let profile = match entry.get("profile") {
            None => None,
            Some(Value::String(s)) => Some(s.as_str()),
            Some(other) => bail!("{name}: {side} set `{set_name}` has non-string `profile` {other}"),
        };
        if let Some(prev) = seen {
            ensure!(
                prev == profile,
                "{name}: {side} record mixes profiles across sets ({} vs {})",
                prev.unwrap_or("default"),
                profile.unwrap_or("default")
            );
        } else {
            seen = Some(profile);
        }
    }
    Ok(seen.flatten())
}

fn join<T>(handle: std::thread::ScopedJoinHandle<'_, Result<T>>) -> Result<T> {
    handle.join().unwrap_or_else(|e| std::panic::resume_unwind(e))
}

/// Loads the Rattle set `label` from `dir` under the benchmark's profile. Before any node starts, its published
/// Yul must recompile to exactly its bytecode under that profile, so the benchmark never trusts `evm` alone.
fn load_rattle_set(cfg: &Config<'_>, dir: &Path, label: &str, oracle_spec: &str) -> Result<ArtifactSet> {
    let oracle = Oracle::parse(oracle_spec).expect("built-in benchmark oracle is valid");
    let p = artifacts::published(dir)
        .with_context(|| format!("could not load Rattle {label} artifacts from {}", dir.display()))?;
    p.check_reproduced(dir, cfg.solc)?;
    ArtifactSet::from_published(dir, p, &oracle, cfg.profile)
        .with_context(|| format!("could not load Rattle {label} artifacts from {}", dir.display()))
}

fn deployment_sets(pool: ArtifactSet, token: ArtifactSet, token_alt: ArtifactSet) -> BTreeMap<String, ArtifactSet> {
    BTreeMap::from([(SET_POOL.to_owned(), pool), (SET_TOKEN.to_owned(), token), (SET_TOKEN_ALT.to_owned(), token_alt)])
}

/// Checks that every published Rattle artifact directory in `dirs` was built with the pinned compiler and the
/// benchmark's `profile`, so every contract on both sides uses matching `solc`, `evmVersion` and optimizer
/// settings. Since each directory must record `profile`, a mixed set is rejected.
fn check_published_settings(dirs: &[&Path], profile: Profile) -> Result<()> {
    dirs.iter().try_for_each(|dir| check_built_with(dir, profile))
}

fn check_built_with(dir: &Path, profile: Profile) -> Result<()> {
    let manifest = artifacts::read_verified(dir)?;
    ensure!(
        manifest["tools"]["solc"] == solc::VERSION,
        "{}: built with solc {}, benchmark requires {}",
        dir.display(),
        manifest["tools"]["solc"],
        solc::VERSION
    );
    let built = artifacts::profile_of(&manifest).with_context(|| dir.join("build.json").display().to_string())?;
    artifacts::require_profile(dir, built, profile)
}

/// Runs `deployments` on a fresh Anvil node against `oracle::world::World` and refuses to continue on any
/// model failure.
fn run_side(
    label: &str,
    sets: &BTreeMap<String, ArtifactSet>,
    anvil: &Path,
    deployments: &Deployments,
) -> Result<(usize, Value)> {
    let (report, record) = evmtest::run_deployments(sets, anvil, deployments)
        .with_context(|| format!("benchmark run failed for {label}"))?;
    if !report.failed.is_empty() {
        let preview = report.failed.iter().take(10).cloned().collect::<Vec<_>>().join("\n  ");
        bail!(
            "benchmark model verification failed for {label} ({} failed, {} passed); refusing to publish comparison:\n  {preview}",
            report.failed.len(),
            report.passed.len()
        );
    }
    Ok((report.passed.len(), record))
}

fn check_step_equivalent(name: &str, i: usize, r: &Value, s: &Value) -> Result<()> {
    for field in ["line", "text", "kind", "contract", "from", "value", "status"] {
        ensure!(
            r[field] == s[field],
            "{name}: step {i} `{field}` differs (rattle {}, solidity {})",
            r[field],
            s[field]
        );
    }
    match r["kind"].as_str() {
        Some("deploy") => {
            ensure!(
                r["args"].is_string() && r["args"] == s["args"],
                "{name}: step {i} constructor args differ (rattle {}, solidity {})",
                r["args"],
                s["args"]
            );
            ensure!(
                r["address"].is_string() && r["address"] == s["address"],
                "{name}: step {i} deployed address differs (rattle {}, solidity {})",
                r["address"],
                s["address"]
            );
        }
        Some("call") => {
            ensure!(
                r["to"].is_string() && r["to"] == s["to"],
                "{name}: step {i} target address differs (rattle {}, solidity {})",
                r["to"],
                s["to"]
            );
            ensure!(
                r["data"].is_string() && r["data"] == s["data"],
                "{name}: step {i} calldata differs (rattle {}, solidity {})",
                r["data"],
                s["data"]
            );
            ensure!(
                r["output"].is_string() && r["output"] == s["output"],
                "{name}: step {i} output differs (rattle {}, solidity {})",
                r["output"],
                s["output"]
            );
        }
        other => bail!("{name}: step {i} has unknown kind {other:?}"),
    }
    ensure!(
        r["logs"].is_array() && r["logs"] == s["logs"],
        "{name}: step {i} logs differ (rattle {}, solidity {})",
        r["logs"],
        s["logs"]
    );
    let _ = step_gas(r, name, i, "rattle")?;
    let _ = step_gas(s, name, i, "solidity")?;
    Ok(())
}

fn measure_step(name: &str, m: &MeasuredStep, r_steps: &[Value], s_steps: &[Value]) -> Result<StepComparison> {
    let r = r_steps
        .get(m.step_index)
        .with_context(|| format!("{name}: measured step `{}` index {} out of range", m.id, m.step_index))?;
    let s = &s_steps[m.step_index];
    let ctx = format!("{name}: step {}", m.step_index);
    let want_status = u64::from(m.expected_success);
    let got_status = req_u64(r, "status", &ctx)?;
    ensure!(
        got_status == want_status,
        "{name}: measured step `{}` had status {got_status}, expected {want_status}",
        m.id
    );
    let rattle_gas = step_gas(r, name, m.step_index, "rattle")?;
    let solidity_gas = step_gas(s, name, m.step_index, "solidity")?;
    let delta = i64::try_from(rattle_gas).context("rattle gas fits i64")?
        - i64::try_from(solidity_gas).context("solidity gas fits i64")?;
    let ratio = ((rattle_gas as f64 / solidity_gas as f64) * 10_000.0).round() / 10_000.0;
    let line = req_usize(r, "line", &ctx)?;
    let text = req_str(r, "text", &ctx)?.to_owned();
    Ok(StepComparison {
        id: m.id.to_owned(),
        label: m.label.to_owned(),
        category: m.category,
        step_index: m.step_index,
        line,
        text,
        expected_success: m.expected_success,
        rattle_gas,
        solidity_gas,
        delta,
        ratio,
    })
}

fn step_gas(step: &Value, comparison: &str, index: usize, side: &str) -> Result<u64> {
    let gas = step["gas_used"]
        .as_u64()
        .with_context(|| format!("{comparison}: {side} step {index} missing integer gas_used"))?;
    ensure!(gas > 0, "{comparison}: {side} step {index} recorded zero gas_used");
    Ok(gas)
}

fn req_u64(v: &Value, field: &str, ctx: &str) -> Result<u64> {
    v[field].as_u64().with_context(|| format!("{ctx} missing {field}"))
}

fn req_usize(v: &Value, field: &str, ctx: &str) -> Result<usize> {
    usize::try_from(req_u64(v, field, ctx)?).with_context(|| format!("{ctx}: {field} out of range"))
}

fn req_str<'a>(v: &'a Value, field: &str, ctx: &str) -> Result<&'a str> {
    v[field].as_str().with_context(|| format!("{ctx} missing {field}"))
}

fn contract_metrics(
    name: &str,
    language: &str,
    record: &Value,
    set_key: &str,
    measured: &[MeasuredStep],
    deploy_id: &str,
) -> Result<ContractMetrics> {
    let set =
        record["sets"].get(set_key).ok_or_else(|| anyhow!("record missing set `{set_key}` for contract `{name}`"))?;
    let set_ctx = format!("set `{set_key}`");
    let creation_bytes = req_usize(set, "creation_bytes", &set_ctx)?;
    let runtime_bytes = req_usize(set, "runtime_bytes", &set_ctx)?;
    let creation_sha256 = req_str(set, "creation_sha256", &set_ctx)?.to_owned();
    let runtime_sha256 = req_str(set, "runtime_sha256", &set_ctx)?.to_owned();
    let deploy_step = measured
        .iter()
        .find(|m| m.id == deploy_id)
        .ok_or_else(|| anyhow!("missing measured deploy step `{deploy_id}`"))?;
    let step = &record["steps"][deploy_step.step_index];
    let deploy_gas = step_gas(step, name, deploy_step.step_index, language)?;
    let address = req_str(step, "address", &format!("{name}: deploy step {}", deploy_step.step_index))?.to_owned();
    Ok(ContractMetrics {
        name: name.to_owned(),
        language: language.to_owned(),
        address,
        creation_bytes,
        runtime_bytes,
        creation_sha256,
        runtime_sha256,
        deploy_gas,
    })
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn synthetic_record(deploy_addr: &str, call_data: &str, call_gas: u64) -> Value {
        json!({
            "schema": DEPLOYMENTS_SCHEMA,
            "chain": { "id": 31337, "hardfork": "cancun", "anvil": "1.5.1" },
            "sets": {
                "pool": { "creation_bytes": 100, "runtime_bytes": 80, "creation_sha256": "aa", "runtime_sha256": "bb" }
            },
            "steps": [
                {
                    "line": 1, "text": "deploy P a X Y", "kind": "deploy", "contract": "P",
                    "from": "0x1111111111111111111111111111111111111111", "value": 0,
                    "args": "0x01", "address": deploy_addr,
                    "status": 1, "gas_used": 250000, "output": "0x", "logs": []
                },
                {
                    "line": 2, "text": "swap-x-for-y P b 100 906", "kind": "call", "contract": "P",
                    "from": "0x2222222211111111111111111111111111111111", "value": 0,
                    "to": deploy_addr, "data": call_data,
                    "status": 1, "gas_used": call_gas, "output": "0x038a", "logs": []
                }
            ]
        })
    }

    /// A minimal manifest that `check_published_settings` accepts for `profile`.
    fn settings_manifest(profile: Profile) -> Value {
        json!({
            "schema": artifacts::SCHEMA_4,
            "tools": { "solc": solc::VERSION },
            "evm": artifacts::evm(profile),
            "outputs": {},
        })
    }

    fn write_manifest(dir: &Path, m: &Value) {
        std::fs::write(dir.join("build.json"), artifacts::pretty(m)).unwrap();
    }

    #[test]
    fn check_published_settings_rejects_mismatched_compiler_settings() {
        let tmp = tempfile::tempdir().unwrap();
        for profile in Profile::ALL {
            let valid = settings_manifest(profile);
            write_manifest(tmp.path(), &valid);
            check_published_settings(&[tmp.path()], profile).unwrap();

            type Mutate = fn(&mut Value);
            let cases: [(&str, Mutate); 5] = [
                ("built with solc", |m| m["tools"]["solc"] = json!("0.8.29")),
                ("matches no profile", |m| m["evm"]["target"] = json!("paris")),
                ("matches no profile", |m| m["evm"]["optimizer"] = json!({ "enabled": true, "runs": 1 })),
                ("matches no profile", |m| m["evm"] = json!({ "target": solc::EVM_VERSION })),
                ("not a known profile", |m| m["evm"]["profile"] = json!("fast")),
            ];
            for (needle, mutate) in cases {
                let mut bad = valid.clone();
                mutate(&mut bad);
                write_manifest(tmp.path(), &bad);
                let err = format!("{:#}", check_published_settings(&[tmp.path()], profile).unwrap_err());
                assert!(err.contains(needle), "{}: expected `{needle}`, got `{err}`", profile.name());
            }
        }
    }

    #[test]
    fn check_published_settings_rejects_mixed_profiles() {
        let dirs: Vec<_> = (0..3).map(|_| tempfile::tempdir().unwrap()).collect();
        let paths: Vec<&Path> = dirs.iter().map(|d| d.path()).collect();
        for requested in Profile::ALL {
            for odd in 0..3 {
                for (i, dir) in paths.iter().enumerate() {
                    let built =
                        if i == odd { Profile::ALL.into_iter().find(|p| *p != requested).unwrap() } else { requested };
                    write_manifest(dir, &settings_manifest(built));
                }
                let err = format!("{:#}", check_published_settings(&paths, requested).unwrap_err());
                assert!(err.contains(&paths[odd].display().to_string()), "{err}");
                assert!(err.contains(&format!("this run uses the {} profile", requested.name())), "{err}");
            }
            paths.iter().for_each(|dir| write_manifest(dir, &settings_manifest(requested)));
            check_published_settings(&paths, requested).unwrap();
        }
    }

    #[test]
    fn built_in_oracles_match_example_files() {
        let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("rattle/examples");
        for (name, expected) in [("pool", POOL_ORACLE), ("token", TOKEN_ORACLE), ("token_alt", TOKEN_ALT_ORACLE)] {
            let path = examples.join(name).join("ORACLE");
            let actual = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            assert_eq!(actual.trim(), expected, "{} drifted from built-in constant", path.display());
        }
    }

    #[test]
    fn compare_records_validates_addresses_calldata_and_renders_reports() {
        let measured = [
            MeasuredStep {
                id: DEPLOY_POOL,
                label: "deploy P",
                category: Category::Deployment,
                step_index: 0,
                expected_success: true,
            },
            MeasuredStep {
                id: "swap_x_for_y",
                label: "swapXForY(100, 906)",
                category: Category::Swaps,
                step_index: 1,
                expected_success: true,
            },
        ];
        let a = "0x4040404040404040404040404040404040404040";
        let b = "0x5050505050505050505050505050505050505050";
        let r = synthetic_record(a, "0xdeadbeef", 150_000);
        let s = synthetic_record(a, "0xdeadbeef", 100_000);

        let cmp = compare_records("test", "desc", &measured, 10, &r, 10, &s).unwrap();
        assert!(cmp.equivalence.addresses_matched);
        assert!(cmp.equivalence.calldata_matched);
        assert!(cmp.equivalence.outcomes_matched);
        assert_eq!(cmp.equivalence.model_failures, 0);
        assert_eq!(cmp.operations[1].delta, 50_000);
        assert_eq!(cmp.operations[1].ratio, 1.5);

        // Mismatched deployed address is rejected.
        let bad_addr = synthetic_record(b, "0xdeadbeef", 100_000);
        let err = compare_records("test", "desc", &measured, 10, &r, 10, &bad_addr).unwrap_err();
        assert!(err.to_string().contains("deployed address differs"), "{err}");

        // Mismatched calldata is rejected.
        let bad_data = synthetic_record(a, "0xcafebabe", 100_000);
        let err = compare_records("test", "desc", &measured, 10, &r, 10, &bad_data).unwrap_err();
        assert!(err.to_string().contains("calldata differs"), "{err}");

        // Mismatched chain metadata and zero model check counts are rejected.
        let mut bad_chain = s.clone();
        bad_chain["chain"]["id"] = json!(1);
        let err = compare_records("test", "desc", &measured, 10, &r, 10, &bad_chain).unwrap_err();
        assert!(err.to_string().contains("chain metadata"), "{err}");

        let err = compare_records("test", "desc", &measured, 0, &r, 10, &s).unwrap_err();
        assert!(err.to_string().contains("positive model check counts"), "{err}");
        let err = compare_records("test", "desc", &measured, 10, &r, 0, &s).unwrap_err();
        assert!(err.to_string().contains("positive model check counts"), "{err}");

        // Mixed profiles between records or within one record's `sets` are rejected; matching profiles pass.
        let mut r_opt = r.clone();
        r_opt["sets"]["pool"]["profile"] = json!("optimized");
        let mut s_opt = s.clone();
        s_opt["sets"]["pool"]["profile"] = json!("optimized");
        compare_records("test", "desc", &measured, 10, &r_opt, 10, &s_opt).unwrap();
        let err = compare_records("test", "desc", &measured, 10, &r, 10, &s_opt).unwrap_err();
        assert!(err.to_string().contains("profile mismatch between records"), "{err}");
        let err = compare_records("test", "desc", &measured, 10, &r_opt, 10, &s).unwrap_err();
        assert!(err.to_string().contains("profile mismatch between records"), "{err}");
        let mut mixed_sets = r_opt.clone();
        mixed_sets["sets"]["token"] = json!({
            "creation_bytes": 50, "runtime_bytes": 40, "creation_sha256": "cc", "runtime_sha256": "dd"
        });
        let err = compare_records("test", "desc", &measured, 10, &mixed_sets, 10, &s_opt).unwrap_err();
        assert!(err.to_string().contains("mixes profiles across sets"), "{err}");

        // Null == Null on args, output or logs cannot silently pass.
        type Mutate = fn(&mut Value);
        let null_cases: [(&str, Mutate); 3] = [
            ("constructor args differ", |v| v["steps"][0]["args"] = Value::Null),
            ("output differs", |v| v["steps"][1]["output"] = Value::Null),
            ("logs differ", |v| v["steps"][1]["logs"] = Value::Null),
        ];
        for (needle, mutate) in null_cases {
            let (mut r_null, mut s_null) = (r.clone(), s.clone());
            mutate(&mut r_null);
            mutate(&mut s_null);
            let err = compare_records("test", "desc", &measured, 10, &r_null, 10, &s_null).unwrap_err();
            assert!(err.to_string().contains(needle), "expected `{needle}`, got `{err}`");
        }

        // JSON and Markdown formatting work cleanly (ratio uses 4 decimals matching JSON).
        let report = BenchmarkReport {
            schema: BENCHMARK_SCHEMA.to_owned(),
            solc_version: solc::VERSION.to_owned(),
            evm_version: solc::EVM_VERSION.to_owned(),
            profile: Profile::Default,
            anvil_version: anvil::VERSION.to_owned(),
            chain_id: 31337,
            contracts: vec![ContractMetrics {
                name: "pool".to_owned(),
                language: "rattle".to_owned(),
                address: a.to_owned(),
                creation_bytes: 100,
                runtime_bytes: 80,
                creation_sha256: "aa".to_owned(),
                runtime_sha256: "bb".to_owned(),
                deploy_gas: 250_000,
            }],
            pool_over_rattle_tokens: cmp.clone(),
            full_deployment: cmp,
        };
        let json = report.json();
        assert_eq!(json["schema"], BENCHMARK_SCHEMA);
        // The default toolchain keeps RFC 0020's shape exactly; the optimized one records solc's settings object.
        assert_eq!(
            json["toolchain"],
            json!({ "solc": solc::VERSION, "evm_version": "cancun", "optimizer": false, "anvil": anvil::VERSION, "chain_id": 31337 })
        );
        assert!(report.markdown().contains("(`evmVersion: cancun`, `optimizer: false`)\n"));
        let optimized = BenchmarkReport { profile: Profile::Optimized, ..report.clone() };
        let toolchain = &optimized.json()["toolchain"];
        assert_eq!(toolchain["optimizer"], json!({ "enabled": true, "runs": 200 }));
        assert_eq!(toolchain["profile"], "optimized");
        let keys: Vec<&String> = toolchain.as_object().unwrap().keys().collect();
        assert_eq!(keys, ["solc", "evm_version", "optimizer", "profile", "anvil", "chain_id"]);
        assert!(
            optimized.markdown().contains(
                "(`evmVersion: cancun`, `optimizer: {\"enabled\":true,\"runs\":200}`, `profile: optimized`)\n"
            )
        );
        let md = report.markdown();
        assert!(md.contains("## Contract Bytecode and Deployment Gas"));
        assert!(md.contains("swapXForY(100, 906)"));
        assert!(md.contains("+50000"));
        assert!(md.contains("1.5000x"));
    }
}
