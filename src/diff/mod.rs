//! RFC 0022 differential testing engine: program generation, independent evaluation, multi-layer
//! execution, delta shrinking, self-contained reproducers, and coverage reporting.

pub mod emit;
pub mod exec;
pub mod r#gen;
pub mod repro;
pub mod shrink;
pub mod spec;

use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};

use crate::codegen::abi::AbiFunction;
use crate::diff::emit::RattleCrateFiles;
use crate::diff::exec::{
    AnvilContext, Compiler, CpuCompiledOutcome, Disagreement, DisagreementKind, ExecOutcome, Fault, Layer,
    RattleCheckResult,
};
use crate::diff::r#gen::{InputMode, Rng};
use crate::diff::repro::{ReplayResult, Reproducer};
use crate::diff::shrink::ShrinkResult;
use crate::diff::spec::{DistinguishingCase, SpecInput, SpecProgram, U8Prog, U8Step};
use crate::tools::anvil::Node;
use crate::tools::solc;

/// Configuration for a reproducible RFC 0022 differential testing campaign.
#[derive(Debug, Clone)]
pub struct CampaignConfig {
    /// Deterministic SplitMix64 campaign seed.
    pub seed: u64,
    /// Target number of distinct valid programs to explore.
    pub count: usize,
    /// Input generation density (`Fast`, `ExhaustiveSmall`, or `AnvilCampaign`).
    pub input_mode: InputMode,
    /// Whether to compile with `solc` and execute on a local disposable Anvil node.
    pub run_anvil: bool,
    /// Maximum number of distinct valid programs executed through `solc` + Anvil.
    pub anvil_limit: usize,
    /// Whether to exercise representative provable programs through real Rattle source, proof,
    /// guard proof, and host execution.
    pub run_rattle: bool,
    /// Maximum number of representative provable programs run through real Rattle/Bazel.
    pub rattle_limit: usize,
    /// Controlled opt-in fault mode for disposable self-checks (`Fault::None` in normal runs).
    pub fault: Fault,
    /// Optional output directory for `report.json`, `report.md`, and saved reproducer bundles.
    pub out_dir: Option<PathBuf>,
    /// Optional path to pinned `solc` binary (defaults to `"solc"`).
    pub solc: Option<PathBuf>,
    /// The profile that lowers and compiles every contract executed on Anvil.
    pub profile: solc::Profile,
    /// Optional path to pinned `anvil` binary (defaults to `"anvil"`).
    pub anvil: Option<PathBuf>,
    /// Optional path to pinned `bazel` binary (defaults to `"bazel"`).
    pub bazel: Option<PathBuf>,
    /// Optional isolated Bazel `--output_base` directory.
    pub bazel_output_base: Option<PathBuf>,
    /// Optional path to the `rattle/` Bazel module root (defaults to `"rattle"`).
    pub rattle_module: Option<PathBuf>,
    /// Per-program soft wall-clock budget in milliseconds (`0` disables timeout accounting).
    pub per_program_timeout_ms: u64,
}

impl Default for CampaignConfig {
    fn default() -> Self {
        Self {
            seed: 1,
            count: 100,
            input_mode: InputMode::Fast,
            run_anvil: false,
            anvil_limit: 20,
            run_rattle: false,
            rattle_limit: 0,
            fault: Fault::None,
            out_dir: None,
            solc: None,
            profile: solc::Profile::Default,
            anvil: None,
            bazel: None,
            bazel_output_base: None,
            rattle_module: None,
            per_program_timeout_ms: 0,
        }
    }
}

/// Counts of distinct valid programs reaching each compiler/verification layer.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LayerReachability {
    /// Programs evaluated by [`SpecProgram::eval`].
    pub reached_spec: usize,
    /// Programs accepted by `mir::validate::validate_export`.
    pub reached_validator: usize,
    /// Programs checked through `mir::interp`.
    pub reached_interp: usize,
    /// Programs modeled and checked by `mir::analysis::model`.
    pub reached_analysis: usize,
    /// Programs lowered to ABI + Yul by `codegen::contract`.
    pub reached_yul: usize,
    /// Programs compiled to EVM bytecode by pinned `solc`.
    pub reached_solc: usize,
    /// Programs deployed and executed on local disposable Anvil.
    pub reached_anvil: usize,
    /// Programs proved end-to-end (source + guard) by real Rattle/Bazel.
    pub reached_rattle_proof: usize,
    /// Programs executed in Rattle's host interpreter on admitted inputs.
    pub reached_rattle_host: usize,
}

impl LayerReachability {
    /// Serializes layer counts into JSON.
    pub fn to_json(&self) -> Value {
        json!({
            "reached_spec": self.reached_spec,
            "reached_validator": self.reached_validator,
            "reached_interp": self.reached_interp,
            "reached_analysis": self.reached_analysis,
            "reached_yul": self.reached_yul,
            "reached_solc": self.reached_solc,
            "reached_anvil": self.reached_anvil,
            "reached_rattle_proof": self.reached_rattle_proof,
            "reached_rattle_host": self.reached_rattle_host,
        })
    }
}

/// Structural feature coverage counts across distinct valid programs explored in a campaign.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FeatureCoverage {
    /// Distinct valid programs by width family (`"u8"`, `"u16"`, `"word"`).
    pub by_width: BTreeMap<String, usize>,
    /// Distinct valid programs using each MIR operator.
    pub by_op: BTreeMap<String, usize>,
    /// Programs containing at least one branch.
    pub branches: usize,
    /// Programs containing nested branches (`max_branch_depth >= 2`).
    pub nested_branches: usize,
    /// Programs containing sequential branches in the same block.
    pub seq_branches: usize,
    /// Programs constructing, extracting, or returning tuples.
    pub tuples: usize,
    /// Programs calling at least one acyclic helper.
    pub helper_calls: usize,
    /// Programs calling an acyclic helper inside a branch arm.
    pub helper_in_arm: usize,
    /// Programs returning more than one ABI word.
    pub multi_output: usize,
    /// Programs whose ABI `return_order` permutes or reorders outputs.
    pub reordered_output: usize,
    /// Programs eligible for real Rattle crate emission, grouped by provable class.
    pub rattle_provable_classes: BTreeMap<String, usize>,
}

impl FeatureCoverage {
    fn record(&mut self, prog: &SpecProgram) {
        let f = prog.features();
        *self.by_width.entry(f.width).or_insert(0) += 1;
        for op in f.ops {
            *self.by_op.entry(op).or_insert(0) += 1;
        }
        if f.has_branch {
            self.branches += 1;
        }
        if f.max_branch_depth >= 2 {
            self.nested_branches += 1;
        }
        if f.has_seq_branch {
            self.seq_branches += 1;
        }
        if f.has_tuple {
            self.tuples += 1;
        }
        if f.has_helper_call {
            self.helper_calls += 1;
        }
        if f.has_helper_in_arm {
            self.helper_in_arm += 1;
        }
        if f.has_multi_output {
            self.multi_output += 1;
        }
        if f.has_reordered_output {
            self.reordered_output += 1;
        }
        if let Some(class) = f.rattle_provable_class {
            *self.rattle_provable_classes.entry(class).or_insert(0) += 1;
        }
    }

    /// Serializes feature coverage counts into JSON.
    pub fn to_json(&self) -> Value {
        json!({
            "by_width": self.by_width,
            "by_op": self.by_op,
            "branches": self.branches,
            "nested_branches": self.nested_branches,
            "seq_branches": self.seq_branches,
            "tuples": self.tuples,
            "helper_calls": self.helper_calls,
            "helper_in_arm": self.helper_in_arm,
            "multi_output": self.multi_output,
            "reordered_output": self.reordered_output,
            "rattle_provable_classes": self.rattle_provable_classes,
        })
    }
}

/// Summary of one reduced reproducer produced during a campaign.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReproducerSummary {
    /// Output path where the `barchan.repro/1` JSON file was saved, if `out_dir` was set.
    pub path: Option<String>,
    /// Campaign program index that triggered the disagreement.
    pub program_index: usize,
    /// Failing layer.
    pub failing_layer: Layer,
    /// Disagreement classification.
    pub disagreement_kind: DisagreementKind,
    /// Active fault mode.
    pub fault: Fault,
    /// AST size before shrinking.
    pub original_size: usize,
    /// AST size after shrinking.
    pub reduced_size: usize,
    /// Number of candidate checks executed during shrinking.
    pub shrink_steps: usize,
    /// In-memory reproducer bundle.
    pub reproducer: Reproducer,
}

impl ReproducerSummary {
    /// Serializes the summary (excluding the full inline reproducer body) into JSON.
    pub fn to_json(&self) -> Value {
        json!({
            "path": self.path,
            "program_index": self.program_index,
            "failing_layer": self.failing_layer.as_str(),
            "disagreement_kind": self.disagreement_kind.as_str(),
            "fault": self.fault.as_str(),
            "original_size": self.original_size,
            "reduced_size": self.reduced_size,
            "shrink_steps": self.shrink_steps,
        })
    }
}

/// Complete campaign report with coverage, layer reachability, rejections, timeouts, and honest
/// accounting of untested combinations.
#[derive(Debug, Clone)]
pub struct CampaignReport {
    /// Campaign seed.
    pub seed: u64,
    /// The profile of every contract executed on Anvil.
    pub profile: solc::Profile,
    /// Active fault mode.
    pub fault: Fault,
    /// Total generated candidate programs attempted.
    pub attempted: usize,
    /// Number of structurally distinct valid programs evaluated.
    pub distinct_valid: usize,
    /// Generated programs skipped because their canonical structural fingerprint was already seen.
    pub duplicates: usize,
    /// Generated programs rejected by emit/parse/validator.
    pub rejected_by_validator: usize,
    /// Valid programs intentionally outside `mir::analysis::model` (e.g., non-piecewise `u16` branches).
    pub rejected_by_analysis: usize,
    /// Programs exceeding `per_program_timeout_ms`.
    pub timeouts: usize,
    /// Total disagreements detected across all layers.
    pub disagreements_found: usize,
    /// Semantic-preserving inline-vs-helper refactoring pairs checked.
    pub refactor_pairs_checked: usize,
    /// Refactoring pairs where inline and helper forms disagreed.
    pub refactor_pair_disagreements: usize,
    /// Total concrete `(program, input)` pairs evaluated.
    pub total_inputs_checked: usize,
    /// Per-layer reachability counts.
    pub layers: LayerReachability,
    /// Structural feature coverage counts.
    pub features: FeatureCoverage,
    /// Explicit inventory of compiler/language combinations NOT tested by this campaign.
    pub untested_combinations: Vec<String>,
    /// Saved/reduced reproducer summaries for any disagreements found.
    pub reproducers: Vec<ReproducerSummary>,
}

impl CampaignReport {
    /// Serializes this report into a structured JSON value.
    pub fn to_json(&self) -> Value {
        json!({
            "seed": self.seed,
            "profile": self.profile.name(),
            "fault": self.fault.as_str(),
            "attempted": self.attempted,
            "distinct_valid": self.distinct_valid,
            "duplicates": self.duplicates,
            "rejected_by_validator": self.rejected_by_validator,
            "rejected_by_analysis": self.rejected_by_analysis,
            "timeouts": self.timeouts,
            "disagreements_found": self.disagreements_found,
            "refactor_pairs_checked": self.refactor_pairs_checked,
            "refactor_pair_disagreements": self.refactor_pair_disagreements,
            "total_inputs_checked": self.total_inputs_checked,
            "layers": self.layers.to_json(),
            "features": self.features.to_json(),
            "untested_combinations": self.untested_combinations,
            "reproducers": self.reproducers.iter().map(ReproducerSummary::to_json).collect::<Vec<_>>(),
        })
    }

    /// Renders a human-readable Markdown summary of the campaign report.
    pub fn to_markdown(&self) -> String {
        let mut md = String::new();
        writeln!(md, "# RFC 0022 Differential Campaign Report").unwrap();
        writeln!(md).unwrap();
        writeln!(md, "- **Seed:** `{}`", self.seed).unwrap();
        writeln!(md, "- **Profile:** `{}`", self.profile.name()).unwrap();
        writeln!(md, "- **Fault mode:** `{}`", self.fault).unwrap();
        writeln!(md, "- **Attempted:** {}", self.attempted).unwrap();
        writeln!(md, "- **Distinct valid programs:** {}", self.distinct_valid).unwrap();
        writeln!(md, "- **Duplicates skipped:** {}", self.duplicates).unwrap();
        writeln!(md, "- **Rejected by validator:** {}", self.rejected_by_validator).unwrap();
        writeln!(md, "- **Outside analysis model:** {}", self.rejected_by_analysis).unwrap();
        writeln!(md, "- **Timeouts:** {}", self.timeouts).unwrap();
        writeln!(md, "- **Total inputs checked:** {}", self.total_inputs_checked).unwrap();
        writeln!(md, "- **Disagreements found:** {}", self.disagreements_found).unwrap();
        writeln!(
            md,
            "- **Helper refactor pairs:** {} checked, {} disagreements",
            self.refactor_pairs_checked, self.refactor_pair_disagreements
        )
        .unwrap();
        writeln!(md).unwrap();

        writeln!(md, "## Layer Reachability").unwrap();
        writeln!(md).unwrap();
        writeln!(md, "| Layer | Programs |").unwrap();
        writeln!(md, "| --- | ---: |").unwrap();
        writeln!(md, "| Independent spec (`SpecProgram::eval`) | {} |", self.layers.reached_spec).unwrap();
        writeln!(md, "| MIR validator (`validate_export`) | {} |", self.layers.reached_validator).unwrap();
        writeln!(md, "| Analysis admission (`analysis::model`) | {} |", self.layers.reached_analysis).unwrap();
        writeln!(md, "| MIR interpreter (`mir::interp`) | {} |", self.layers.reached_interp).unwrap();
        writeln!(md, "| Codegen (`codegen::contract` Yul) | {} |", self.layers.reached_yul).unwrap();
        writeln!(md, "| Bytecode (`solc`) | {} |", self.layers.reached_solc).unwrap();
        writeln!(md, "| Local EVM (`anvil`) | {} |", self.layers.reached_anvil).unwrap();
        writeln!(md, "| Real Rattle proof & guard (`bazel`) | {} |", self.layers.reached_rattle_proof).unwrap();
        writeln!(md, "| Real Rattle host execution | {} |", self.layers.reached_rattle_host).unwrap();
        writeln!(md).unwrap();

        writeln!(md, "## Feature Coverage").unwrap();
        writeln!(md).unwrap();
        writeln!(md, "- **Widths:** {:?}", self.features.by_width).unwrap();
        writeln!(md, "- **Operators:** {:?}", self.features.by_op).unwrap();
        writeln!(md, "- **Branches:** {}", self.features.branches).unwrap();
        writeln!(md, "- **Nested branches (depth >= 2):** {}", self.features.nested_branches).unwrap();
        writeln!(md, "- **Sequential branches:** {}", self.features.seq_branches).unwrap();
        writeln!(md, "- **Tuples:** {}", self.features.tuples).unwrap();
        writeln!(md, "- **Helper calls:** {}", self.features.helper_calls).unwrap();
        writeln!(md, "- **Helper calls inside branch arms:** {}", self.features.helper_in_arm).unwrap();
        writeln!(md, "- **Multi-output endpoints:** {}", self.features.multi_output).unwrap();
        writeln!(md, "- **Reordered ABI outputs:** {}", self.features.reordered_output).unwrap();
        writeln!(md, "- **Rattle-provable classes:** {:?}", self.features.rattle_provable_classes).unwrap();
        writeln!(md).unwrap();

        if !self.reproducers.is_empty() {
            writeln!(md, "## Reproducers").unwrap();
            writeln!(md).unwrap();
            for r in &self.reproducers {
                writeln!(
                    md,
                    "- program #{}: layer `{}`, kind `{}`, fault `{}`, size {} -> {} ({} shrink steps){}",
                    r.program_index,
                    r.failing_layer,
                    r.disagreement_kind,
                    r.fault,
                    r.original_size,
                    r.reduced_size,
                    r.shrink_steps,
                    r.path.as_deref().map_or(String::new(), |p| format!(" (`{p}`)")),
                )
                .unwrap();
            }
            writeln!(md).unwrap();
        }

        writeln!(md, "## Untested Combinations").unwrap();
        writeln!(md).unwrap();
        for item in &self.untested_combinations {
            writeln!(md, "- {item}").unwrap();
        }
        md
    }
}

/// Runs a reproducible differential testing campaign according to `config`.
pub fn run_campaign(config: &CampaignConfig) -> Result<CampaignReport> {
    let mut prog_rng = Rng::new(config.seed);
    let mut input_rng = Rng::new(config.seed ^ 0x517c_c1b7_2722_0a95);
    let mut refactor_rng = Rng::new(config.seed ^ 0x94d0_49bb_1331_11eb);

    let need_anvil = (config.run_anvil && config.anvil_limit > 0) || (config.run_rattle && config.rattle_limit > 0);
    let anvil_path = config.anvil.as_deref().unwrap_or_else(|| Path::new("anvil"));
    let solc_path = config.solc.as_deref().unwrap_or_else(|| Path::new("solc"));
    let bazel_path = config.bazel.as_deref().unwrap_or_else(|| Path::new("bazel"));
    let rattle_module = config.rattle_module.as_deref().unwrap_or_else(|| Path::new("rattle"));

    let compiler = Compiler { solc: solc_path, profile: config.profile };

    if need_anvil {
        solc::check_version(solc_path)?;
    }
    let shared_node = if need_anvil { Some(Node::start_without_tracing(anvil_path)?) } else { None };
    let shared_anvil_ctx = shared_node.as_ref().map(|node| AnvilContext { compiler, node });

    if let Some(out_dir) = &config.out_dir {
        fs::create_dir_all(out_dir)
            .with_context(|| format!("could not create output directory {}", out_dir.display()))?;
    }

    let mut report = CampaignReport {
        seed: config.seed,
        profile: config.profile,
        fault: config.fault,
        attempted: 0,
        distinct_valid: 0,
        duplicates: 0,
        rejected_by_validator: 0,
        rejected_by_analysis: 0,
        timeouts: 0,
        disagreements_found: 0,
        refactor_pairs_checked: 0,
        refactor_pair_disagreements: 0,
        total_inputs_checked: 0,
        layers: LayerReachability::default(),
        features: FeatureCoverage::default(),
        untested_combinations: build_untested_combinations(config),
        reproducers: Vec::new(),
    };

    let mut seen_fingerprints: HashSet<String> = HashSet::new();
    let mut anvil_used = 0usize;
    let mut rattle_used = 0usize;
    let mut rattle_classes_seen: BTreeMap<String, usize> = BTreeMap::new();

    let max_attempts = config.count.saturating_mul(4).max(config.count);

    if config.fault != Fault::None {
        // Under controlled fault injection, run sequentially and stop after capturing one reproducer.
        while report.distinct_valid < config.count && report.attempted < max_attempts {
            let idx = report.attempted;
            report.attempted += 1;
            let started = Instant::now();

            let prog = r#gen::generate_program(&mut prog_rng, idx);
            if !seen_fingerprints.insert(prog.canonical_fingerprint()) {
                report.duplicates += 1;
                continue;
            }

            let inputs = r#gen::inputs_for(&prog, &mut input_rng, config.input_mode);
            let crate_name = format!("diff_s{}_p{idx}", config.seed);
            let use_anvil = config.run_anvil && anvil_used < config.anvil_limit && shared_anvil_ctx.is_some();
            let anvil_for_prog = if use_anvil { shared_anvil_ctx.as_ref() } else { None };

            let exec_res = exec::check_program(&prog, &crate_name, &inputs, config.fault, anvil_for_prog)?;
            if exec_res.rejected_by_validator.is_some() {
                report.rejected_by_validator += 1;
                continue;
            }

            record_exec_outcome(&mut report, &prog, &exec_res, &mut anvil_used);
            if let Some(d) = exec_res.disagreement {
                record_disagreement(
                    &mut report,
                    config,
                    idx,
                    &crate_name,
                    "repro",
                    &prog,
                    &d,
                    config.fault,
                    anvil_for_prog,
                )?;
                break;
            }

            if config.per_program_timeout_ms > 0 && started.elapsed().as_millis() as u64 > config.per_program_timeout_ms
            {
                report.timeouts += 1;
            }
        }
    } else {
        // Normal campaigns batch CPU checks & `solc` across threads and batch Anvil deploy/calls,
        // while generating programs & folding results strictly sequentially for 100% determinism.
        // Once `rattle_limit` balanced candidates are collected, Phase A (Bazel/Rattle + solc)
        // overlaps on a scoped thread with the remaining main-campaign work and refactor checks.
        struct PendingItem {
            idx: usize,
            crate_name: String,
            prog: SpecProgram,
            inputs: Vec<SpecInput>,
            started: Instant,
        }

        struct RattleCandidate {
            idx: usize,
            crate_name: String,
            prog: SpecProgram,
            inputs: Vec<SpecInput>,
            crate_files: RattleCrateFiles,
        }

        type RattleBgResult = Result<(Vec<RattleCandidate>, exec::PreparedRattleBatch)>;

        std::thread::scope(|scope| -> Result<()> {
            let mut rattle_candidates: Vec<RattleCandidate> = Vec::new();
            let mut rattle_bg: Option<std::thread::ScopedJoinHandle<'_, RattleBgResult>> = None;

            while report.distinct_valid < config.count && report.attempted < max_attempts {
                let use_anvil = config.run_anvil && anvil_used < config.anvil_limit && shared_anvil_ctx.is_some();
                let remaining = config.count - report.distinct_valid;
                let chunk_cap =
                    if use_anvil { remaining.min(config.anvil_limit - anvil_used).min(64) } else { remaining.min(128) };

                let mut batch = Vec::with_capacity(chunk_cap);
                while batch.len() < chunk_cap && report.attempted < max_attempts {
                    let idx = report.attempted;
                    report.attempted += 1;
                    let started = Instant::now();

                    let prog = r#gen::generate_program(&mut prog_rng, idx);
                    if !seen_fingerprints.insert(prog.canonical_fingerprint()) {
                        report.duplicates += 1;
                        continue;
                    }
                    let inputs = r#gen::inputs_for(&prog, &mut input_rng, config.input_mode);
                    let crate_name = format!("diff_s{}_p{idx}", config.seed);
                    batch.push(PendingItem { idx, crate_name, prog, inputs, started });
                }
                if batch.is_empty() {
                    break;
                }

                let compiler_for_batch = use_anvil.then_some(compiler);
                let mut compiled_batch = run_parallel_ordered(&batch, |item| {
                    exec::check_and_compile_cpu(
                        &item.prog,
                        &item.crate_name,
                        &item.inputs,
                        Fault::None,
                        compiler_for_batch,
                    )
                })?;

                if let Some(anvil_ctx) = shared_anvil_ctx.as_ref().filter(|_| use_anvil) {
                    let mut anvil_items: Vec<(&SpecProgram, &str, &[SpecInput], &mut CpuCompiledOutcome)> = batch
                        .iter()
                        .zip(compiled_batch.iter_mut())
                        .map(|(item, cpu)| (&item.prog, item.crate_name.as_str(), item.inputs.as_slice(), cpu))
                        .collect();
                    exec::run_anvil_batch(anvil_ctx.node, &mut anvil_items, true)?;
                }

                let anvil_for_prog = if use_anvil { shared_anvil_ctx.as_ref() } else { None };
                for (item, cpu) in batch.into_iter().zip(compiled_batch) {
                    if cpu.outcome.rejected_by_validator.is_some() {
                        report.rejected_by_validator += 1;
                        continue;
                    }

                    record_exec_outcome(&mut report, &item.prog, &cpu.outcome, &mut anvil_used);
                    if let Some(d) = cpu.outcome.disagreement {
                        record_disagreement(
                            &mut report,
                            config,
                            item.idx,
                            &item.crate_name,
                            "repro",
                            &item.prog,
                            &d,
                            Fault::None,
                            anvil_for_prog,
                        )?;
                    }

                    // Collect deterministically balanced representative Rattle candidates in exact encounter order.
                    if config.run_rattle
                        && rattle_used < config.rattle_limit
                        && shared_anvil_ctx.is_some()
                        && let Some(class) = spec::rattle_provable_class(&item.prog)
                    {
                        let class_count = rattle_classes_seen.get(class).copied().unwrap_or(0);
                        let min_other = rattle_classes_seen.values().copied().min().unwrap_or(0);
                        if class_count == 0 || (rattle_classes_seen.len() == 4 && class_count <= min_other) {
                            let rattle_crate = format!("diff_rt_s{}_p{}", config.seed, item.idx);
                            if let Some(crate_files) = emit::emit_rattle_crate(&item.prog, &rattle_crate, &item.inputs)
                            {
                                rattle_used += 1;
                                *rattle_classes_seen.entry(class.to_owned()).or_insert(0) += 1;
                                rattle_candidates.push(RattleCandidate {
                                    idx: item.idx,
                                    crate_name: rattle_crate,
                                    prog: item.prog,
                                    inputs: item.inputs,
                                    crate_files,
                                });
                                if rattle_candidates.len() == config.rattle_limit && rattle_bg.is_none() {
                                    let candidates = std::mem::take(&mut rattle_candidates);
                                    let bazel_output_base = config.bazel_output_base.as_deref();
                                    rattle_bg = Some(scope.spawn(move || {
                                        let batch_items: Vec<exec::RattleBatchInput<'_>> = candidates
                                            .iter()
                                            .map(|c| exec::RattleBatchInput {
                                                prog: &c.prog,
                                                crate_name: c.crate_name.as_str(),
                                                inputs: c.inputs.as_slice(),
                                                emitted: Some(&c.crate_files),
                                            })
                                            .collect();
                                        let prepared = exec::prepare_rattle_checked_batch(
                                            &batch_items,
                                            rattle_module,
                                            bazel_path,
                                            bazel_output_base,
                                            compiler,
                                        )?;
                                        Ok((candidates, prepared))
                                    }));
                                }
                            }
                        }
                    }

                    if config.per_program_timeout_ms > 0
                        && item.started.elapsed().as_millis() as u64 > config.per_program_timeout_ms
                    {
                        report.timeouts += 1;
                    }
                }
            }

            // Execute semantic-preserving inline-vs-helper refactoring checks while any background
            // Rattle Phase A work continues, folding refactor results into `report` after Rattle.
            let refactor_batch = if config.count >= 3 {
                Some(execute_helper_refactor_checks(
                    config,
                    &mut refactor_rng,
                    &mut input_rng,
                    shared_anvil_ctx.as_ref(),
                    compiler,
                )?)
            } else {
                None
            };

            // Finish Rattle Phase B on `shared_node` (or run Phase A + Phase B sequentially if fewer
            // than `rattle_limit` candidates were found during the campaign).
            if let Some(anvil_ctx) = shared_anvil_ctx.as_ref() {
                let rattle_ready = if let Some(handle) = rattle_bg {
                    Some(handle.join().expect("rattle preparation thread panicked")?)
                } else if !rattle_candidates.is_empty() {
                    let batch_items: Vec<exec::RattleBatchInput<'_>> = rattle_candidates
                        .iter()
                        .map(|c| exec::RattleBatchInput {
                            prog: &c.prog,
                            crate_name: c.crate_name.as_str(),
                            inputs: c.inputs.as_slice(),
                            emitted: Some(&c.crate_files),
                        })
                        .collect();
                    let prepared = exec::prepare_rattle_checked_batch(
                        &batch_items,
                        rattle_module,
                        bazel_path,
                        config.bazel_output_base.as_deref(),
                        compiler,
                    )?;
                    Some((rattle_candidates, prepared))
                } else {
                    None
                };

                if let Some((candidates, prepared)) = rattle_ready {
                    let finish_items: Vec<(&SpecProgram, &[SpecInput])> =
                        candidates.iter().map(|c| (&c.prog, c.inputs.as_slice())).collect();
                    let rattle_results = exec::finish_rattle_checked_batch(prepared, &finish_items, anvil_ctx.node)?;
                    for (cand, r_res) in candidates.iter().zip(rattle_results) {
                        let Some(r_res) = r_res else {
                            continue;
                        };
                        if r_res.source_proved && r_res.guard_proved {
                            report.layers.reached_rattle_proof += 1;
                        }
                        if r_res.host_inputs_checked > 0 {
                            report.layers.reached_rattle_host += 1;
                        }
                        if let Some(d) = r_res.disagreement {
                            record_disagreement(
                                &mut report,
                                config,
                                cand.idx,
                                &cand.crate_name,
                                "repro",
                                &cand.prog,
                                &d,
                                Fault::None,
                                Some(anvil_ctx),
                            )?;
                        }
                    }
                }
            }

            if let Some(refactor_batch) = refactor_batch {
                fold_helper_refactor_checks(config, &mut report, refactor_batch, shared_anvil_ctx.as_ref())?;
            }

            Ok(())
        })?;
    }

    if let Some(out_dir) = &config.out_dir {
        let mut json_text =
            serde_json::to_string_pretty(&report.to_json()).context("could not serialize campaign report JSON")?;
        json_text.push('\n');
        fs::write(out_dir.join("report.json"), json_text)?;
        fs::write(out_dir.join("report.md"), report.to_markdown())?;
    }

    Ok(report)
}

fn record_exec_outcome(
    report: &mut CampaignReport,
    prog: &SpecProgram,
    exec_res: &ExecOutcome,
    anvil_used: &mut usize,
) {
    report.distinct_valid += 1;
    report.total_inputs_checked += exec_res.inputs_checked;
    report.layers.reached_spec += 1;
    if exec_res.reached_validator {
        report.layers.reached_validator += 1;
    }
    if exec_res.reached_analysis {
        report.layers.reached_analysis += 1;
    } else if exec_res.rejected_by_analysis.is_some() {
        report.rejected_by_analysis += 1;
    }
    if exec_res.reached_interp {
        report.layers.reached_interp += 1;
    }
    if exec_res.reached_yul {
        report.layers.reached_yul += 1;
    }
    if exec_res.reached_solc {
        report.layers.reached_solc += 1;
    }
    if exec_res.reached_anvil {
        report.layers.reached_anvil += 1;
        *anvil_used += 1;
    }
    report.features.record(prog);
}

#[allow(clippy::too_many_arguments)]
fn record_disagreement(
    report: &mut CampaignReport,
    config: &CampaignConfig,
    program_index: usize,
    crate_name: &str,
    filename_prefix: &str,
    prog: &SpecProgram,
    d: &Disagreement,
    fault: Fault,
    anvil_ctx: Option<&AnvilContext<'_>>,
) -> Result<()> {
    report.disagreements_found += 1;
    let shrunk = shrink_disagreement(prog, d, crate_name, fault, anvil_ctx);
    let summary = save_reproducer(
        config.seed,
        program_index,
        crate_name,
        filename_prefix,
        config.profile,
        fault,
        &shrunk,
        config.out_dir.as_deref(),
    )?;
    report.reproducers.push(summary);
    Ok(())
}

struct RefactorPair {
    pair_idx: usize,
    inline_prog: SpecProgram,
    helper_prog: SpecProgram,
    inputs: Vec<SpecInput>,
    use_anvil: bool,
}

struct ExecutedRefactorBatch {
    generated: Vec<RefactorPair>,
    compiled: Vec<CpuCompiledOutcome>,
}

fn execute_helper_refactor_checks(
    config: &CampaignConfig,
    refactor_rng: &mut Rng,
    input_rng: &mut Rng,
    shared_anvil_ctx: Option<&AnvilContext<'_>>,
    compiler: Compiler<'_>,
) -> Result<ExecutedRefactorBatch> {
    let pairs = (config.count / 20).clamp(3, 30);

    let mut generated = Vec::with_capacity(pairs);
    for pair_idx in 0..pairs {
        let (inline_prog, helper_prog) = r#gen::generate_helper_refactor_pair(refactor_rng);
        let inputs = r#gen::inputs_for(&inline_prog, input_rng, config.input_mode);
        let use_anvil = config.run_anvil && pair_idx < 3 && shared_anvil_ctx.is_some();
        generated.push(RefactorPair { pair_idx, inline_prog, helper_prog, inputs, use_anvil });
    }

    struct RefactorJob<'a> {
        crate_name: String,
        prog: &'a SpecProgram,
        inputs: &'a [SpecInput],
        compiler: Option<Compiler<'a>>,
    }

    let mut jobs = Vec::with_capacity(pairs * 2);
    for pair in &generated {
        let compiler = pair.use_anvil.then_some(compiler);
        jobs.push(RefactorJob {
            crate_name: format!("ref_in_{}", pair.pair_idx),
            prog: &pair.inline_prog,
            inputs: &pair.inputs,
            compiler,
        });
        jobs.push(RefactorJob {
            crate_name: format!("ref_hl_{}", pair.pair_idx),
            prog: &pair.helper_prog,
            inputs: &pair.inputs,
            compiler,
        });
    }

    let mut compiled = run_parallel_ordered(&jobs, |job| {
        exec::check_and_compile_cpu(job.prog, &job.crate_name, job.inputs, Fault::None, job.compiler)
    })?;

    if let Some(anvil_ctx) = shared_anvil_ctx.filter(|_| config.run_anvil) {
        let mut anvil_items: Vec<(&SpecProgram, &str, &[SpecInput], &mut CpuCompiledOutcome)> = jobs
            .iter()
            .zip(compiled.iter_mut())
            .map(|(job, cpu)| (job.prog, job.crate_name.as_str(), job.inputs, cpu))
            .collect();
        exec::run_anvil_batch(anvil_ctx.node, &mut anvil_items, true)?;
    }

    Ok(ExecutedRefactorBatch { generated, compiled })
}

fn fold_helper_refactor_checks(
    config: &CampaignConfig,
    report: &mut CampaignReport,
    batch: ExecutedRefactorBatch,
    shared_anvil_ctx: Option<&AnvilContext<'_>>,
) -> Result<()> {
    let mut iter = batch.compiled.into_iter();
    for pair in &batch.generated {
        let inline_cpu = iter.next().expect("inline outcome");
        let helper_cpu = iter.next().expect("helper outcome");
        let inline_res = inline_cpu.outcome;
        let helper_res = helper_cpu.outcome;
        report.refactor_pairs_checked += 1;

        let validator_rejected =
            inline_res.rejected_by_validator.is_some() || helper_res.rejected_by_validator.is_some();
        let spec_mismatch = !validator_rejected && !inline_cpu.expected.eq_outcomes(&helper_cpu.expected);
        let failing_pair = match (inline_res.disagreement, helper_res.disagreement) {
            (Some(d), _) => Some((&pair.inline_prog, d)),
            (None, Some(d)) => Some((&pair.helper_prog, d)),
            (None, None) => None,
        };
        if validator_rejected || spec_mismatch || failing_pair.is_some() {
            report.refactor_pair_disagreements += 1;
            if let Some((target_prog, d)) = failing_pair {
                let anvil_for_pair = if pair.use_anvil { shared_anvil_ctx } else { None };
                record_disagreement(
                    report,
                    config,
                    pair.pair_idx,
                    &format!("ref_fail_{}", pair.pair_idx),
                    "repro_refactor",
                    target_prog,
                    &d,
                    Fault::None,
                    anvil_for_pair,
                )?;
            }
        }
    }

    Ok(())
}

pub(crate) fn run_parallel_ordered<T: Sync, R: Send, F: Fn(&T) -> Result<R> + Sync>(
    items: &[T],
    f: F,
) -> Result<Vec<R>> {
    if items.is_empty() {
        return Ok(Vec::new());
    }
    let workers = std::thread::available_parallelism().map_or(4, usize::from).clamp(1, 16).min(items.len());
    if workers <= 1 {
        return items.iter().map(f).collect();
    }
    let next_idx = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<Result<R>>>> = (0..items.len()).map(|_| Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let i = next_idx.fetch_add(1, Ordering::Relaxed);
                    if i >= items.len() {
                        break;
                    }
                    let res = f(&items[i]);
                    *slots[i].lock().unwrap_or_else(|e| e.into_inner()) = Some(res);
                }
            });
        }
    });
    slots
        .into_iter()
        .map(|s| s.into_inner().unwrap_or_else(|e| e.into_inner()).expect("every batch item executed"))
        .collect()
}

/// Outcome of checking one RFC 0022 distinguishing case.
#[derive(Debug, Clone)]
pub struct DistinguishingCaseResult {
    /// Case name.
    pub name: String,
    /// Number of input vectors checked.
    pub vectors_checked: usize,
    /// Whether Anvil was executed for this case.
    pub ran_anvil: bool,
    /// Disagreement observed, if any.
    pub disagreement: Option<Disagreement>,
}

/// Runs all RFC 0022 distinguishing cases across independent spec, analysis, interpreter, Yul, and
/// optional `solc` + Anvil.
pub fn run_distinguishing_cases(
    run_anvil: bool,
    profile: solc::Profile,
    solc: Option<&Path>,
    anvil: Option<&Path>,
) -> Result<Vec<DistinguishingCaseResult>> {
    let cases: Vec<DistinguishingCase> = spec::distinguishing_cases();
    let solc_path = solc.unwrap_or_else(|| Path::new("solc"));
    let anvil_path = anvil.unwrap_or_else(|| Path::new("anvil"));
    if run_anvil {
        solc::check_version(solc_path)?;
    }
    let node = if run_anvil { Some(Node::start_without_tracing(anvil_path)?) } else { None };

    let mut prepared = Vec::with_capacity(cases.len());
    for (i, case) in cases.iter().enumerate() {
        for (inp, expected) in &case.vectors {
            let actual = case.program.eval(inp);
            if actual != *expected {
                bail!("distinguishing case `{}` spec mismatch: expected {expected:?}, got {actual:?}", case.name);
            }
        }
        let inputs: Vec<SpecInput> = case.vectors.iter().map(|(inp, _)| inp.clone()).collect();
        prepared.push((case, format!("distinguishing_{i}"), inputs));
    }

    let compiler = run_anvil.then_some(Compiler { solc: solc_path, profile });
    let mut compiled = run_parallel_ordered(&prepared, |(case, crate_name, inputs)| {
        exec::check_and_compile_cpu(&case.program, crate_name, inputs, Fault::None, compiler)
    })?;

    if let Some(n) = node.as_ref() {
        let mut anvil_items: Vec<(&SpecProgram, &str, &[SpecInput], &mut CpuCompiledOutcome)> = prepared
            .iter()
            .zip(compiled.iter_mut())
            .map(|((case, crate_name, inputs), cpu)| (&case.program, crate_name.as_str(), inputs.as_slice(), cpu))
            .collect();
        exec::run_anvil_batch(n, &mut anvil_items, true)?;
    }

    let mut out = Vec::with_capacity(cases.len());
    for ((case, _, inputs), cpu) in prepared.into_iter().zip(compiled) {
        out.push(DistinguishingCaseResult {
            name: case.name.clone(),
            vectors_checked: inputs.len(),
            ran_anvil: cpu.outcome.reached_anvil,
            disagreement: cpu.outcome.disagreement,
        });
    }
    Ok(out)
}

/// Result of one controlled fault-injection self-check (detect -> shrink -> save -> replay).
#[derive(Debug, Clone)]
pub struct FaultSelfCheckResult {
    /// Injected fault kind.
    pub fault: Fault,
    /// Layer where the fault was detected.
    pub layer: Layer,
    /// Disagreement classification observed.
    pub kind: DisagreementKind,
    /// AST size before shrinking.
    pub original_size: usize,
    /// AST size after shrinking.
    pub reduced_size: usize,
    /// Shrink checks executed.
    pub shrink_steps: usize,
    /// Standalone replay outcome after serializing and reloading the reproducer bundle.
    pub replay: ReplayResult,
    /// Path to saved reproducer JSON if `out_dir` was supplied.
    pub repro_path: Option<PathBuf>,
}

/// Runs controlled fault-injection self-checks for BOTH [`Fault::WrongResult`] and
/// [`Fault::WrongAdmission`], proving detection, strict shrinking, JSON serialization, and clean
/// standalone replay.
pub fn run_fault_self_check(
    run_anvil: bool,
    profile: solc::Profile,
    solc: Option<&Path>,
    anvil: Option<&Path>,
    out_dir: Option<&Path>,
) -> Result<Vec<FaultSelfCheckResult>> {
    let solc_path = solc.unwrap_or_else(|| Path::new("solc"));
    let anvil_path = anvil.unwrap_or_else(|| Path::new("anvil"));
    let node = if run_anvil { Some(Node::start_without_tracing(anvil_path)?) } else { None };
    let anvil_ctx = node.as_ref().map(|n| AnvilContext { compiler: Compiler { solc: solc_path, profile }, node: n });

    if let Some(dir) = out_dir {
        fs::create_dir_all(dir)?;
    }

    // Multi-step u8 program for WrongResult and helper-refactored mul/div word program for WrongAdmission,
    // so BOTH faults exercise real structural shrinking (`reduced_size < original_size`).
    let wrong_result_prog = SpecProgram::U8(U8Prog {
        fn_name: "add_chain".to_owned(),
        steps: vec![
            U8Step::AddConst { k: 3, const_on_rhs: false },
            U8Step::DeadConst { value: 77 },
            U8Step::Copy,
            U8Step::AddConst { k: 2, const_on_rhs: true },
        ],
    });
    let wrong_result_inputs = vec![SpecInput::U8(10), SpecInput::U8(250)];

    let cases = spec::distinguishing_cases();
    let wrong_admission_case = cases
        .iter()
        .find(|c| c.name == "word_mul_or_div_helper")
        .context("missing distinguishing case `word_mul_or_div_helper`")?;
    let wrong_admission_prog = wrong_admission_case.program.clone();
    let wrong_admission_inputs: Vec<SpecInput> = wrong_admission_case.vectors.iter().map(|(i, _)| i.clone()).collect();

    let jobs: [(&str, Fault, DisagreementKind, SpecProgram, Vec<SpecInput>); 2] = [
        (
            "selfcheck_wrong_result",
            Fault::WrongResult,
            DisagreementKind::WrongResult,
            wrong_result_prog,
            wrong_result_inputs,
        ),
        (
            "selfcheck_wrong_admission",
            Fault::WrongAdmission,
            DisagreementKind::WrongAdmission,
            wrong_admission_prog,
            wrong_admission_inputs,
        ),
    ];

    let mut results = Vec::with_capacity(2);
    for (idx, (crate_name, fault, expected_kind, prog, inputs)) in jobs.into_iter().enumerate() {
        let exec_res = exec::check_program(&prog, crate_name, &inputs, fault, anvil_ctx.as_ref())?;
        let Some(d) = exec_res.disagreement else {
            bail!("controlled fault self-check `{fault}` failed to trigger a disagreement");
        };
        if d.kind != expected_kind {
            bail!("controlled fault self-check `{fault}` produced {:?}, expected {expected_kind:?}", d.kind);
        }

        let shrunk = shrink_disagreement(&prog, &d, crate_name, fault, anvil_ctx.as_ref());
        let repro = Reproducer::from_shrink(0, idx, crate_name, profile, fault, &shrunk)?;

        let repro_path = if let Some(dir) = out_dir {
            let p = dir.join(format!("selfcheck_{}.json", fault.as_str()));
            repro.write_file(&p)?;
            Some(p)
        } else {
            None
        };

        // Round-trip through JSON to verify clean standalone deserialization.
        let json_str = serde_json::to_string_pretty(&repro.to_json())?;
        let parsed_val: Value = serde_json::from_str(&json_str)?;
        let reloaded = Reproducer::from_json(&parsed_val)?;

        // Replay using the standalone replay entry point (fresh Anvil when Layer::Anvil).
        let replay_res = repro::replay(&reloaded, Some(solc_path), Some(anvil_path))?;
        if !replay_res.reproduced {
            bail!(
                "controlled fault self-check `{fault}` failed to reproduce on standalone replay: {}",
                replay_res.detail
            );
        }

        results.push(FaultSelfCheckResult {
            fault,
            layer: shrunk.disagreement.layer,
            kind: shrunk.disagreement.kind,
            original_size: shrunk.original_size,
            reduced_size: shrunk.reduced_size,
            shrink_steps: shrunk.steps,
            replay: replay_res,
            repro_path,
        });
    }

    Ok(results)
}

/// Runs real Rattle source -> proof -> guard proof -> host execution -> Anvil on the provable
/// RFC 0022 distinguishing cases (`u8 x + 2`, inline word `mul/div`, and helper word `mul/div`).
pub fn run_distinguishing_rattle_cases(
    rattle_module: &Path,
    bazel: &Path,
    bazel_output_base: Option<&Path>,
    compiler: Compiler<'_>,
    anvil: &Path,
) -> Result<Vec<(String, RattleCheckResult)>> {
    solc::check_version(compiler.solc)?;
    let cases = spec::distinguishing_cases();
    let node = Node::start_without_tracing(anvil)?;
    let anvil_ctx = AnvilContext { compiler, node: &node };
    let inputs_per_case: Vec<Vec<SpecInput>> =
        cases.iter().map(|c| c.vectors.iter().map(|(i, _)| i.clone()).collect()).collect();
    let items: Vec<(&SpecProgram, String, &[SpecInput])> = cases
        .iter()
        .zip(&inputs_per_case)
        .enumerate()
        .map(|(idx, (case, inputs))| (&case.program, format!("diff_dc_rt_{idx}"), inputs.as_slice()))
        .collect();
    let results = exec::run_rattle_checked_batch(&items, rattle_module, bazel, bazel_output_base, &anvil_ctx)?;
    let mut out = Vec::new();
    for (case, maybe_res) in cases.into_iter().zip(results) {
        if let Some(res) = maybe_res {
            out.push((case.name, res));
        }
    }
    Ok(out)
}

fn shrink_disagreement(
    prog: &SpecProgram,
    initial: &Disagreement,
    crate_name: &str,
    fault: Fault,
    anvil_ctx: Option<&AnvilContext<'_>>,
) -> ShrinkResult {
    // RattleHost disagreements cannot be re-checked standalone without Bazel/Rattle; return unshrunk immediately.
    if initial.layer == Layer::RattleHost {
        let size = prog.ast_size();
        return ShrinkResult {
            original_size: size,
            reduced_size: size,
            steps: 0,
            program: prog.clone(),
            input: initial.input.clone(),
            disagreement: initial.clone(),
        };
    }

    let layer = initial.layer;
    let probe = initial.malformed_probe.clone();
    let mut anvil_cache: HashMap<String, (String, AbiFunction)> = HashMap::new();
    shrink::shrink(prog, &initial.input, initial, &mut |cand_p, cand_i| {
        if layer == Layer::Anvil
            && let Some(ctx) = anvil_ctx
        {
            let fp = cand_p.canonical_fingerprint();
            let (addr, entry) = match anvil_cache.entry(fp) {
                Entry::Occupied(e) => e.into_mut(),
                Entry::Vacant(v) => {
                    let deployed = exec::compile_and_deploy_anvil(cand_p, crate_name, fault, ctx).ok()?;
                    v.insert(deployed)
                }
            };
            exec::check_deployed_anvil_input(ctx.node, addr, entry, cand_p, cand_i, probe.as_deref()).ok().flatten()
        } else {
            exec::check_single_layer_with_probe(cand_p, crate_name, cand_i, layer, fault, anvil_ctx, probe.as_deref())
                .ok()
                .flatten()
        }
    })
}

#[allow(clippy::too_many_arguments)]
fn save_reproducer(
    seed: u64,
    program_index: usize,
    crate_name: &str,
    filename_prefix: &str,
    profile: solc::Profile,
    fault: Fault,
    shrunk: &ShrinkResult,
    out_dir: Option<&Path>,
) -> Result<ReproducerSummary> {
    let repro = Reproducer::from_shrink(seed, program_index, crate_name, profile, fault, shrunk)?;
    let path = if let Some(dir) = out_dir {
        let file = dir.join(format!(
            "{filename_prefix}_{program_index}_{}_{}.json",
            shrunk.disagreement.layer.as_str(),
            shrunk.disagreement.kind.as_str(),
        ));
        repro.write_file(&file)?;
        Some(file.display().to_string())
    } else {
        None
    };
    Ok(ReproducerSummary {
        path,
        program_index,
        failing_layer: shrunk.disagreement.layer,
        disagreement_kind: shrunk.disagreement.kind,
        fault,
        original_size: shrunk.original_size,
        reduced_size: shrunk.reduced_size,
        shrink_steps: shrunk.steps,
        reproducer: repro,
    })
}

fn build_untested_combinations(config: &CampaignConfig) -> Vec<String> {
    let mut items = vec![
        "Stateful contract plans (storage, mappings, events, constructors, external calls) — covered by SCENARIOS/test-deployments and Lean proofs, not this pure/word generator.".to_owned(),
        "Signed integer widths (i8..i128) and standalone u32/u64 MIR functions outside the word profile — unsupported by the translator validator.".to_owned(),
        "Wrapping and saturating arithmetic modes — rejected by the translator validator.".to_owned(),
        "Recursive or mutually recursive function call graphs — rejected by the translator validator.".to_owned(),
        "Word-profile programs exceeding analysis::MAX_PATHS (64 feasible paths).".to_owned(),
        "u16 branches outside RFC 0004's `(x - T) * M` piecewise shape in `mir::analysis::shape` and Rattle guard proofs (tested via interpreter, Yul, solc, and Anvil).".to_owned(),
        "Exhaustive u128/uint256 input enumeration (sampled via limb boundaries, program-derived constants, and seeded values).".to_owned(),
        "Programs outside `emit_rattle_crate`'s automatic-proof classes through real Rattle proofs (tested via synthetic MIR -> validator -> interpreter -> Yul -> solc -> Anvil).".to_owned(),
    ];
    if !config.run_anvil || config.anvil_limit == 0 {
        items.push("Local solc/Anvil bytecode execution was disabled for this campaign run.".to_owned());
    }
    if !config.run_rattle || config.rattle_limit == 0 {
        items.push(
            "Real Rattle source proof, guard proof, and host execution were disabled for this campaign run.".to_owned(),
        );
    }
    items
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fast_campaign_explores_distinct_programs_with_zero_disagreements() {
        let cfg = CampaignConfig {
            seed: 42,
            profile: solc::Profile::Default,
            count: 60,
            input_mode: InputMode::Fast,
            run_anvil: false,
            anvil_limit: 0,
            run_rattle: false,
            rattle_limit: 0,
            fault: Fault::None,
            out_dir: None,
            ..CampaignConfig::default()
        };
        let report = run_campaign(&cfg).expect("campaign");
        assert_eq!(report.distinct_valid, 60);
        assert_eq!(report.disagreements_found, 0);
        assert_eq!(report.refactor_pair_disagreements, 0);
        assert!(report.refactor_pairs_checked >= 3);
        assert!(report.features.branches > 0);
        assert!(report.features.nested_branches > 0);
        assert!(report.features.seq_branches > 0);
        assert!(report.features.tuples > 0);
        assert!(report.features.helper_calls > 0);
        assert!(report.features.helper_in_arm > 0);
        assert!(report.features.multi_output > 0);
        assert!(report.features.reordered_output > 0);
        assert!(!report.untested_combinations.is_empty());
        assert!(report.to_markdown().contains("## Untested Combinations"));
    }

    #[test]
    fn fault_self_check_detects_shrinks_and_replays_both_fault_kinds() {
        let dir = tempfile::tempdir().expect("tempdir");
        let results =
            run_fault_self_check(false, solc::Profile::Default, None, None, Some(dir.path())).expect("self check");
        assert_eq!(results.len(), 2);
        for res in &results {
            assert!(
                res.reduced_size < res.original_size,
                "expected {} to shrink strictly: {} -> {}",
                res.fault,
                res.original_size,
                res.reduced_size
            );
            assert!(res.replay.reproduced, "replay failed for {}", res.fault);
            assert!(res.repro_path.as_ref().is_some_and(|p| p.is_file()));
        }
    }

    #[test]
    fn distinguishing_cases_all_pass_without_anvil() {
        let results =
            run_distinguishing_cases(false, solc::Profile::Default, None, None).expect("distinguishing cases");
        assert_eq!(results.len(), 6);
        for r in &results {
            assert!(r.disagreement.is_none(), "case {} failed: {:?}", r.name, r.disagreement);
        }
    }
}
