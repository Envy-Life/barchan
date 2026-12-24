//! Multi-layer execution, model checking, controlled fault injection, and real Rattle pipeline
//! verification for RFC 0022 differential testing.

use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, anyhow, bail};
use num_bigint::BigUint;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::Value;

use crate::codegen;
use crate::codegen::abi::{Abi, AbiFunction, AbiType, word};
use crate::codegen::yul::object_name;
use crate::diff::emit::{self, EmittedContract, RattleCrateFiles};
use crate::diff::run_parallel_ordered;
use crate::diff::spec::{self, SpecInput, SpecOutcome, SpecProgram, WordAbiInput, WordProg, WordTy};
use crate::guard;
use crate::mir::analysis::{self, Expr, Guard, Model, Shape, WordPath};
use crate::mir::export::{self, CompilerHash, Export};
use crate::mir::interp::{interpret, interpret_all};
use crate::mir::ir::{BinOp, Function};
use crate::mir::validate::validate_export;
use crate::tools::anvil::{Node, Outcome, ReadAnswer, ReadQuery};
use crate::tools::bazel::Bazel;
use crate::tools::solc;
use crate::word::{from_limbs, limbs, parse_value, to_word};
use crate::wrapper::{Wrapper, WrapperFile};

/// Deterministic synthetic compiler hash used when lowering generated programs without Bazel/Rattle.
pub const SYNTHETIC_COMPILER_HASH: &str = "0123456789abcdef";

macro_rules! impl_str_enum {
    ($ty:ident, $label:literal, { $($variant:ident => $str:literal),+ $(,)? }) => {
        impl $ty {
            /// Stable lowercase identifier for JSON and CLI output.
            pub fn as_str(self) -> &'static str {
                match self {
                    $($ty::$variant => $str),+
                }
            }

            #[doc = concat!("Parses a [`", stringify!($ty), "`] from its stable string representation.")]
            pub fn parse(s: &str) -> Result<Self> {
                match s {
                    $($str => Ok($ty::$variant),)+
                    other => bail!("unknown {} `{other}`", $label),
                }
            }

            #[doc = concat!("Parses a JSON string field into a [`", stringify!($ty), "`].")]
            pub fn from_json(v: &Value) -> Result<Self> {
                let s = v.as_str().ok_or_else(|| anyhow!("expected {} string", $label))?;
                Self::parse(s)
            }
        }

        impl fmt::Display for $ty {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(self.as_str())
            }
        }

        impl Serialize for $ty {
            fn serialize<S: Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
                serializer.serialize_str(self.as_str())
            }
        }

        impl<'de> Deserialize<'de> for $ty {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
                let s = String::deserialize(deserializer)?;
                $ty::parse(&s).map_err(serde::de::Error::custom)
            }
        }
    };
}

/// Execution layer at which a disagreement was detected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Layer {
    /// Static admission analysis (`mir::analysis::model`).
    Analysis,
    /// MIR interpreter (`mir::interp`).
    Interpreter,
    /// Deployed EVM bytecode on local Anvil (`codegen` -> `solc` -> `anvil`).
    Anvil,
    /// Real Rattle source proof, guard proof, and host interpreter execution.
    RattleHost,
}

impl_str_enum!(Layer, "layer", {
    Analysis => "analysis",
    Interpreter => "interpreter",
    Anvil => "anvil",
    RattleHost => "rattle-host",
});

/// Classification of an observed semantic disagreement against [`SpecProgram::eval`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DisagreementKind {
    /// Both specification and layer returned (or reverted with mismatched data), with differing values.
    WrongResult,
    /// One side returned a value while the other reverted.
    WrongAdmission,
}

impl_str_enum!(DisagreementKind, "disagreement kind", {
    WrongResult => "wrong-result",
    WrongAdmission => "wrong-admission",
});

/// Opt-in controlled fault injected during disposable differential self-checks.
///
/// Production code generation (`src/codegen/`) is never modified; faults are applied only to
/// disposable differential runs inside this module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum Fault {
    /// Normal execution with no injected fault.
    #[default]
    None,
    /// Perturbs a returned output word while keeping admission unchanged.
    WrongResult,
    /// Mutates a strict-operation guard (or admission decision) so admission disagrees with the spec.
    WrongAdmission,
}

impl_str_enum!(Fault, "fault", {
    None => "none",
    WrongResult => "wrong-result",
    WrongAdmission => "wrong-admission",
});

/// Concrete witness of a disagreement between [`SpecProgram::eval`] and an execution layer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Disagreement {
    /// Layer that disagreed with the independent specification.
    pub layer: Layer,
    /// Whether the disagreement is a wrong return value or a wrong admission decision.
    pub kind: DisagreementKind,
    /// Concrete input that triggered the disagreement.
    pub input: SpecInput,
    /// Independently computed expected outcome.
    pub expected: SpecOutcome,
    /// Outcome observed at `layer`.
    pub observed: SpecOutcome,
    /// Human-readable diagnostic describing the mismatch.
    pub detail: String,
    /// Name of the malformed-call probe if this disagreement was detected by malformed-call checking.
    pub malformed_probe: Option<String>,
}

/// Per-program execution summary across synthetic MIR, analysis, interpreter, and optional Anvil layers.
#[derive(Debug, Clone)]
pub struct ExecOutcome {
    /// Emitted MIR and optional contract plan, if lowering succeeded.
    pub emitted: Option<EmittedContract>,
    /// Whether `mir::validate::validate_export` accepted the emitted export.
    pub reached_validator: bool,
    /// Diagnostic if `emit_mir`, `export::parse`, or `validate_export` rejected the program.
    pub rejected_by_validator: Option<String>,
    /// Whether `mir::analysis::model` succeeded on every exported function.
    pub reached_analysis: bool,
    /// Diagnostic if `mir::analysis::model` intentionally declined to model the program (e.g. non-piecewise u16).
    pub rejected_by_analysis: Option<String>,
    /// Whether the MIR interpreter evaluated all test inputs.
    pub reached_interp: bool,
    /// Whether `codegen::contract` generated ABI and Yul.
    pub reached_yul: bool,
    /// Whether `solc` compiled the Yul to EVM bytecode.
    pub reached_solc: bool,
    /// Whether the compiled bytecode was deployed and executed on Anvil.
    pub reached_anvil: bool,
    /// Number of concrete inputs checked.
    pub inputs_checked: usize,
    /// First disagreement encountered, if any.
    pub disagreement: Option<Disagreement>,
}

type MalformedProbe = (&'static str, Vec<u8>, u64);

/// Precomputed independent specification outcomes, using a zero-allocation scalar representation
/// for single-word `u8`/`u16` programs and falling back to [`SpecOutcome`] for multi-word programs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ExpectedOutcomes {
    Scalar(Vec<Option<u16>>),
    General(Vec<SpecOutcome>),
}

impl ExpectedOutcomes {
    pub(crate) fn empty() -> Self {
        Self::General(Vec::new())
    }

    pub(crate) fn compute(prog: &SpecProgram, inputs: &[SpecInput]) -> Self {
        match prog {
            SpecProgram::U8(p) => Self::Scalar(
                inputs
                    .iter()
                    .map(|inp| match inp {
                        SpecInput::U8(x) => spec::eval_u8_scalar(p, *x).map(u16::from),
                        _ => None,
                    })
                    .collect(),
            ),
            SpecProgram::U16(p) => Self::Scalar(
                inputs
                    .iter()
                    .map(|inp| match inp {
                        SpecInput::U16(x) => spec::eval_u16_scalar(p, *x),
                        _ => None,
                    })
                    .collect(),
            ),
            SpecProgram::Word(_) => Self::General(inputs.iter().map(|inp| prog.eval(inp)).collect()),
        }
    }

    #[inline]
    pub(crate) fn is_admitted(&self, idx: usize) -> bool {
        match self {
            Self::Scalar(v) => v[idx].is_some(),
            Self::General(v) => matches!(v[idx], SpecOutcome::Return(_)),
        }
    }

    pub(crate) fn get(&self, idx: usize) -> SpecOutcome {
        match self {
            Self::Scalar(v) => scalar_to_spec_outcome(v[idx]),
            Self::General(v) => v[idx].clone(),
        }
    }

    pub(crate) fn as_scalar(&self) -> Option<&[Option<u16>]> {
        match self {
            Self::Scalar(v) => Some(v),
            Self::General(_) => None,
        }
    }

    fn len(&self) -> usize {
        match self {
            Self::Scalar(v) => v.len(),
            Self::General(v) => v.len(),
        }
    }

    pub(crate) fn eq_outcomes(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Scalar(a), Self::Scalar(b)) => a == b,
            (Self::General(a), Self::General(b)) => a == b,
            _ => self.len() == other.len() && (0..self.len()).all(|i| self.get(i) == other.get(i)),
        }
    }
}

fn scalar_to_spec_outcome(v: Option<u16>) -> SpecOutcome {
    match v {
        Some(n) => SpecOutcome::Return(vec![n.to_string()]),
        None => SpecOutcome::Revert,
    }
}

/// Compiled contract artifact ready for batched Anvil deployment and execution.
#[derive(Debug, Clone)]
pub struct CompiledAnvilTarget {
    /// Primary ABI endpoint of the compiled contract.
    pub entry: AbiFunction,
    /// Creation bytecode produced by `solc`.
    pub creation: Vec<u8>,
    /// Expected deployed runtime bytecode produced by `solc`.
    pub runtime: Vec<u8>,
    /// Pre-encoded ABI calldata for each test input (computed during the parallel CPU phase).
    pub(crate) calldatas: Vec<Vec<u8>>,
    /// Pre-built malformed-call probes for the contract, when applicable.
    pub(crate) malformed: Option<[MalformedProbe; 4]>,
}

/// Output of the thread-safe CPU phase [`check_and_compile_cpu`]: emit, parse, validate,
/// analysis, MIR interpreter, Yul codegen, and optional `solc` compilation.
#[derive(Debug, Clone)]
pub struct CpuCompiledOutcome {
    /// Execution summary populated through Yul (and `solc` when compiled).
    pub outcome: ExecOutcome,
    /// Precomputed independent specification expectations for each input.
    pub(crate) expected: ExpectedOutcomes,
    /// Compiled EVM bytecode ready for Anvil deployment, if `solc` was requested and no earlier
    /// layer rejected or disagreed.
    pub compiled: Option<CompiledAnvilTarget>,
}

/// Result of running a provable [`SpecProgram`] through the real Rattle proof, export, guard proof,
/// host interpreter, and Anvil pipeline.
#[derive(Debug, Clone)]
pub struct RattleCheckResult {
    /// Whether Rattle proved the generated source crate and exported verified MIR.
    pub source_proved: bool,
    /// Whether Rattle proved the generated EVM guard crate.
    pub guard_proved: bool,
    /// Number of admitted inputs verified in Rattle's host interpreter.
    pub host_inputs_checked: usize,
    /// Number of admitted + reverting inputs verified on Anvil from the real Rattle export.
    pub anvil_inputs_checked: usize,
    /// Disagreement found during the real Rattle pipeline run, if any.
    pub disagreement: Option<Disagreement>,
}

/// The pinned `solc` and the profile that lowers and compiles a program's contract.
#[derive(Clone, Copy)]
pub struct Compiler<'a> {
    /// Path to pinned `solc`.
    pub solc: &'a Path,
    /// The profile, which selects both Barchan's lowering and solc's settings.
    pub profile: solc::Profile,
}

/// Context for running the optional Anvil execution layer on a shared disposable node.
pub struct AnvilContext<'a> {
    /// The compiler of the deployed contracts.
    pub compiler: Compiler<'a>,
    /// Running disposable Anvil node.
    pub node: &'a Node,
}

fn compile_yul_target(
    export_crate_name: &str,
    crate_name: &str,
    abi: Abi,
    yul: &str,
    fault: Fault,
    compiler: Compiler<'_>,
) -> Result<CompiledAnvilTarget> {
    let mutated_yul = inject_yul_fault(yul, fault);
    let obj = object_name(export_crate_name);
    let file_name = format!("{export_crate_name}.yul");
    let compiled = solc::compile(compiler.solc, &file_name, &obj, &mutated_yul, compiler.profile)?;
    let entry = abi
        .functions
        .into_iter()
        .next()
        .ok_or_else(|| anyhow!("generated contract `{crate_name}` has no ABI endpoint"))?;
    Ok(CompiledAnvilTarget {
        entry,
        creation: compiled.creation,
        runtime: compiled.runtime,
        calldatas: Vec::new(),
        malformed: None,
    })
}

fn deploy_validated_anvil(
    node: &Node,
    crate_name: &str,
    compiled: &CompiledAnvilTarget,
) -> Result<(String, AbiFunction)> {
    let (address, installed) = node.deploy(&compiled.creation)?;
    if installed != compiled.runtime {
        bail!(
            "deployed runtime mismatch for `{crate_name}`: expected {} bytes, got {}",
            compiled.runtime.len(),
            installed.len()
        );
    }
    Ok((address, compiled.entry.clone()))
}

/// Thread-safe CPU phase of program verification: emit, parse, validate, analysis, interpreter,
/// Yul lowering, and optional `solc` compilation. Without a compiler the lowering is the default profile's.
pub fn check_and_compile_cpu(
    prog: &SpecProgram,
    crate_name: &str,
    inputs: &[SpecInput],
    fault: Fault,
    compiler: Option<Compiler<'_>>,
) -> Result<CpuCompiledOutcome> {
    let mut outcome = ExecOutcome {
        emitted: None,
        reached_validator: false,
        rejected_by_validator: None,
        reached_analysis: false,
        rejected_by_analysis: None,
        reached_interp: false,
        reached_yul: false,
        reached_solc: false,
        reached_anvil: false,
        inputs_checked: inputs.len(),
        disagreement: None,
    };

    // 1. Emit, parse, and validate.
    let emitted = match emit::emit_mir(prog, crate_name, SYNTHETIC_COMPILER_HASH) {
        Ok(e) => e,
        Err(err) => {
            outcome.rejected_by_validator = Some(format!("emit_mir failed: {err:#}"));
            return Ok(CpuCompiledOutcome { outcome, expected: ExpectedOutcomes::empty(), compiled: None });
        }
    };
    let export = match export::parse(&emitted.mir_text) {
        Ok(exp) => exp,
        Err(err) => {
            outcome.emitted = Some(emitted);
            outcome.rejected_by_validator = Some(format!("export::parse failed: {err:#}"));
            return Ok(CpuCompiledOutcome { outcome, expected: ExpectedOutcomes::empty(), compiled: None });
        }
    };
    if let Err(err) = validate_export(&export) {
        outcome.emitted = Some(emitted);
        outcome.rejected_by_validator = Some(format!("validate_export failed: {err:#}"));
        return Ok(CpuCompiledOutcome { outcome, expected: ExpectedOutcomes::empty(), compiled: None });
    }
    outcome.reached_validator = true;

    let wrapper = match &emitted.plan_json {
        Some(plan_text) => match Wrapper::parse(plan_text.as_bytes()) {
            Ok(w) => Some(w),
            Err(err) => {
                outcome.emitted = Some(emitted);
                outcome.rejected_by_validator = Some(format!("Wrapper::parse failed: {err:#}"));
                return Ok(CpuCompiledOutcome { outcome, expected: ExpectedOutcomes::empty(), compiled: None });
            }
        },
        None => None,
    };

    // Precompute independent expectations and decoded word limbs once for every input.
    let expected = ExpectedOutcomes::compute(prog, inputs);
    let word_limbs = predecode_word_limbs(prog, inputs);

    // 2. Analysis admission check (`Layer::Analysis`).
    match check_analysis_layer(prog, &export, inputs, &expected, &word_limbs) {
        AnalysisStatus::Applicable(None) => {
            outcome.reached_analysis = true;
        }
        AnalysisStatus::Applicable(Some(d)) => {
            outcome.reached_analysis = true;
            outcome.emitted = Some(emitted);
            outcome.disagreement = Some(d);
            return Ok(CpuCompiledOutcome { outcome, expected, compiled: None });
        }
        AnalysisStatus::NotApplicable(reason) => {
            outcome.rejected_by_analysis = Some(reason);
        }
    }

    // 3. MIR interpreter check (`Layer::Interpreter`).
    // When Anvil is disabled, inject opt-in faults at the interpreter layer so fast tests exercise
    // detection, shrinking and replay without needing external binaries.
    let interp_fault = if compiler.is_none() { fault } else { Fault::None };
    outcome.reached_interp = true;
    if let Some(d) = check_interpreter_layer(prog, &export, inputs, &expected, &word_limbs, interp_fault) {
        outcome.emitted = Some(emitted);
        outcome.disagreement = Some(d);
        return Ok(CpuCompiledOutcome { outcome, expected, compiled: None });
    }

    // 4. Lower to ABI + Yul (always checked even when Anvil is skipped!).
    let profile = compiler.map_or(solc::Profile::Default, |c| c.profile);
    let (abi, yul) = codegen::contract(&export, wrapper.as_ref(), profile)
        .with_context(|| format!("codegen::contract failed for `{crate_name}`"))?;
    outcome.reached_yul = true;

    // 5. Optional solc compilation + parallel calldata & malformed-probe pre-encoding.
    let compiled = if let Some(compiler) = compiler {
        let mut target = compile_yul_target(&export.crate_name, crate_name, abi, &yul, fault, compiler)?;
        outcome.reached_solc = true;
        let selector = target.entry.selector();
        target.calldatas = encode_anvil_calldatas(selector, prog, inputs, &word_limbs)?;
        if fault == Fault::None
            && let Some(first_data) = target.calldatas.first()
        {
            target.malformed = Some(build_malformed_probes(selector, first_data));
        }
        Some(target)
    } else {
        None
    };

    outcome.emitted = Some(emitted);
    Ok(CpuCompiledOutcome { outcome, expected, compiled })
}

/// Checks `prog` across emit, parse, validate, analysis, interpreter, Yul, and optional `solc` + Anvil
/// on all `inputs`.
pub fn check_program(
    prog: &SpecProgram,
    crate_name: &str,
    inputs: &[SpecInput],
    fault: Fault,
    anvil: Option<&AnvilContext<'_>>,
) -> Result<ExecOutcome> {
    let mut cpu = check_and_compile_cpu(prog, crate_name, inputs, fault, anvil.map(|a| a.compiler))?;
    if let Some(anvil_ctx) = anvil
        && let Some(target) = &cpu.compiled
    {
        let (address, _) = deploy_validated_anvil(anvil_ctx.node, crate_name, target)?;
        cpu.outcome.reached_anvil = true;
        let malformed = if fault == Fault::None { target.malformed.as_ref().map(|p| p.as_slice()) } else { None };
        if let Some(d) =
            check_anvil_calldatas(anvil_ctx.node, &address, prog, inputs, &cpu.expected, &target.calldatas, malformed)?
        {
            cpu.outcome.disagreement = Some(d);
        }
    }
    Ok(cpu.outcome)
}

struct AnvilBatchJob<'a> {
    prog: &'a SpecProgram,
    crate_name: &'a str,
    inputs: &'a [SpecInput],
    expected: &'a ExpectedOutcomes,
    creation: &'a [u8],
    runtime: &'a [u8],
    calldatas: &'a [Vec<u8>],
    malformed: Option<&'a [MalformedProbe]>,
}

fn execute_anvil_batch(node: &Node, jobs: &[AnvilBatchJob<'_>]) -> Result<Vec<Option<Disagreement>>> {
    if jobs.is_empty() {
        return Ok(Vec::new());
    }

    let creations: Vec<&[u8]> = jobs.iter().map(|j| j.creation).collect();
    let deployed = node.deploy_batch(&creations)?;

    let mut addresses = Vec::with_capacity(jobs.len());
    let mut total_queries = 0usize;
    for (job, (address, installed)) in jobs.iter().zip(deployed) {
        if installed != job.runtime {
            bail!(
                "deployed runtime mismatch for `{}`: expected {} bytes, got {}",
                job.crate_name,
                job.runtime.len(),
                installed.len()
            );
        }
        total_queries += job.calldatas.len() + job.malformed.map_or(0, <[MalformedProbe]>::len);
        addresses.push(address);
    }

    let mut queries = Vec::with_capacity(total_queries);
    for (job, address) in jobs.iter().zip(&addresses) {
        for data in job.calldatas {
            queries.push(ReadQuery::Call { to: address, data: data.as_slice(), value_wei: 0 });
        }
        if let Some(probes) = job.malformed {
            for (_, data, value_wei) in probes {
                queries.push(ReadQuery::Call { to: address, data: data.as_slice(), value_wei: *value_wei });
            }
        }
    }

    let outcomes: Vec<Outcome> = node
        .read_batch(&queries)?
        .into_iter()
        .map(|a| match a {
            ReadAnswer::Call(o) => o,
            ReadAnswer::Storage(_) => unreachable!("only call queries were sent"),
        })
        .collect();

    let mut cursor = 0usize;
    let mut disagreements = Vec::with_capacity(jobs.len());
    for job in jobs {
        let normal_end = cursor + job.calldatas.len();
        let normal_outcomes = &outcomes[cursor..normal_end];
        cursor = normal_end;

        let malformed_outcomes = job.malformed.map(|probes| {
            let end = cursor + probes.len();
            let slice = &outcomes[cursor..end];
            cursor = end;
            slice
        });

        let mut disagreement = check_anvil_outcomes(job.prog, job.inputs, job.expected, normal_outcomes);
        if disagreement.is_none()
            && let (Some(probes), Some(m_out)) = (job.malformed, malformed_outcomes)
        {
            disagreement = check_malformed_outcomes(probes, m_out, &job.inputs[0], None);
        }
        disagreements.push(disagreement);
    }

    Ok(disagreements)
}

/// Deploys all compiled contracts in `items` via [`Node::deploy_batch`], executes every normal
/// input and optional malformed-call probe across the batch in a single [`Node::read_batch`], and
/// updates each item's [`ExecOutcome`] in exact ascending order.
pub fn run_anvil_batch(
    node: &Node,
    items: &mut [(&SpecProgram, &str, &[SpecInput], &mut CpuCompiledOutcome)],
    check_malformed: bool,
) -> Result<()> {
    let active: Vec<usize> =
        items.iter().enumerate().filter_map(|(i, it)| it.3.compiled.is_some().then_some(i)).collect();
    if active.is_empty() {
        return Ok(());
    }

    // Populate calldatas/probes only if not already pre-encoded during the parallel CPU phase.
    for &i in &active {
        let (prog, _, inputs, cpu) = &mut items[i];
        let target = cpu.compiled.as_mut().expect("active");
        let selector = target.entry.selector();
        if target.calldatas.len() != inputs.len() {
            target.calldatas = encode_anvil_calldatas(selector, prog, inputs, &[])?;
        }
        if check_malformed
            && target.malformed.is_none()
            && let Some(first_data) = target.calldatas.first()
        {
            target.malformed = Some(build_malformed_probes(selector, first_data));
        }
    }

    let jobs: Vec<AnvilBatchJob<'_>> = active
        .iter()
        .map(|&i| {
            let (prog, crate_name, inputs, ref cpu) = items[i];
            let target = cpu.compiled.as_ref().expect("active");
            AnvilBatchJob {
                prog,
                crate_name,
                inputs,
                expected: &cpu.expected,
                creation: &target.creation,
                runtime: &target.runtime,
                calldatas: &target.calldatas,
                malformed: if check_malformed { target.malformed.as_ref().map(|p| p.as_slice()) } else { None },
            }
        })
        .collect();

    let disagreements = execute_anvil_batch(node, &jobs)?;
    for (&i, disagreement) in active.iter().zip(disagreements) {
        items[i].3.outcome.reached_anvil = true;
        if let Some(d) = disagreement {
            items[i].3.outcome.disagreement = Some(d);
        }
    }

    Ok(())
}

/// Checks a single `(prog, input)` at a specific `layer` using `fault`, returning any disagreement.
///
/// Used by both [`crate::diff::shrink`] and [`crate::diff::repro::replay`].
pub fn check_single_layer(
    prog: &SpecProgram,
    crate_name: &str,
    input: &SpecInput,
    layer: Layer,
    fault: Fault,
    anvil: Option<&AnvilContext<'_>>,
) -> Result<Option<Disagreement>> {
    check_single_layer_with_probe(prog, crate_name, input, layer, fault, anvil, None)
}

/// Checks a single `(prog, input)` at a specific `layer` using `fault` and an optional
/// malformed-call probe name (for [`Layer::Anvil`] malformed-call shrink/replay).
pub fn check_single_layer_with_probe(
    prog: &SpecProgram,
    crate_name: &str,
    input: &SpecInput,
    layer: Layer,
    fault: Fault,
    anvil: Option<&AnvilContext<'_>>,
    malformed_probe: Option<&str>,
) -> Result<Option<Disagreement>> {
    let emitted = emit::emit_mir(prog, crate_name, SYNTHETIC_COMPILER_HASH)?;
    let export = export::parse(&emitted.mir_text)?;
    validate_export(&export)?;
    let wrapper = emitted.plan_json.as_deref().map(|s| Wrapper::parse(s.as_bytes())).transpose()?;
    let inputs = [input.clone()];
    let expected = ExpectedOutcomes::compute(prog, &inputs);
    let word_limbs = predecode_word_limbs(prog, &inputs);

    match layer {
        Layer::Analysis => match check_analysis_layer(prog, &export, &inputs, &expected, &word_limbs) {
            AnalysisStatus::Applicable(d) => Ok(d),
            AnalysisStatus::NotApplicable(_) => Ok(None),
        },
        Layer::Interpreter => Ok(check_interpreter_layer(prog, &export, &inputs, &expected, &word_limbs, fault)),
        Layer::Anvil => {
            let anvil_ctx = anvil.ok_or_else(|| anyhow!("Anvil context is required to execute Layer::Anvil"))?;
            let (abi, yul) = codegen::contract(&export, wrapper.as_ref(), anvil_ctx.compiler.profile)?;
            let target = compile_yul_target(&export.crate_name, crate_name, abi, &yul, fault, anvil_ctx.compiler)?;
            let (address, entry) = deploy_validated_anvil(anvil_ctx.node, crate_name, &target)?;
            check_deployed_anvil_input(anvil_ctx.node, &address, &entry, prog, input, malformed_probe)
        }
        Layer::RattleHost => {
            bail!(
                "standalone replay of layer `rattle-host` requires Bazel/Rattle; use `barchan diff --rattle-limit` to re-run Rattle host checks"
            )
        }
    }
}

/// Compiles `prog` with `fault` and deploys it once to Anvil, returning `(address, entry)` for
/// cached repeated input checks during shrinking.
pub(crate) fn compile_and_deploy_anvil(
    prog: &SpecProgram,
    crate_name: &str,
    fault: Fault,
    anvil_ctx: &AnvilContext<'_>,
) -> Result<(String, AbiFunction)> {
    let emitted = emit::emit_mir(prog, crate_name, SYNTHETIC_COMPILER_HASH)?;
    let export = export::parse(&emitted.mir_text)?;
    validate_export(&export)?;
    let wrapper = emitted.plan_json.as_deref().map(|s| Wrapper::parse(s.as_bytes())).transpose()?;
    let (abi, yul) = codegen::contract(&export, wrapper.as_ref(), anvil_ctx.compiler.profile)?;
    let target = compile_yul_target(&export.crate_name, crate_name, abi, &yul, fault, anvil_ctx.compiler)?;
    deploy_validated_anvil(anvil_ctx.node, crate_name, &target)
}

/// Checks a single `input` (or specific `malformed_probe`) against an already-deployed contract.
pub(crate) fn check_deployed_anvil_input(
    node: &Node,
    address: &str,
    entry: &AbiFunction,
    prog: &SpecProgram,
    input: &SpecInput,
    malformed_probe: Option<&str>,
) -> Result<Option<Disagreement>> {
    if let Some(probe) = malformed_probe {
        let first_data = encode_calldata(entry.selector(), prog, input)?;
        check_anvil_malformed_calls(node, address, entry.selector(), &first_data, input, Some(probe))
    } else {
        let inputs = [input.clone()];
        let expected = ExpectedOutcomes::compute(prog, &inputs);
        check_anvil_layer(node, address, entry, prog, &inputs, &expected, false)
    }
}

// ---------------------------------------------------------------------------
// Real Rattle Pipeline Verification (Batched Bazel + Parallel solc + Batched Anvil)
// ---------------------------------------------------------------------------

enum RattleTablePlan {
    None,
    ExhaustivePure {
        target: String,
        max_in: u128,
    },
    SampledPure {
        target: String,
        admitted_rows: Vec<Vec<u128>>,
    },
    Word {
        target: String,
        admitted_entries: Vec<(usize, Vec<u128>)>,
        entry_rows: Vec<Vec<u128>>,
        extra_rows: Vec<Vec<u128>>,
    },
}

/// Input item for [`prepare_rattle_checked_batch`], allowing callers to pass already-emitted
/// [`RattleCrateFiles`] so crate emission is not duplicated.
pub(crate) struct RattleBatchInput<'a> {
    pub(crate) prog: &'a SpecProgram,
    pub(crate) crate_name: &'a str,
    pub(crate) inputs: &'a [SpecInput],
    pub(crate) emitted: Option<&'a RattleCrateFiles>,
}

struct PreparedRattleItem {
    item_idx: usize,
    crate_name: String,
    expected: ExpectedOutcomes,
    result: RattleCheckResult,
    compiled: Option<CompiledAnvilTarget>,
}

/// Output of Phase A ([`prepare_rattle_checked_batch`]): real Rattle source proof, guard proof,
/// host table verification, Yul lowering, parallel `solc` compilation, and pre-encoded Anvil
/// calldatas, ready for Phase B ([`finish_rattle_checked_batch`]) on an Anvil [`Node`].
pub(crate) struct PreparedRattleBatch {
    total_items: usize,
    prepared: Vec<PreparedRattleItem>,
    // Drop order matters: remove generated packages while the lock file is still held.
    _cleanup: CleanupDirs,
    _lock: Option<fs::File>,
}

/// Phase A of the batched real-Rattle pipeline (thread-safe, no Anvil [`Node`] access):
/// writes packages, runs Bazel #1 (`:evm`), validates/models/writes guards & tables, runs Bazel #2
/// (`:proved` + `:table`), checks host tables, lowers to Yul, and compiles with parallel `solc`
/// plus calldata pre-encoding.
pub(crate) fn prepare_rattle_checked_batch(
    items: &[RattleBatchInput<'_>],
    rattle_module: &Path,
    bazel_program: &Path,
    bazel_output_base: Option<&Path>,
    compiler: Compiler<'_>,
) -> Result<PreparedRattleBatch> {
    if items.is_empty() {
        return Ok(PreparedRattleBatch {
            total_items: 0,
            prepared: Vec::new(),
            _cleanup: CleanupDirs(Vec::new()),
            _lock: None,
        });
    }

    let owned_emitted: Vec<Option<RattleCrateFiles>> = items
        .iter()
        .map(|item| {
            if item.emitted.is_some() { None } else { emit::emit_rattle_crate(item.prog, item.crate_name, item.inputs) }
        })
        .collect();
    let emitted_refs: Vec<Option<&RattleCrateFiles>> =
        items.iter().zip(&owned_emitted).map(|(item, owned)| item.emitted.or(owned.as_ref())).collect();

    let eligible_indices: Vec<usize> =
        emitted_refs.iter().enumerate().filter_map(|(idx, f)| f.is_some().then_some(idx)).collect();
    if eligible_indices.is_empty() {
        return Ok(PreparedRattleBatch {
            total_items: items.len(),
            prepared: Vec::new(),
            _cleanup: CleanupDirs(Vec::new()),
            _lock: None,
        });
    }

    let bazel = Bazel::new(rattle_module.to_path_buf(), bazel_program.to_path_buf())
        .with_output_base(bazel_output_base.map(Path::to_path_buf));
    bazel.preflight()?;
    let pin_path = rattle_module.join("COMPILER_HASH");
    let pin = CompilerHash::read_pin(&pin_path)?;

    let lock = guard::lock_generated(rattle_module)?;
    let mut cleanup_dirs = Vec::with_capacity(eligible_indices.len() * 3);
    for &idx in &eligible_indices {
        let crate_name = items[idx].crate_name;
        cleanup_dirs.push(rattle_module.join("gen").join(format!("{crate_name}_evm_table")));
        cleanup_dirs.push(rattle_module.join("gen").join(format!("{crate_name}_evm_guard")));
        cleanup_dirs.push(rattle_module.join("gen").join(crate_name));
    }
    let cleanup = CleanupDirs(cleanup_dirs);

    // 1. Write all eligible Rattle packages under `rattle/gen/<crate_name>/` and load wrappers.
    let mut export_targets = Vec::with_capacity(eligible_indices.len());
    let mut wrappers: Vec<Option<WrapperFile>> = Vec::with_capacity(eligible_indices.len());
    for &idx in &eligible_indices {
        let crate_name = items[idx].crate_name;
        let files = emitted_refs[idx].expect("eligible");
        let pkg_dir = rattle_module.join("gen").join(crate_name);
        let expected: BTreeMap<PathBuf, Vec<u8>> =
            files.files.iter().map(|(rel, content)| (PathBuf::from(rel), content.as_bytes().to_vec())).collect();
        crate::project::sync_tree(&pkg_dir, &expected)?;
        wrappers.push(Wrapper::load(&pkg_dir).with_context(|| format!("in gen/{crate_name}"))?);
        export_targets.push(format!("//gen/{crate_name}:evm"));
    }

    // 2. Build & prove ALL `:evm` targets in ONE Bazel invocation.
    let export_outputs_map = bazel.build_outputs_many(&export_targets, &["export"])?;

    struct StagedRattleItem {
        item_idx: usize,
        export: Export,
        wrapper: Option<WrapperFile>,
        expected: ExpectedOutcomes,
        word_limbs: Vec<Option<Vec<u128>>>,
        guard_target: String,
        table_plan: RattleTablePlan,
        result: RattleCheckResult,
    }

    let mut staged = Vec::with_capacity(eligible_indices.len());
    let mut second_batch_targets = Vec::with_capacity(eligible_indices.len() * 2);
    let mut has_any_table = false;

    // 3. Parse/validate/model all exports, write all guard + host-table crates.
    for ((&item_idx, export_target), wrapper) in eligible_indices.iter().zip(&export_targets).zip(wrappers) {
        let input_item = &items[item_idx];
        let prog = input_item.prog;
        let crate_name = input_item.crate_name;
        let inputs = input_item.inputs;
        let files = emitted_refs[item_idx].expect("eligible");
        let export_outputs = export_outputs_map
            .get(export_target)
            .with_context(|| format!("missing BEP outputs for {export_target}"))?;
        let export_path = Bazel::single_output(export_outputs, export_target, "export")?;
        let export_text =
            fs::read_to_string(&export_path).with_context(|| format!("could not read {}", export_path.display()))?;
        let export = export::parse(&export_text)?;
        export.require_compiler(&pin, &pin_path)?;
        validate_export(&export)?;

        let models = analysis::models(&export.functions)?;
        let g = guard::guard_crate(&export, &models);
        g.write(rattle_module)?;
        let guard_target = format!("{}:proved", g.package());
        second_batch_targets.push(guard_target.clone());

        let expected = ExpectedOutcomes::compute(prog, inputs);
        let word_limbs = predecode_word_limbs(prog, inputs);
        let mut result = RattleCheckResult {
            source_proved: true,
            guard_proved: false,
            host_inputs_checked: 0,
            anvil_inputs_checked: 0,
            disagreement: None,
        };

        let table_plan = if !files.has_contract {
            prepare_rattle_pure_table(crate_name, inputs, &expected, &export, &models, rattle_module, &mut result)?
        } else if let SpecProgram::Word(wp) = prog {
            prepare_rattle_word_table(wp, inputs, &expected, &word_limbs, &export, rattle_module, &mut result)?
        } else {
            RattleTablePlan::None
        };

        match &table_plan {
            RattleTablePlan::ExhaustivePure { target, .. }
            | RattleTablePlan::SampledPure { target, .. }
            | RattleTablePlan::Word { target, .. } => {
                second_batch_targets.push(target.clone());
                has_any_table = true;
            }
            RattleTablePlan::None => {}
        }

        staged.push(StagedRattleItem {
            item_idx,
            export,
            wrapper,
            expected,
            word_limbs,
            guard_target,
            table_plan,
            result,
        });
    }

    // 4. Build ALL guard proofs AND host tables together in ONE Bazel invocation.
    let second_groups: &[&str] = if has_any_table { &["theorem", "table"] } else { &["theorem"] };
    let second_outputs_map = bazel.build_outputs_many(&second_batch_targets, second_groups)?;

    // 5. Verify guard outputs, host tables, and lower surviving crates to Yul in ascending order.
    struct RattleCompileJob<'a> {
        prep_idx: usize,
        entry: AbiFunction,
        file_name: String,
        obj_name: String,
        yul: String,
        prog: &'a SpecProgram,
        inputs: &'a [SpecInput],
        word_limbs: Vec<Option<Vec<u128>>>,
    }

    let mut compile_jobs = Vec::new();
    let mut prepared = Vec::with_capacity(staged.len());
    for (prep_idx, mut item) in staged.into_iter().enumerate() {
        let guard_outputs = second_outputs_map
            .get(&item.guard_target)
            .with_context(|| format!("missing BEP outputs for {}", item.guard_target))?;
        let _guard_theorem = Bazel::single_output(guard_outputs, &item.guard_target, "theorem")?;
        item.result.guard_proved = true;

        let input_item = &items[item.item_idx];
        let prog = input_item.prog;
        let crate_name = input_item.crate_name;
        let inputs = input_item.inputs;

        if item.result.disagreement.is_none() {
            match &item.table_plan {
                RattleTablePlan::None => {}
                RattleTablePlan::ExhaustivePure { target, max_in } => {
                    let table_outputs =
                        second_outputs_map.get(target).with_context(|| format!("missing BEP outputs for {target}"))?;
                    let table_path = Bazel::single_output(table_outputs, target, "table")?;
                    check_rattle_pure_host(
                        prog,
                        &item.export.functions[0],
                        &table_path,
                        PureHostMode::Exhaustive(*max_in),
                        &mut item.result,
                    )?;
                }
                RattleTablePlan::SampledPure { target, admitted_rows } => {
                    let table_outputs =
                        second_outputs_map.get(target).with_context(|| format!("missing BEP outputs for {target}"))?;
                    let table_path = Bazel::single_output(table_outputs, target, "table")?;
                    check_rattle_pure_host(
                        prog,
                        &item.export.functions[0],
                        &table_path,
                        PureHostMode::Sampled(admitted_rows),
                        &mut item.result,
                    )?;
                }
                RattleTablePlan::Word { target, admitted_entries, entry_rows, extra_rows } => {
                    let SpecProgram::Word(wp) = prog else {
                        unreachable!("Word table plan requires SpecProgram::Word");
                    };
                    let table_outputs =
                        second_outputs_map.get(target).with_context(|| format!("missing BEP outputs for {target}"))?;
                    let table_path = Bazel::single_output(table_outputs, target, "table")?;
                    check_rattle_word_host(
                        wp,
                        &item.export,
                        inputs,
                        &item.expected,
                        &table_path,
                        admitted_entries,
                        entry_rows,
                        extra_rows,
                        &mut item.result,
                    )?;
                }
            }
        }

        if item.result.disagreement.is_none() {
            let (abi, yul) =
                codegen::contract(&item.export, item.wrapper.as_ref().map(|w| &w.wrapper), compiler.profile)?;
            let entry = abi
                .functions
                .into_iter()
                .next()
                .ok_or_else(|| anyhow!("real Rattle contract `{crate_name}` has no ABI endpoint"))?;
            compile_jobs.push(RattleCompileJob {
                prep_idx,
                entry,
                file_name: format!("{}.yul", item.export.crate_name),
                obj_name: object_name(&item.export.crate_name),
                yul,
                prog,
                inputs,
                word_limbs: item.word_limbs,
            });
        }

        prepared.push(PreparedRattleItem {
            item_idx: item.item_idx,
            crate_name: crate_name.to_owned(),
            expected: item.expected,
            result: item.result,
            compiled: None,
        });
    }

    // 6. Parallel `solc` compilation + calldata pre-encoding across all surviving Rattle jobs.
    if !compile_jobs.is_empty() {
        solc::check_version(compiler.solc)?;
        let compiled_targets = run_parallel_ordered(&compile_jobs, |job| {
            let c = solc::compile(compiler.solc, &job.file_name, &job.obj_name, &job.yul, compiler.profile)?;
            let selector = job.entry.selector();
            let calldatas = encode_anvil_calldatas(selector, job.prog, job.inputs, &job.word_limbs)?;
            let malformed = calldatas.first().map(|first| build_malformed_probes(selector, first));
            Ok(CompiledAnvilTarget {
                entry: job.entry.clone(),
                creation: c.creation,
                runtime: c.runtime,
                calldatas,
                malformed,
            })
        })?;
        for (job, target) in compile_jobs.into_iter().zip(compiled_targets) {
            prepared[job.prep_idx].compiled = Some(target);
        }
    }

    Ok(PreparedRattleBatch { total_items: items.len(), prepared, _cleanup: cleanup, _lock: Some(lock) })
}

/// Phase B of the batched real-Rattle pipeline: deploys and executes all compiled Rattle crates
/// on `node` via [`execute_anvil_batch`], then cleans up generated Bazel packages and releases
/// the lock when `batch` drops.
pub(crate) fn finish_rattle_checked_batch(
    mut batch: PreparedRattleBatch,
    items: &[(&SpecProgram, &[SpecInput])],
    node: &Node,
) -> Result<Vec<Option<RattleCheckResult>>> {
    let active: Vec<usize> =
        batch.prepared.iter().enumerate().filter_map(|(i, p)| p.compiled.is_some().then_some(i)).collect();
    if !active.is_empty() {
        let jobs: Vec<AnvilBatchJob<'_>> = active
            .iter()
            .map(|&pi| {
                let prep = &batch.prepared[pi];
                let (prog, inputs) = items[prep.item_idx];
                let target = prep.compiled.as_ref().expect("active");
                AnvilBatchJob {
                    prog,
                    crate_name: &prep.crate_name,
                    inputs,
                    expected: &prep.expected,
                    creation: &target.creation,
                    runtime: &target.runtime,
                    calldatas: &target.calldatas,
                    malformed: target.malformed.as_ref().map(|p| p.as_slice()),
                }
            })
            .collect();
        let disagreements = execute_anvil_batch(node, &jobs)?;
        for (&pi, disagreement) in active.iter().zip(disagreements) {
            let prep = &mut batch.prepared[pi];
            if let Some(d) = disagreement {
                prep.result.disagreement = Some(d);
            } else {
                prep.result.anvil_inputs_checked = items[prep.item_idx].1.len();
            }
        }
    }

    let mut out = vec![None; batch.total_items];
    for prep in batch.prepared {
        out[prep.item_idx] = Some(prep.result);
    }
    Ok(out)
}

/// Runs a batch of representative provable [`SpecProgram`] items through the real Rattle pipeline
/// using at most 2 Bazel invocations total (one for all `:evm` source proof/export targets and one
/// for all `_evm_guard:proved` + `_evm_table:table` targets), parallel `solc` compilation, and
/// batched Anvil deployment/execution.
pub fn run_rattle_checked_batch(
    items: &[(&SpecProgram, String, &[SpecInput])],
    rattle_module: &Path,
    bazel_program: &Path,
    bazel_output_base: Option<&Path>,
    anvil_ctx: &AnvilContext<'_>,
) -> Result<Vec<Option<RattleCheckResult>>> {
    let batch_inputs: Vec<RattleBatchInput<'_>> = items
        .iter()
        .map(|(prog, name, inputs)| RattleBatchInput { prog, crate_name: name.as_str(), inputs, emitted: None })
        .collect();
    let prepared = prepare_rattle_checked_batch(
        &batch_inputs,
        rattle_module,
        bazel_program,
        bazel_output_base,
        anvil_ctx.compiler,
    )?;
    let finish_items: Vec<(&SpecProgram, &[SpecInput])> =
        items.iter().map(|(prog, _, inputs)| (*prog, *inputs)).collect();
    finish_rattle_checked_batch(prepared, &finish_items, anvil_ctx.node)
}

fn prepare_rattle_pure_table(
    crate_name: &str,
    inputs: &[SpecInput],
    expected: &ExpectedOutcomes,
    export: &Export,
    models: &[Model],
    rattle_module: &Path,
    result: &mut RattleCheckResult,
) -> Result<RattleTablePlan> {
    let [Model::Shape(shape)] = models else {
        bail!("expected a single Shape model for pure Rattle crate `{crate_name}`");
    };
    let f = &export.functions[0];
    let max_in = shape.max_input();
    for (idx, inp) in inputs.iter().enumerate() {
        let x = pure_input_scalar(inp, crate_name)?;
        let in_host_domain = x <= max_in;
        let spec_admits = expected.is_admitted(idx);
        if in_host_domain != spec_admits {
            result.disagreement = Some(Disagreement {
                layer: Layer::RattleHost,
                kind: DisagreementKind::WrongAdmission,
                input: inp.clone(),
                expected: expected.get(idx),
                observed: if in_host_domain { SpecOutcome::Return(vec!["0".to_owned()]) } else { SpecOutcome::Revert },
                detail: format!("Rattle guard domain max_input={max_in} disagrees with spec admission on input {x}"),
                malformed_probe: None,
            });
            return Ok(RattleTablePlan::None);
        }
    }

    // Rattle's interpreter default step budget covers ~22k printed lines; use exhaustive
    // `table_crate` for all `u8` and small `u16` domains, and admitted-row `word_table_crate`
    // for wider `u16` domains so every boundary/sampled admitted input runs in Rattle's host.
    if max_in <= 16_384 {
        let t = guard::table_crate(export, &[*shape]);
        t.write(rattle_module)?;
        let target = format!("{}:table", t.package());
        Ok(RattleTablePlan::ExhaustivePure { target, max_in })
    } else {
        let mut admitted_rows: Vec<Vec<u128>> = Vec::new();
        let mut seen_x: HashSet<u128> = HashSet::new();
        for (idx, inp) in inputs.iter().enumerate() {
            if !expected.is_admitted(idx) {
                continue;
            }
            let Ok(x) = pure_input_scalar(inp, crate_name) else {
                continue;
            };
            if x <= max_in && seen_x.insert(x) {
                admitted_rows.push(vec![x]);
            }
        }
        if admitted_rows.is_empty() {
            return Ok(RattleTablePlan::None);
        }
        let rows_spec = vec![(f, admitted_rows.clone())];
        let t = guard::word_table_crate(export, &rows_spec);
        t.write(rattle_module)?;
        let target = format!("{}:table", t.package());
        Ok(RattleTablePlan::SampledPure { target, admitted_rows })
    }
}

#[allow(clippy::too_many_arguments)]
fn prepare_rattle_word_table(
    wp: &WordProg,
    inputs: &[SpecInput],
    expected: &ExpectedOutcomes,
    word_limbs: &[Option<Vec<u128>>],
    export: &Export,
    rattle_module: &Path,
    result: &mut RattleCheckResult,
) -> Result<RattleTablePlan> {
    let entry_fn =
        export.function(&wp.entry.name).ok_or_else(|| anyhow!("exported crate missing entry `{}`", wp.entry.name))?;
    let extra_fn = wp
        .extra_entry
        .as_ref()
        .map(|e| export.function(&e.name).ok_or_else(|| anyhow!("exported crate missing extra entry `{}`", e.name)))
        .transpose()?;

    let mut admitted_entries: Vec<(usize, Vec<u128>)> = Vec::new();
    let mut entry_rows: Vec<Vec<u128>> = Vec::new();
    let mut seen_entry: HashSet<Vec<u128>> = HashSet::new();
    let mut extra_rows: Vec<Vec<u128>> = Vec::new();
    let mut seen_extra: HashSet<Vec<u128>> = HashSet::new();

    for (idx, inp) in inputs.iter().enumerate() {
        let Some(limb_args) = word_limbs.get(idx).and_then(|l| l.as_deref()) else {
            continue;
        };
        let interp_entry = interpret_all(entry_fn, &export.functions, limb_args);
        let interp_extra = extra_fn.map(|ef| interpret_all(ef, &export.functions, limb_args));
        let interp_admits = interp_entry.is_some() && interp_extra.as_ref().is_none_or(Option::is_some);
        let spec_admits = expected.is_admitted(idx);
        if interp_admits != spec_admits {
            result.disagreement = Some(Disagreement {
                layer: Layer::RattleHost,
                kind: DisagreementKind::WrongAdmission,
                input: inp.clone(),
                expected: expected.get(idx),
                observed: if interp_admits { SpecOutcome::Return(vec![]) } else { SpecOutcome::Revert },
                detail: "real Rattle export interpreter disagrees with spec admission before host table".to_owned(),
                malformed_probe: None,
            });
            return Ok(RattleTablePlan::None);
        }
        if spec_admits {
            let owned = limb_args.to_vec();
            admitted_entries.push((idx, owned.clone()));
            if seen_entry.insert(owned.clone()) {
                entry_rows.push(owned.clone());
            }
            if extra_fn.is_some() && seen_extra.insert(owned.clone()) {
                extra_rows.push(owned);
            }
        }
    }

    if entry_rows.is_empty() {
        return Ok(RattleTablePlan::None);
    }

    let mut rows_spec: Vec<(&Function, Vec<Vec<u128>>)> = vec![(entry_fn, entry_rows.clone())];
    if let Some(ef) = extra_fn {
        rows_spec.push((ef, extra_rows.clone()));
    }
    let t = guard::word_table_crate(export, &rows_spec);
    t.write(rattle_module)?;
    let target = format!("{}:table", t.package());
    Ok(RattleTablePlan::Word { target, admitted_entries, entry_rows, extra_rows })
}

enum PureHostMode<'a> {
    Exhaustive(u128),
    Sampled(&'a [Vec<u128>]),
}

fn verify_pure_host_row(prog: &SpecProgram, f: &Function, x: u128, host_val: u128) -> Option<Disagreement> {
    let spec_scalar = match prog {
        SpecProgram::U8(p) => spec::eval_u8_scalar(p, x as u8).map(u128::from),
        SpecProgram::U16(p) => spec::eval_u16_scalar(p, x as u16).map(u128::from),
        SpecProgram::Word(_) => unreachable!("pure crate"),
    };
    let interp_out = interpret(f, &[x]);
    if spec_scalar == Some(host_val) && interp_out == Some(host_val) {
        return None;
    }
    let inp = pure_input_from_scalar(prog, x);
    let spec_out = match spec_scalar {
        Some(v) => SpecOutcome::Return(vec![v.to_string()]),
        None => SpecOutcome::Revert,
    };
    let host_out = SpecOutcome::Return(vec![host_val.to_string()]);
    Some(Disagreement {
        layer: Layer::RattleHost,
        kind: if matches!(spec_out, SpecOutcome::Revert) {
            DisagreementKind::WrongAdmission
        } else {
            DisagreementKind::WrongResult
        },
        input: inp,
        expected: spec_out,
        observed: host_out,
        detail: format!("Rattle host returned {host_val} on {x}, interp={interp_out:?}"),
        malformed_probe: None,
    })
}

fn check_rattle_pure_host(
    prog: &SpecProgram,
    f: &Function,
    table_path: &Path,
    mode: PureHostMode<'_>,
    result: &mut RattleCheckResult,
) -> Result<()> {
    let table_text = fs::read_to_string(table_path)?;
    match mode {
        PureHostMode::Exhaustive(max_in) => {
            let tables = guard::parse_table(&table_text, &[(f.name(), max_in)])?;
            for (idx, &host_val) in tables[0].iter().enumerate() {
                if let Some(d) = verify_pure_host_row(prog, f, idx as u128, host_val) {
                    result.disagreement = Some(d);
                    return Ok(());
                }
                result.host_inputs_checked += 1;
            }
        }
        PureHostMode::Sampled(admitted_rows) => {
            let rows_spec = vec![(f, admitted_rows.to_vec())];
            let host_values = guard::parse_word_table(&table_text, &rows_spec)?;
            for (args, scalars) in admitted_rows.iter().zip(&host_values[0]) {
                if let Some(d) = verify_pure_host_row(prog, f, args[0], scalars[0]) {
                    result.disagreement = Some(d);
                    return Ok(());
                }
                result.host_inputs_checked += 1;
            }
        }
    }
    Ok(())
}

fn verify_word_host_table_fn(
    f: &Function,
    export: &Export,
    rows: &[Vec<u128>],
    host_values: &[Vec<u128>],
    admitted_entries: &[(usize, Vec<u128>)],
    inputs: &[SpecInput],
    role: &str,
) -> std::result::Result<HashMap<Vec<u128>, Vec<u128>>, Box<Disagreement>> {
    let mut map = HashMap::with_capacity(rows.len());
    for (args, scalars) in rows.iter().zip(host_values) {
        let interp = interpret_all(f, &export.functions, args);
        if interp.as_ref() != Some(scalars) {
            let witness_idx = admitted_entries
                .iter()
                .find_map(|(i, limbs)| (limbs == args).then_some(*i))
                .unwrap_or(admitted_entries[0].0);
            return Err(Box::new(Disagreement {
                layer: Layer::RattleHost,
                kind: DisagreementKind::WrongResult,
                input: inputs[witness_idx].clone(),
                expected: SpecOutcome::Return(interp.unwrap_or_default().into_iter().map(|v| v.to_string()).collect()),
                observed: SpecOutcome::Return(scalars.iter().map(u128::to_string).collect()),
                detail: format!(
                    "Rattle host scalars {scalars:?} disagreed with MIR interpreter on {role} `{}`",
                    f.name()
                ),
                malformed_probe: None,
            }));
        }
        map.insert(args.clone(), scalars.clone());
    }
    Ok(map)
}

#[allow(clippy::too_many_arguments)]
fn check_rattle_word_host(
    wp: &WordProg,
    export: &Export,
    inputs: &[SpecInput],
    expected: &ExpectedOutcomes,
    table_path: &Path,
    admitted_entries: &[(usize, Vec<u128>)],
    entry_rows: &[Vec<u128>],
    extra_rows: &[Vec<u128>],
    result: &mut RattleCheckResult,
) -> Result<()> {
    let entry_fn =
        export.function(&wp.entry.name).ok_or_else(|| anyhow!("exported crate missing entry `{}`", wp.entry.name))?;
    let extra_fn = wp
        .extra_entry
        .as_ref()
        .map(|e| export.function(&e.name).ok_or_else(|| anyhow!("exported crate missing extra entry `{}`", e.name)))
        .transpose()?;

    let mut rows_spec: Vec<(&Function, Vec<Vec<u128>>)> = vec![(entry_fn, entry_rows.to_vec())];
    if let Some(ef) = extra_fn {
        rows_spec.push((ef, extra_rows.to_vec()));
    }
    let table_text = fs::read_to_string(table_path)?;
    let host_values = guard::parse_word_table(&table_text, &rows_spec)?;

    let entry_map = match verify_word_host_table_fn(
        entry_fn,
        export,
        entry_rows,
        &host_values[0],
        admitted_entries,
        inputs,
        "entry",
    ) {
        Ok(m) => m,
        Err(d) => {
            result.disagreement = Some(*d);
            return Ok(());
        }
    };

    let extra_map = match extra_fn {
        Some(ef) => match verify_word_host_table_fn(
            ef,
            export,
            extra_rows,
            &host_values[1],
            admitted_entries,
            inputs,
            "extra entry",
        ) {
            Ok(m) => Some(m),
            Err(d) => {
                result.disagreement = Some(*d);
                return Ok(());
            }
        },
        None => None,
    };

    for (idx, limb_args) in admitted_entries {
        let entry_scalars = &entry_map[limb_args];
        let extra_scalars = extra_map.as_ref().map(|m| m[limb_args].as_slice());
        let host_outcome = assemble_word_abi_outcome(wp, entry_scalars, extra_scalars);
        let exp = expected.get(*idx);
        if host_outcome != exp {
            result.disagreement = Some(Disagreement {
                layer: Layer::RattleHost,
                kind: DisagreementKind::WrongResult,
                input: inputs[*idx].clone(),
                expected: exp,
                observed: host_outcome,
                detail: "Rattle host assembled ABI outputs disagreed with SpecProgram::eval".to_owned(),
                malformed_probe: None,
            });
            return Ok(());
        }
        result.host_inputs_checked += 1;
    }
    Ok(())
}

struct CleanupDirs(Vec<PathBuf>);

impl Drop for CleanupDirs {
    fn drop(&mut self) {
        for dir in &self.0 {
            let _ = fs::remove_dir_all(dir);
        }
    }
}

// ---------------------------------------------------------------------------
// Layer 2: Analysis Model Evaluation
// ---------------------------------------------------------------------------

enum AnalysisStatus {
    Applicable(Option<Disagreement>),
    NotApplicable(String),
}

fn check_analysis_layer(
    prog: &SpecProgram,
    export: &Export,
    inputs: &[SpecInput],
    expected: &ExpectedOutcomes,
    word_limbs: &[Option<Vec<u128>>],
) -> AnalysisStatus {
    let mut models = Vec::with_capacity(export.functions.len());
    for f in &export.functions {
        match analysis::model(f, &export.functions) {
            Ok(m) => models.push((f.name(), m)),
            Err(err) => return AnalysisStatus::NotApplicable(format!("{err:#}")),
        }
    }

    enum ResolvedModel<'a> {
        Shape(Shape),
        Word { entry_paths: &'a [WordPath], extra_paths: Option<&'a [WordPath]> },
    }

    let resolved = match prog {
        SpecProgram::U8(_) => match &models[0].1 {
            Model::Shape(s) => ResolvedModel::Shape(*s),
            Model::Paths(_) => return AnalysisStatus::NotApplicable("unexpected Paths for u8".to_owned()),
        },
        SpecProgram::U16(_) => match &models[0].1 {
            Model::Shape(s) => ResolvedModel::Shape(*s),
            Model::Paths(_) => return AnalysisStatus::NotApplicable("unexpected Paths for u16".to_owned()),
        },
        SpecProgram::Word(wp) => {
            let Some(entry_paths) = models.iter().find_map(|(name, m)| match m {
                Model::Paths(p) if *name == wp.entry.name.as_str() => Some(p.as_slice()),
                _ => None,
            }) else {
                return AnalysisStatus::NotApplicable("missing entry paths".to_owned());
            };
            let extra_paths = match &wp.extra_entry {
                None => None,
                Some(extra) => {
                    let Some(p) = models.iter().find_map(|(name, m)| match m {
                        Model::Paths(p) if *name == extra.name.as_str() => Some(p.as_slice()),
                        _ => None,
                    }) else {
                        return AnalysisStatus::NotApplicable("missing extra_entry paths".to_owned());
                    };
                    Some(p)
                }
            };
            ResolvedModel::Word { entry_paths, extra_paths }
        }
    };

    for (idx, inp) in inputs.iter().enumerate() {
        let spec_admits = expected.is_admitted(idx);
        let model_admits = match (&resolved, inp) {
            (ResolvedModel::Shape(s), SpecInput::U8(x)) => eval_shape_admits(*s, u128::from(*x)),
            (ResolvedModel::Shape(s), SpecInput::U16(x)) => eval_shape_admits(*s, u128::from(*x)),
            (ResolvedModel::Word { entry_paths, extra_paths }, SpecInput::Word(_)) => {
                match word_limbs[idx].as_deref() {
                    None => false,
                    Some(limb_args) => {
                        eval_paths_admit(entry_paths, limb_args)
                            && extra_paths.is_none_or(|ep| eval_paths_admit(ep, limb_args))
                    }
                }
            }
            _ => false,
        };

        if model_admits != spec_admits {
            let observed = if model_admits {
                SpecOutcome::Return(vec!["0".to_owned(); expected_output_words(prog)])
            } else {
                SpecOutcome::Revert
            };
            return AnalysisStatus::Applicable(Some(Disagreement {
                layer: Layer::Analysis,
                kind: DisagreementKind::WrongAdmission,
                input: inp.clone(),
                expected: expected.get(idx),
                observed,
                detail: format!(
                    "analysis::model admission={model_admits} disagrees with SpecProgram::eval admission={spec_admits}"
                ),
                malformed_probe: None,
            }));
        }
    }

    AnalysisStatus::Applicable(None)
}

fn eval_shape_admits(shape: Shape, x: u128) -> bool {
    x <= shape.max_input()
}

/// Exact natural number with a zero-allocation `u128` fast path, promoting to `BigUint` only on overflow.
#[derive(Debug, Clone)]
enum NatVal {
    U128(u128),
    Big(BigUint),
}

impl NatVal {
    fn into_big(self) -> BigUint {
        match self {
            NatVal::U128(v) => BigUint::from(v),
            NatVal::Big(b) => b,
        }
    }

    fn is_zero(&self) -> bool {
        match self {
            NatVal::U128(v) => *v == 0,
            NatVal::Big(b) => *b == BigUint::ZERO,
        }
    }

    fn cmp_val(&self, other: &Self) -> Ordering {
        match (self, other) {
            (NatVal::U128(a), NatVal::U128(b)) => a.cmp(b),
            (NatVal::U128(a), NatVal::Big(b)) => BigUint::from(*a).cmp(b),
            (NatVal::Big(a), NatVal::U128(b)) => a.cmp(&BigUint::from(*b)),
            (NatVal::Big(a), NatVal::Big(b)) => a.cmp(b),
        }
    }

    fn le_u128(&self, max: u128) -> bool {
        match self {
            NatVal::U128(v) => *v <= max,
            NatVal::Big(b) => *b <= BigUint::from(max),
        }
    }

    fn add(self, other: Self) -> Self {
        match (self, other) {
            (NatVal::U128(a), NatVal::U128(b)) => match a.checked_add(b) {
                Some(v) => NatVal::U128(v),
                None => NatVal::Big(BigUint::from(a) + BigUint::from(b)),
            },
            (a, b) => NatVal::Big(a.into_big() + b.into_big()),
        }
    }

    fn sub(self, other: Self) -> Option<Self> {
        match (self, other) {
            (NatVal::U128(a), NatVal::U128(b)) => a.checked_sub(b).map(NatVal::U128),
            (a, b) => {
                let (a, b) = (a.into_big(), b.into_big());
                if a < b { None } else { Some(NatVal::Big(a - b)) }
            }
        }
    }

    fn mul(self, other: Self) -> Self {
        match (self, other) {
            (NatVal::U128(a), NatVal::U128(b)) => match a.checked_mul(b) {
                Some(v) => NatVal::U128(v),
                None => NatVal::Big(BigUint::from(a) * BigUint::from(b)),
            },
            (a, b) => NatVal::Big(a.into_big() * b.into_big()),
        }
    }

    fn div(self, other: Self) -> Option<Self> {
        if other.is_zero() {
            return None;
        }
        match (self, other) {
            (NatVal::U128(a), NatVal::U128(b)) => Some(NatVal::U128(a / b)),
            (a, b) => Some(NatVal::Big(a.into_big() / b.into_big())),
        }
    }

    fn rem(self, other: Self) -> Option<Self> {
        if other.is_zero() {
            return None;
        }
        match (self, other) {
            (NatVal::U128(a), NatVal::U128(b)) => Some(NatVal::U128(a % b)),
            (a, b) => Some(NatVal::Big(a.into_big() % b.into_big())),
        }
    }
}

#[derive(Debug, Clone)]
enum ExprVal {
    Nat(NatVal),
    Bool(bool),
}

fn eval_expr_nat(expr: &Expr, args: &[u128]) -> Option<NatVal> {
    match eval_expr(expr, args)? {
        ExprVal::Nat(n) => Some(n),
        ExprVal::Bool(_) => None,
    }
}

fn eval_expr_bool(expr: &Expr, args: &[u128]) -> Option<bool> {
    match eval_expr(expr, args)? {
        ExprVal::Bool(b) => Some(b),
        ExprVal::Nat(_) => None,
    }
}

fn eval_expr(expr: &Expr, args: &[u128]) -> Option<ExprVal> {
    match expr {
        Expr::Param(i) => args.get(*i).copied().map(|v| ExprVal::Nat(NatVal::U128(v))),
        Expr::Const(c) => Some(ExprVal::Nat(NatVal::U128(*c))),
        Expr::Binary(op, lhs, rhs) => match op {
            BinOp::Add => Some(ExprVal::Nat(eval_expr_nat(lhs, args)?.add(eval_expr_nat(rhs, args)?))),
            BinOp::Sub => eval_expr_nat(lhs, args)?.sub(eval_expr_nat(rhs, args)?).map(ExprVal::Nat),
            BinOp::Mul => Some(ExprVal::Nat(eval_expr_nat(lhs, args)?.mul(eval_expr_nat(rhs, args)?))),
            BinOp::Div => eval_expr_nat(lhs, args)?.div(eval_expr_nat(rhs, args)?).map(ExprVal::Nat),
            BinOp::Rem => eval_expr_nat(lhs, args)?.rem(eval_expr_nat(rhs, args)?).map(ExprVal::Nat),
            BinOp::Lt => Some(ExprVal::Bool(eval_expr_nat(lhs, args)?.cmp_val(&eval_expr_nat(rhs, args)?).is_lt())),
            BinOp::Le => Some(ExprVal::Bool(eval_expr_nat(lhs, args)?.cmp_val(&eval_expr_nat(rhs, args)?).is_le())),
            BinOp::Gt => Some(ExprVal::Bool(eval_expr_nat(lhs, args)?.cmp_val(&eval_expr_nat(rhs, args)?).is_gt())),
            BinOp::Ge => Some(ExprVal::Bool(eval_expr_nat(lhs, args)?.cmp_val(&eval_expr_nat(rhs, args)?).is_ge())),
            BinOp::Eq => Some(ExprVal::Bool(eval_expr_nat(lhs, args)?.cmp_val(&eval_expr_nat(rhs, args)?).is_eq())),
            BinOp::Ne => Some(ExprVal::Bool(eval_expr_nat(lhs, args)?.cmp_val(&eval_expr_nat(rhs, args)?).is_ne())),
            BinOp::BitAnd => Some(ExprVal::Bool(eval_expr_bool(lhs, args)? & eval_expr_bool(rhs, args)?)),
            BinOp::BitOr => Some(ExprVal::Bool(eval_expr_bool(lhs, args)? | eval_expr_bool(rhs, args)?)),
            BinOp::BitXor => Some(ExprVal::Bool(eval_expr_bool(lhs, args)? ^ eval_expr_bool(rhs, args)?)),
            _ => None,
        },
    }
}

fn eval_guard(guard: &Guard, args: &[u128]) -> bool {
    match guard {
        Guard::Sum { a, b, max } => {
            let (Some(a), Some(b)) = (eval_expr_nat(a, args), eval_expr_nat(b, args)) else {
                return false;
            };
            match (a, b) {
                (NatVal::U128(x), NatVal::U128(y)) => x.checked_add(y).is_some_and(|s| s <= *max),
                (a, b) => a.add(b).le_u128(*max),
            }
        }
        Guard::Difference { a, b } => {
            let (Some(a), Some(b)) = (eval_expr_nat(a, args), eval_expr_nat(b, args)) else {
                return false;
            };
            b.cmp_val(&a).is_le()
        }
        Guard::Product { a, b, max } => {
            let (Some(a), Some(b)) = (eval_expr_nat(a, args), eval_expr_nat(b, args)) else {
                return false;
            };
            match (a, b) {
                (NatVal::U128(x), NatVal::U128(y)) => x.checked_mul(y).is_some_and(|p| p <= *max),
                (a, b) => a.mul(b).le_u128(*max),
            }
        }
        Guard::Divisor { b } => eval_expr_nat(b, args).is_some_and(|v| !v.is_zero()),
    }
}

fn eval_paths_admit(paths: &[WordPath], limb_args: &[u128]) -> bool {
    paths.iter().any(|path| {
        path.tests.iter().all(|(expr, taken)| eval_expr_bool(expr, limb_args) == Some(*taken))
            && path.guards.iter().all(|g| eval_guard(g, limb_args))
    })
}

// ---------------------------------------------------------------------------
// Layer 3: MIR Interpreter Evaluation & Fast-Mode Fault Injection
// ---------------------------------------------------------------------------

fn check_interpreter_layer(
    prog: &SpecProgram,
    export: &Export,
    inputs: &[SpecInput],
    expected: &ExpectedOutcomes,
    word_limbs: &[Option<Vec<u128>>],
    fault: Fault,
) -> Option<Disagreement> {
    // Zero-allocation scalar fast path for `u8`/`u16` under normal execution.
    if fault == Fault::None
        && let Some(scalar_exp) = expected.as_scalar()
    {
        let f = &export.functions[0];
        for (inp, &want) in inputs.iter().zip(scalar_exp) {
            let got = match (prog, inp) {
                (SpecProgram::U8(_), SpecInput::U8(x)) => interpret(f, &[u128::from(*x)]),
                (SpecProgram::U16(_), SpecInput::U16(x)) => interpret(f, &[u128::from(*x)]),
                _ => None,
            };
            if got != want.map(u128::from) {
                let exp_out = scalar_to_spec_outcome(want);
                let obs_out = match got {
                    Some(v) => SpecOutcome::Return(vec![v.to_string()]),
                    None => SpecOutcome::Revert,
                };
                let kind = classify_disagreement(&exp_out, &obs_out);
                return Some(Disagreement {
                    layer: Layer::Interpreter,
                    kind,
                    input: inp.clone(),
                    expected: exp_out,
                    observed: obs_out,
                    detail: format!("MIR interpreter disagreed with SpecProgram::eval (fault={fault})"),
                    malformed_probe: None,
                });
            }
        }
        return None;
    }

    let has_strict = program_has_strict_op(prog);

    // Hoist function lookups outside the per-input loop.
    let word_fns = match prog {
        SpecProgram::Word(wp) => {
            let entry_fn = export.function(&wp.entry.name);
            let extra_fn = wp.extra_entry.as_ref().map(|e| export.function(&e.name));
            Some((wp, entry_fn, extra_fn))
        }
        SpecProgram::U8(_) | SpecProgram::U16(_) => None,
    };

    for (idx, inp) in inputs.iter().enumerate() {
        let mut observed = match (&word_fns, prog, inp) {
            (None, SpecProgram::U8(_), SpecInput::U8(x)) => match interpret(&export.functions[0], &[u128::from(*x)]) {
                Some(v) => SpecOutcome::Return(vec![v.to_string()]),
                None => SpecOutcome::Revert,
            },
            (None, SpecProgram::U16(_), SpecInput::U16(x)) => {
                match interpret(&export.functions[0], &[u128::from(*x)]) {
                    Some(v) => SpecOutcome::Return(vec![v.to_string()]),
                    None => SpecOutcome::Revert,
                }
            }
            (Some((wp, entry_fn, extra_fn)), SpecProgram::Word(_), SpecInput::Word(_)) => {
                match (word_limbs[idx].as_deref(), *entry_fn) {
                    (Some(limb_args), Some(ef)) => eval_word_interp(wp, ef, *extra_fn, &export.functions, limb_args),
                    _ => SpecOutcome::Revert,
                }
            }
            _ => SpecOutcome::Revert,
        };
        observed = apply_interp_fault(prog, observed, fault, has_strict);
        let exp = expected.get(idx);
        if observed != exp {
            let kind = classify_disagreement(&exp, &observed);
            return Some(Disagreement {
                layer: Layer::Interpreter,
                kind,
                input: inp.clone(),
                expected: exp,
                observed,
                detail: format!("MIR interpreter disagreed with SpecProgram::eval (fault={fault})"),
                malformed_probe: None,
            });
        }
    }
    None
}

fn eval_word_interp(
    wp: &WordProg,
    entry_fn: &Function,
    extra_fn: Option<Option<&Function>>,
    all_fns: &[Function],
    limb_args: &[u128],
) -> SpecOutcome {
    let Some(entry_scalars) = interpret_all(entry_fn, all_fns, limb_args) else {
        return SpecOutcome::Revert;
    };
    let extra_scalars = match extra_fn {
        None => None,
        Some(None) => return SpecOutcome::Revert,
        Some(Some(ef)) => {
            let Some(sc) = interpret_all(ef, all_fns, limb_args) else {
                return SpecOutcome::Revert;
            };
            Some(sc)
        }
    };
    assemble_word_abi_outcome(wp, &entry_scalars, extra_scalars.as_deref())
}

fn apply_interp_fault(prog: &SpecProgram, outcome: SpecOutcome, fault: Fault, has_strict: bool) -> SpecOutcome {
    match fault {
        Fault::None => outcome,
        Fault::WrongResult => match outcome {
            SpecOutcome::Return(mut words) => {
                if let Some(first) = words.first_mut() {
                    let n = first.parse::<BigUint>().unwrap_or(BigUint::ZERO);
                    // XOR bit 0 so the value always changes while remaining canonical and in-range.
                    let perturbed = if n.bit(0) { n - 1u8 } else { n + 1u8 };
                    *first = perturbed.to_string();
                }
                SpecOutcome::Return(words)
            }
            SpecOutcome::Revert => SpecOutcome::Revert,
        },
        Fault::WrongAdmission => {
            if has_strict {
                match outcome {
                    SpecOutcome::Revert => SpecOutcome::Return(vec!["0".to_owned(); expected_output_words(prog)]),
                    other => other,
                }
            } else {
                match outcome {
                    SpecOutcome::Return(_) => SpecOutcome::Revert,
                    SpecOutcome::Revert => SpecOutcome::Revert,
                }
            }
        }
    }
}

fn program_has_strict_op(prog: &SpecProgram) -> bool {
    use crate::diff::spec::{U8Step, U16Body, U16Step, WordBlock, WordStmt, WordTail};
    fn block_has_arith(block: &WordBlock) -> bool {
        block.stmts.iter().any(|s| match s {
            WordStmt::Arith { .. } => true,
            WordStmt::If { then_branch, else_branch, .. } => {
                block_has_arith(then_branch) || block_has_arith(else_branch)
            }
            _ => false,
        }) || match &block.tail {
            WordTail::If { then_branch, else_branch, .. } => {
                block_has_arith(then_branch) || block_has_arith(else_branch)
            }
            _ => false,
        }
    }
    match prog {
        SpecProgram::U8(p) => p.steps.iter().any(|s| matches!(s, U8Step::AddConst { k, .. } if *k > 0)),
        SpecProgram::U16(p) => {
            let steps_strict = |steps: &[U16Step]| {
                steps.iter().any(|s| match s {
                    U16Step::AddConst { k, .. } | U16Step::SubConst { k } => *k > 0,
                    U16Step::MulConst { m, .. } => *m > 1,
                    U16Step::Copy => false,
                })
            };
            match &p.body {
                U16Body::Straight(steps) => steps_strict(steps),
                U16Body::Branch { then_arm, else_arm, .. } => steps_strict(then_arm) || steps_strict(else_arm),
            }
        }
        SpecProgram::Word(wp) => {
            wp.helpers.iter().chain([&wp.entry]).chain(wp.extra_entry.iter()).any(|f| block_has_arith(&f.body))
        }
    }
}

// ---------------------------------------------------------------------------
// Layer 4: Yul Fault Injection & Anvil Execution
// ---------------------------------------------------------------------------

/// Applies an opt-in controlled fault to generated Yul source for disposable differential runs.
///
/// - [`Fault::None`]: returns `yul` unchanged.
/// - [`Fault::WrongResult`]: replaces the first `mstore(0, <expr>)` in the runtime dispatcher with
///   `mstore(0, xor(<expr>, 1))`, perturbing the first returned word without changing admission.
/// - [`Fault::WrongAdmission`]: disables strict-operation revert guards inside `function fn_...`
///   bodies so out-of-domain inputs are wrongly admitted (falling back to injecting a revert before
///   `return(0, ...)` if no strict-operation guard exists in the contract).
pub fn inject_yul_fault(yul: &str, fault: Fault) -> String {
    match fault {
        Fault::None => yul.to_owned(),
        Fault::WrongResult => {
            let mut out = String::with_capacity(yul.len() + 32);
            let mut mutated = false;
            for line in yul.lines() {
                if !mutated && let Some(pos) = line.find("mstore(0, ") {
                    let prefix = &line[..pos];
                    let rest = &line[pos + "mstore(0, ".len()..];
                    if let Some(expr) = rest.strip_suffix(')') {
                        out.push_str(prefix);
                        out.push_str("mstore(0, xor(");
                        out.push_str(expr);
                        out.push_str(", 1))\n");
                        mutated = true;
                        continue;
                    }
                }
                out.push_str(line);
                out.push('\n');
            }
            out
        }
        Fault::WrongAdmission => {
            let mut in_fn = false;
            let mut dropped_guard = false;
            let mut out = String::with_capacity(yul.len() + 64);
            let mut lines = yul.lines().peekable();
            let mut previous = "";
            while let Some(line) = lines.next() {
                let trimmed = line.trim();
                // The dispatcher's checks of the size of calldata and of the argument just read are not the item's.
                let decoding = trimmed.contains("calldatasize()") || previous.starts_with("let a_");
                previous = trimmed;
                if trimmed.starts_with("function fn_") {
                    in_fn = true;
                }
                // The optimized profile writes an item's checks as one line before the result of its call.
                let combined = !decoding
                    && trimmed.starts_with("if ")
                    && trimmed.ends_with("{ revert(0, 0) }")
                    && lines.peek().is_some_and(|next| next.trim_start().starts_with("let s0_"));
                if combined || in_fn && is_strict_op_guard(trimmed) {
                    out.push_str("                // fault-injected: dropped strict guard\n");
                    dropped_guard = true;
                    continue;
                }
                out.push_str(line);
                out.push('\n');
            }
            if dropped_guard {
                return out;
            }
            // Fallback for total functions with zero strict-op guards: inject a revert right before return.
            let mut fallback = String::with_capacity(yul.len() + 64);
            let mut injected = false;
            for line in yul.lines() {
                let trimmed = line.trim();
                if !injected && trimmed.starts_with("return(0, ") && !trimmed.contains("datasize") {
                    let indent_len = line.len() - line.trim_start().len();
                    fallback.push_str(&line[..indent_len]);
                    fallback.push_str("revert(0, 0)\n");
                    injected = true;
                }
                fallback.push_str(line);
                fallback.push('\n');
            }
            fallback
        }
    }
}

fn is_strict_op_guard(trimmed: &str) -> bool {
    trimmed.ends_with("{ revert(0, 0) }")
        && (trimmed.starts_with("if gt(") || trimmed.starts_with("if lt(") || trimmed.starts_with("if iszero("))
}

fn decode_abi_words(bytes: &[u8]) -> Vec<String> {
    bytes
        .as_chunks::<32>()
        .0
        .iter()
        .map(|chunk| {
            if chunk[..16] == [0u8; 16] {
                u128::from_be_bytes(chunk[16..].try_into().expect("16 bytes")).to_string()
            } else {
                BigUint::from_bytes_be(chunk).to_string()
            }
        })
        .collect()
}

fn check_anvil_outcomes(
    prog: &SpecProgram,
    inputs: &[SpecInput],
    expected: &ExpectedOutcomes,
    outcomes: &[Outcome],
) -> Option<Disagreement> {
    if let Some(scalar_exp) = expected.as_scalar() {
        for ((inp, &want), got) in inputs.iter().zip(scalar_exp).zip(outcomes) {
            match (want, got) {
                (Some(want_val), Outcome::Returned(bytes)) => {
                    if bytes.len() == 32
                        && bytes[..30] == [0u8; 30]
                        && u16::from_be_bytes([bytes[30], bytes[31]]) == want_val
                    {
                        continue;
                    }
                    let exp = scalar_to_spec_outcome(Some(want_val));
                    if bytes.len() != 32 {
                        return Some(Disagreement {
                            layer: Layer::Anvil,
                            kind: DisagreementKind::WrongResult,
                            input: inp.clone(),
                            expected: exp,
                            observed: SpecOutcome::Return(vec![format!("0x{}", hex::encode(bytes))]),
                            detail: format!("Anvil returned {} bytes, expected 32 bytes (1 ABI words)", bytes.len()),
                            malformed_probe: None,
                        });
                    }
                    return Some(Disagreement {
                        layer: Layer::Anvil,
                        kind: DisagreementKind::WrongResult,
                        input: inp.clone(),
                        expected: exp,
                        observed: SpecOutcome::Return(decode_abi_words(bytes)),
                        detail: "Anvil returned ABI words differing from SpecProgram::eval".to_owned(),
                        malformed_probe: None,
                    });
                }
                (None, Outcome::Reverted(data)) => {
                    if !data.is_empty() {
                        return Some(Disagreement {
                            layer: Layer::Anvil,
                            kind: DisagreementKind::WrongResult,
                            input: inp.clone(),
                            expected: SpecOutcome::Revert,
                            observed: SpecOutcome::Return(vec![format!("revert:0x{}", hex::encode(data))]),
                            detail: format!(
                                "Anvil reverted with non-empty data (0x{}) instead of revert(0, 0)",
                                hex::encode(data)
                            ),
                            malformed_probe: None,
                        });
                    }
                }
                (Some(want_val), Outcome::Reverted(data)) => {
                    return Some(Disagreement {
                        layer: Layer::Anvil,
                        kind: DisagreementKind::WrongAdmission,
                        input: inp.clone(),
                        expected: scalar_to_spec_outcome(Some(want_val)),
                        observed: SpecOutcome::Revert,
                        detail: format!(
                            "Anvil reverted (data 0x{}) on an input admitted by SpecProgram::eval",
                            hex::encode(data)
                        ),
                        malformed_probe: None,
                    });
                }
                (None, Outcome::Returned(bytes)) => {
                    let got_words = if bytes.len().is_multiple_of(32) && !bytes.is_empty() {
                        decode_abi_words(bytes)
                    } else {
                        vec![format!("0x{}", hex::encode(bytes))]
                    };
                    return Some(Disagreement {
                        layer: Layer::Anvil,
                        kind: DisagreementKind::WrongAdmission,
                        input: inp.clone(),
                        expected: SpecOutcome::Revert,
                        observed: SpecOutcome::Return(got_words),
                        detail: "Anvil returned a value on an input rejected by SpecProgram::eval".to_owned(),
                        malformed_probe: None,
                    });
                }
            }
        }
        return None;
    }

    let ExpectedOutcomes::General(general_exp) = expected else { unreachable!() };
    let expected_words_len = expected_output_words(prog);
    for ((inp, exp), got) in inputs.iter().zip(general_exp).zip(outcomes) {
        match (exp, got) {
            (SpecOutcome::Return(want_words), Outcome::Returned(bytes)) => {
                if bytes.len() != 32 * expected_words_len {
                    return Some(Disagreement {
                        layer: Layer::Anvil,
                        kind: DisagreementKind::WrongResult,
                        input: inp.clone(),
                        expected: exp.clone(),
                        observed: SpecOutcome::Return(vec![format!("0x{}", hex::encode(bytes))]),
                        detail: format!(
                            "Anvil returned {} bytes, expected {} bytes ({expected_words_len} ABI words)",
                            bytes.len(),
                            32 * expected_words_len
                        ),
                        malformed_probe: None,
                    });
                }
                let got_words = decode_abi_words(bytes);
                if got_words != *want_words {
                    return Some(Disagreement {
                        layer: Layer::Anvil,
                        kind: DisagreementKind::WrongResult,
                        input: inp.clone(),
                        expected: exp.clone(),
                        observed: SpecOutcome::Return(got_words),
                        detail: "Anvil returned ABI words differing from SpecProgram::eval".to_owned(),
                        malformed_probe: None,
                    });
                }
            }
            (SpecOutcome::Revert, Outcome::Reverted(data)) => {
                if !data.is_empty() {
                    return Some(Disagreement {
                        layer: Layer::Anvil,
                        kind: DisagreementKind::WrongResult,
                        input: inp.clone(),
                        expected: SpecOutcome::Revert,
                        observed: SpecOutcome::Return(vec![format!("revert:0x{}", hex::encode(data))]),
                        detail: format!(
                            "Anvil reverted with non-empty data (0x{}) instead of revert(0, 0)",
                            hex::encode(data)
                        ),
                        malformed_probe: None,
                    });
                }
            }
            (SpecOutcome::Return(_), Outcome::Reverted(data)) => {
                return Some(Disagreement {
                    layer: Layer::Anvil,
                    kind: DisagreementKind::WrongAdmission,
                    input: inp.clone(),
                    expected: exp.clone(),
                    observed: SpecOutcome::Revert,
                    detail: format!(
                        "Anvil reverted (data 0x{}) on an input admitted by SpecProgram::eval",
                        hex::encode(data)
                    ),
                    malformed_probe: None,
                });
            }
            (SpecOutcome::Revert, Outcome::Returned(bytes)) => {
                let got_words = if bytes.len().is_multiple_of(32) && !bytes.is_empty() {
                    decode_abi_words(bytes)
                } else {
                    vec![format!("0x{}", hex::encode(bytes))]
                };
                return Some(Disagreement {
                    layer: Layer::Anvil,
                    kind: DisagreementKind::WrongAdmission,
                    input: inp.clone(),
                    expected: SpecOutcome::Revert,
                    observed: SpecOutcome::Return(got_words),
                    detail: "Anvil returned a value on an input rejected by SpecProgram::eval".to_owned(),
                    malformed_probe: None,
                });
            }
        }
    }
    None
}

fn build_malformed_probes(selector: [u8; 4], first_data: &[u8]) -> [MalformedProbe; 4] {
    let alt_sel =
        if selector == [0xff, 0xff, 0xff, 0xff] { [0x00, 0x00, 0x00, 0x00] } else { [0xff, 0xff, 0xff, 0xff] };
    let short = first_data[..first_data.len() - 1].to_vec();
    let long = [first_data, &[0u8]].concat();
    let unknown = [&alt_sel[..], &[0u8; 32]].concat();
    [
        ("non-zero callvalue (1 wei)", first_data.to_vec(), 1),
        ("calldata one byte short", short, 0),
        ("calldata with trailing byte", long, 0),
        ("unknown selector", unknown, 0),
    ]
}

fn check_malformed_outcomes(
    probes: &[MalformedProbe],
    outcomes: &[Outcome],
    first_input: &SpecInput,
    only_probe: Option<&str>,
) -> Option<Disagreement> {
    for ((what, _, _), got) in probes.iter().zip(outcomes) {
        if let Some(target) = only_probe
            && *what != target
        {
            continue;
        }
        if *got != Outcome::Reverted(vec![]) {
            return Some(Disagreement {
                layer: Layer::Anvil,
                kind: DisagreementKind::WrongAdmission,
                input: first_input.clone(),
                expected: SpecOutcome::Revert,
                observed: match got {
                    Outcome::Returned(b) => SpecOutcome::Return(vec![format!("0x{}", hex::encode(b))]),
                    Outcome::Reverted(b) => SpecOutcome::Return(vec![format!("revert:0x{}", hex::encode(b))]),
                },
                detail: format!("malformed call ({what}) did not revert with empty data"),
                malformed_probe: Some((*what).to_owned()),
            });
        }
    }
    None
}

fn check_anvil_malformed_calls(
    node: &Node,
    address: &str,
    selector: [u8; 4],
    first_data: &[u8],
    first_input: &SpecInput,
    only_probe: Option<&str>,
) -> Result<Option<Disagreement>> {
    let probes = build_malformed_probes(selector, first_data);
    let selected: Vec<MalformedProbe> = match only_probe {
        Some(target) => probes.into_iter().filter(|(what, _, _)| *what == target).collect(),
        None => probes.into_iter().collect(),
    };
    if selected.is_empty() {
        if let Some(target) = only_probe {
            bail!("unknown malformed-call probe `{target}`");
        }
        return Ok(None);
    }
    let rpc_calls: Vec<(&[u8], u64)> = selected.iter().map(|(_, d, v)| (d.as_slice(), *v)).collect();
    let outcomes = node.call_batch(address, &rpc_calls)?;
    Ok(check_malformed_outcomes(&selected, &outcomes, first_input, only_probe))
}

fn check_anvil_layer(
    node: &Node,
    address: &str,
    entry: &AbiFunction,
    prog: &SpecProgram,
    inputs: &[SpecInput],
    expected: &ExpectedOutcomes,
    check_malformed: bool,
) -> Result<Option<Disagreement>> {
    let selector = entry.selector();
    let mut calldatas: Vec<Vec<u8>> = Vec::with_capacity(inputs.len());
    for inp in inputs {
        calldatas.push(encode_calldata(selector, prog, inp)?);
    }
    let probes = if check_malformed && let Some(first_data) = calldatas.first() {
        Some(build_malformed_probes(selector, first_data))
    } else {
        None
    };
    check_anvil_calldatas(node, address, prog, inputs, expected, &calldatas, probes.as_ref().map(|p| p.as_slice()))
}

fn check_anvil_calldatas(
    node: &Node,
    address: &str,
    prog: &SpecProgram,
    inputs: &[SpecInput],
    expected: &ExpectedOutcomes,
    calldatas: &[Vec<u8>],
    probes: Option<&[MalformedProbe]>,
) -> Result<Option<Disagreement>> {
    // Combine malformed calls into the same `call_batch` as normal inputs so single-contract
    // Anvil verification uses a single JSON-RPC round-trip.
    let mut calls: Vec<(&[u8], u64)> = Vec::with_capacity(calldatas.len() + probes.map_or(0, <[MalformedProbe]>::len));
    for data in calldatas {
        calls.push((data.as_slice(), 0));
    }
    if let Some(p) = probes {
        for (_, data, value_wei) in p {
            calls.push((data.as_slice(), *value_wei));
        }
    }

    let outcomes = node.call_batch(address, &calls)?;
    let (normal_outcomes, malformed_outcomes) = outcomes.split_at(inputs.len());
    if let Some(d) = check_anvil_outcomes(prog, inputs, expected, normal_outcomes) {
        return Ok(Some(d));
    }
    if let Some(p) = probes
        && let Some(d) = check_malformed_outcomes(p, malformed_outcomes, &inputs[0], None)
    {
        return Ok(Some(d));
    }
    Ok(None)
}

// ---------------------------------------------------------------------------
// Shared Encoding & ABI Helpers
// ---------------------------------------------------------------------------

fn pure_input_scalar(inp: &SpecInput, crate_name: &str) -> Result<u128> {
    match inp {
        SpecInput::U8(v) => Ok(u128::from(*v)),
        SpecInput::U16(v) => Ok(u128::from(*v)),
        SpecInput::Word(_) => bail!("unexpected word input for pure crate `{crate_name}`"),
    }
}

fn pure_input_from_scalar(prog: &SpecProgram, x: u128) -> SpecInput {
    match prog {
        SpecProgram::U8(_) => SpecInput::U8(x as u8),
        SpecProgram::U16(_) => SpecInput::U16(x as u16),
        SpecProgram::Word(_) => unreachable!("pure crate"),
    }
}

fn predecode_word_limbs(prog: &SpecProgram, inputs: &[SpecInput]) -> Vec<Option<Vec<u128>>> {
    let SpecProgram::Word(wp) = prog else {
        return Vec::new();
    };
    inputs
        .iter()
        .map(|inp| match inp {
            SpecInput::Word(words) => decode_word_input_limbs(wp, words),
            _ => None,
        })
        .collect()
}

fn expected_output_words(prog: &SpecProgram) -> usize {
    match prog {
        SpecProgram::U8(_) | SpecProgram::U16(_) => 1,
        SpecProgram::Word(wp) => wp.binding.return_order.len(),
    }
}

fn classify_disagreement(expected: &SpecOutcome, observed: &SpecOutcome) -> DisagreementKind {
    match (expected, observed) {
        (SpecOutcome::Return(_), SpecOutcome::Return(_)) | (SpecOutcome::Revert, SpecOutcome::Revert) => {
            DisagreementKind::WrongResult
        }
        (SpecOutcome::Return(_), SpecOutcome::Revert) | (SpecOutcome::Revert, SpecOutcome::Return(_)) => {
            DisagreementKind::WrongAdmission
        }
    }
}

#[inline]
fn is_canonical_decimal(s: &str) -> bool {
    !s.is_empty() && (s.len() == 1 || !s.starts_with('0')) && s.bytes().all(|b| b.is_ascii_digit())
}

fn decode_word_input_limbs(wp: &WordProg, words: &[String]) -> Option<Vec<u128>> {
    if words.len() != wp.binding.inputs.len() {
        return None;
    }
    let mut out = Vec::with_capacity(wp.entry.params);
    for (raw, ty) in words.iter().zip(&wp.binding.inputs) {
        if !is_canonical_decimal(raw) {
            return None;
        }
        match ty {
            WordAbiInput::Uint64 => {
                if raw.len() > 20 {
                    return None;
                }
                let v: u64 = raw.parse().ok()?;
                out.push(u128::from(v));
            }
            WordAbiInput::Uint256 => {
                if raw.len() <= 38 {
                    let v: u128 = raw.parse().ok()?;
                    out.push(v);
                    out.push(0);
                } else {
                    let n = parse_value(raw, AbiType::Uint256).ok()?;
                    let [lo, hi] = limbs(&n);
                    out.push(lo);
                    out.push(hi);
                }
            }
        }
    }
    if out.len() == wp.entry.params { Some(out) } else { None }
}

fn scalars_to_abi_words(ret: WordTy, scalars: &[u128]) -> Option<Vec<String>> {
    match ret {
        WordTy::Bool => {
            let [v] = scalars else { return None };
            Some(vec![v.to_string()])
        }
        WordTy::Tuple(n) if n >= 2 && n.is_multiple_of(2) && scalars.len() == n => {
            let mut out = Vec::with_capacity(n / 2);
            for pair in scalars.as_chunks::<2>().0 {
                if pair[1] == 0 {
                    out.push(pair[0].to_string());
                } else {
                    out.push(from_limbs(pair[0], pair[1]).to_string());
                }
            }
            Some(out)
        }
        _ => None,
    }
}

fn assemble_word_abi_outcome(wp: &WordProg, entry_scalars: &[u128], extra_scalars: Option<&[u128]>) -> SpecOutcome {
    let Some(mut all_words) = scalars_to_abi_words(wp.entry.ret, entry_scalars) else {
        return SpecOutcome::Revert;
    };
    if let Some(extra) = &wp.extra_entry {
        let Some(sc) = extra_scalars else {
            return SpecOutcome::Revert;
        };
        let Some(more) = scalars_to_abi_words(extra.ret, sc) else {
            return SpecOutcome::Revert;
        };
        all_words.extend(more);
    }
    let mut ordered = Vec::with_capacity(wp.binding.return_order.len());
    for &idx in &wp.binding.return_order {
        let Some(w) = all_words.get(idx) else {
            return SpecOutcome::Revert;
        };
        ordered.push(w.clone());
    }
    SpecOutcome::Return(ordered)
}

fn encode_anvil_calldatas(
    selector: [u8; 4],
    prog: &SpecProgram,
    inputs: &[SpecInput],
    word_limbs: &[Option<Vec<u128>>],
) -> Result<Vec<Vec<u8>>> {
    let mut calldatas = Vec::with_capacity(inputs.len());
    match prog {
        SpecProgram::U8(_) => {
            for inp in inputs {
                let SpecInput::U8(x) = inp else { bail!("input family does not match program family") };
                let mut data = Vec::with_capacity(4 + 32);
                data.extend_from_slice(&selector);
                data.extend_from_slice(&word(u128::from(*x)));
                calldatas.push(data);
            }
        }
        SpecProgram::U16(_) => {
            for inp in inputs {
                let SpecInput::U16(x) = inp else { bail!("input family does not match program family") };
                let mut data = Vec::with_capacity(4 + 32);
                data.extend_from_slice(&selector);
                data.extend_from_slice(&word(u128::from(*x)));
                calldatas.push(data);
            }
        }
        SpecProgram::Word(wp) => {
            for (idx, inp) in inputs.iter().enumerate() {
                if let Some(Some(limb_slice)) = word_limbs.get(idx) {
                    let mut data = Vec::with_capacity(4 + 32 * wp.binding.inputs.len());
                    data.extend_from_slice(&selector);
                    let mut cursor = 0usize;
                    for ty in &wp.binding.inputs {
                        match ty {
                            WordAbiInput::Uint256 => {
                                let lo = limb_slice[cursor];
                                let hi = limb_slice[cursor + 1];
                                cursor += 2;
                                data.extend_from_slice(&hi.to_be_bytes());
                                data.extend_from_slice(&lo.to_be_bytes());
                            }
                            WordAbiInput::Uint64 => {
                                let lo = limb_slice[cursor];
                                cursor += 1;
                                data.extend_from_slice(&[0u8; 16]);
                                data.extend_from_slice(&lo.to_be_bytes());
                            }
                        }
                    }
                    calldatas.push(data);
                } else {
                    calldatas.push(encode_calldata(selector, prog, inp)?);
                }
            }
        }
    }
    Ok(calldatas)
}

fn encode_calldata(selector: [u8; 4], prog: &SpecProgram, input: &SpecInput) -> Result<Vec<u8>> {
    match (prog, input) {
        (SpecProgram::U8(_), SpecInput::U8(x)) => {
            let mut data = Vec::with_capacity(4 + 32);
            data.extend_from_slice(&selector);
            data.extend_from_slice(&word(u128::from(*x)));
            Ok(data)
        }
        (SpecProgram::U16(_), SpecInput::U16(x)) => {
            let mut data = Vec::with_capacity(4 + 32);
            data.extend_from_slice(&selector);
            data.extend_from_slice(&word(u128::from(*x)));
            Ok(data)
        }
        (SpecProgram::Word(wp), SpecInput::Word(words)) => {
            if words.len() != wp.binding.inputs.len() {
                bail!("word input length {} does not match binding arity {}", words.len(), wp.binding.inputs.len());
            }
            let mut data = Vec::with_capacity(4 + 32 * words.len());
            data.extend_from_slice(&selector);
            for raw in words {
                if raw.len() <= 38 && is_canonical_decimal(raw) {
                    let v: u128 = raw.parse().with_context(|| format!("invalid canonical uint256 word `{raw}`"))?;
                    data.extend_from_slice(&word(v));
                } else {
                    let n = parse_value(raw, AbiType::Uint256)
                        .with_context(|| format!("invalid canonical uint256 word `{raw}`"))?;
                    data.extend_from_slice(&to_word(&n));
                }
            }
            Ok(data)
        }
        _ => bail!("input family does not match program family"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diff::spec::distinguishing_cases;

    #[test]
    fn distinguishing_cases_pass_analysis_interpreter_and_yul_without_anvil() {
        for (i, case) in distinguishing_cases().iter().enumerate() {
            let inputs: Vec<SpecInput> = case.vectors.iter().map(|(inp, _)| inp.clone()).collect();
            let res =
                check_program(&case.program, &format!("dc_{i}"), &inputs, Fault::None, None).expect("check_program");
            assert!(res.reached_validator, "case {}", case.name);
            assert!(res.reached_interp, "case {}", case.name);
            assert!(res.reached_yul, "case {}", case.name);
            assert!(res.disagreement.is_none(), "unexpected disagreement in {}: {:?}", case.name, res.disagreement);
            // Non-piecewise u16 branches are intentionally rejected by analysis::shape; u8 & word reach analysis.
            if matches!(case.program, SpecProgram::U8(_) | SpecProgram::Word(_)) {
                assert!(res.reached_analysis, "expected analysis to model {}", case.name);
            } else {
                assert!(res.rejected_by_analysis.is_some(), "expected non-piecewise u16 rejected by analysis");
            }
        }
    }

    #[test]
    fn interpreter_fault_injection_produces_exact_disagreement_kinds() {
        let cases = distinguishing_cases();
        // u8 x + 2 on [253, 254]
        let case = &cases[3];
        let inputs: Vec<SpecInput> = case.vectors.iter().map(|(i, _)| i.clone()).collect();

        let wr =
            check_program(&case.program, "fault_wr", &inputs, Fault::WrongResult, None).expect("wrong result check");
        let d = wr.disagreement.expect("should detect WrongResult");
        assert_eq!(d.layer, Layer::Interpreter);
        assert_eq!(d.kind, DisagreementKind::WrongResult);

        let wa = check_program(&case.program, "fault_wa", &inputs, Fault::WrongAdmission, None)
            .expect("wrong admission check");
        let d = wa.disagreement.expect("should detect WrongAdmission");
        assert_eq!(d.layer, Layer::Interpreter);
        assert_eq!(d.kind, DisagreementKind::WrongAdmission);
    }

    #[test]
    fn word_decoders_reject_non_canonical_and_overflowing_decimals() {
        let cases = distinguishing_cases();
        let word_case = cases.iter().find(|c| c.name == "word_mul_or_div_inline").expect("word case");
        let SpecProgram::Word(wp) = &word_case.program else { panic!("expected word program") };

        let too_big = (BigUint::from(1u8) << 256u32).to_string();
        for bad in ["", "+1", "1_0", "01", &too_big] {
            let words = vec!["0".to_owned(), bad.to_owned(), "1".to_owned(), "1".to_owned()];
            assert!(decode_word_input_limbs(wp, &words).is_none(), "expected decode rejection for `{bad}`");
            assert!(
                encode_calldata([1, 2, 3, 4], &word_case.program, &SpecInput::Word(words)).is_err(),
                "expected encode_calldata rejection for `{bad}`"
            );
        }
    }

    #[test]
    fn yul_fault_injection_rewrites_return_and_guards() {
        let sample_yul = "\
object \"Demo\" {
    code {
        datacopy(0, dataoffset(\"Runtime\"), datasize(\"Runtime\"))
        return(0, datasize(\"Runtime\"))
    }
    object \"Runtime\" {
        code {
            if callvalue() { revert(0, 0) }
            switch shr(224, calldataload(0))
            case 0x12345678 {
                if iszero(eq(calldatasize(), 36)) { revert(0, 0) }
                let a_0 := calldataload(4)
                if gt(a_0, 255) { revert(0, 0) }
                mstore(0, fn_add_two(a_0))
                return(0, 32)
            }
            default { revert(0, 0) }

            function fn_add_two(p_0) -> r {
                if gt(p_0, 253) { revert(0, 0) }
                let t_1 := add(p_0, 2)
                r := t_1
                leave
            }
        }
    }
}
";
        let wr = inject_yul_fault(sample_yul, Fault::WrongResult);
        assert!(wr.contains("mstore(0, xor(fn_add_two(a_0), 1))"), "{wr}");

        let wa = inject_yul_fault(sample_yul, Fault::WrongAdmission);
        assert!(wa.contains("if gt(a_0, 255) { revert(0, 0) }"), "dispatcher guard kept: {wa}");
        assert!(!wa.contains("if gt(p_0, 253) { revert(0, 0) }"), "strict-op guard dropped: {wa}");
    }
}
