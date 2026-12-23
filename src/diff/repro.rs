//! Self-contained reproducer bundles (`barchan.repro/1`) and standalone clean-checkout replay
//! for RFC 0022 differential testing.

use std::fs;
use std::path::Path;

use anyhow::{Context, Result, anyhow, bail};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::{Value, json};

use crate::RATTLE_REVISION;
use crate::diff::emit::emit_mir;
use crate::diff::exec::{
    AnvilContext, Compiler, Disagreement, DisagreementKind, Fault, Layer, SYNTHETIC_COMPILER_HASH,
    check_single_layer_with_probe,
};
use crate::diff::shrink::ShrinkResult;
use crate::diff::spec::{SpecInput, SpecOutcome, SpecProgram};
use crate::mir::export;
use crate::mir::validate::validate_export;
use crate::tools::anvil::{self, Node};
use crate::tools::solc;

/// Schema identifier for saved RFC 0022 differential reproducer bundles.
pub const REPRO_SCHEMA: &str = "barchan.repro/1";

/// Pinned tool versions recorded alongside a reproducer bundle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ToolVersions {
    /// `barchan` Cargo package version.
    pub barchan: String,
    /// Pinned Rattle git revision (`RATTLE_REVISION`).
    pub rattle_revision: String,
    /// Pinned `solc` version string.
    pub solc: String,
    /// Pinned Anvil version string.
    pub anvil: String,
}

impl ToolVersions {
    /// Captures the currently pinned tool versions compiled into `barchan`.
    pub fn current() -> Self {
        Self {
            barchan: env!("CARGO_PKG_VERSION").to_owned(),
            rattle_revision: RATTLE_REVISION.to_owned(),
            solc: solc::VERSION.to_owned(),
            anvil: anvil::VERSION.to_owned(),
        }
    }

    /// Serializes tool versions into JSON.
    pub fn to_json(&self) -> Value {
        json!({
            "barchan": self.barchan,
            "rattle_revision": self.rattle_revision,
            "solc": self.solc,
            "anvil": self.anvil,
        })
    }

    /// Parses tool versions from JSON.
    pub fn from_json(v: &Value) -> Result<Self> {
        Ok(Self {
            barchan: req_str(v, "barchan")?.to_owned(),
            rattle_revision: req_str(v, "rattle_revision")?.to_owned(),
            solc: req_str(v, "solc")?.to_owned(),
            anvil: req_str(v, "anvil")?.to_owned(),
        })
    }
}

/// Statistics recorded when a reproducer was minimized by [`crate::diff::shrink`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReductionStats {
    /// AST size before shrinking.
    pub original_size: usize,
    /// AST size after shrinking.
    pub reduced_size: usize,
    /// Number of candidate checks executed during shrinking.
    pub steps: usize,
}

impl ReductionStats {
    /// Serializes reduction stats into JSON.
    pub fn to_json(&self) -> Value {
        json!({
            "original_size": self.original_size,
            "reduced_size": self.reduced_size,
            "steps": self.steps,
        })
    }

    /// Parses reduction stats from JSON.
    pub fn from_json(v: &Value) -> Result<Self> {
        Ok(Self {
            original_size: req_usize(v, "original_size")?,
            reduced_size: req_usize(v, "reduced_size")?,
            steps: req_usize(v, "steps")?,
        })
    }
}

/// A self-contained, replayable differential testing reproducer bundle (`barchan.repro/1`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reproducer {
    /// Schema string, always [`REPRO_SCHEMA`].
    pub schema: String,
    /// Campaign RNG seed that produced the failing program.
    pub seed: u64,
    /// Zero-based program index in the campaign.
    pub program_index: usize,
    /// Pinned toolchain versions active when the reproducer was captured.
    pub tool_versions: ToolVersions,
    /// The profile that lowered and compiled the program.
    pub profile: solc::Profile,
    /// Controlled fault mode active during capture (`none` for genuine bugs).
    pub fault: Fault,
    /// Layer at which the disagreement occurred.
    pub failing_layer: Layer,
    /// Kind of disagreement (`wrong-result` or `wrong-admission`).
    pub disagreement_kind: DisagreementKind,
    /// Independently computed expected outcome.
    pub expected: SpecOutcome,
    /// Observed outcome at `failing_layer`.
    pub observed: SpecOutcome,
    /// Concrete failing input.
    pub input: SpecInput,
    /// Specification AST of the (optionally reduced) failing program.
    pub spec: SpecProgram,
    /// Complete lowered `barchan-mir` text matching `spec`.
    pub mir_text: String,
    /// Optional `EVM.json` version 2 contract plan matching `spec`.
    pub plan_json: Option<String>,
    /// Optional shrinking statistics if the reproducer was minimized.
    pub reduction: Option<ReductionStats>,
    /// Optional malformed-call probe identifier when the disagreement came from malformed-call checking.
    pub malformed_probe: Option<String>,
}

impl Reproducer {
    /// Builds a self-contained [`Reproducer`] directly from a [`Disagreement`] and optional
    /// [`ShrinkResult`], lowering `spec` to exact MIR and plan text.
    #[allow(clippy::too_many_arguments)]
    pub fn from_disagreement(
        seed: u64,
        program_index: usize,
        crate_name: &str,
        profile: solc::Profile,
        fault: Fault,
        spec: SpecProgram,
        disagreement: &Disagreement,
        reduction: Option<ReductionStats>,
    ) -> Result<Self> {
        let emitted = emit_mir(&spec, crate_name, SYNTHETIC_COMPILER_HASH)?;
        Ok(Self {
            schema: REPRO_SCHEMA.to_owned(),
            seed,
            program_index,
            tool_versions: ToolVersions::current(),
            profile,
            fault,
            failing_layer: disagreement.layer,
            disagreement_kind: disagreement.kind,
            expected: disagreement.expected.clone(),
            observed: disagreement.observed.clone(),
            input: disagreement.input.clone(),
            spec,
            mir_text: emitted.mir_text,
            plan_json: emitted.plan_json,
            reduction,
            malformed_probe: disagreement.malformed_probe.clone(),
        })
    }

    /// Builds a [`Reproducer`] from a [`ShrinkResult`].
    pub fn from_shrink(
        seed: u64,
        program_index: usize,
        crate_name: &str,
        profile: solc::Profile,
        fault: Fault,
        shrunk: &ShrinkResult,
    ) -> Result<Self> {
        let stats = ReductionStats {
            original_size: shrunk.original_size,
            reduced_size: shrunk.reduced_size,
            steps: shrunk.steps,
        };
        Self::from_disagreement(
            seed,
            program_index,
            crate_name,
            profile,
            fault,
            shrunk.program.clone(),
            &shrunk.disagreement,
            Some(stats),
        )
    }

    /// Serializes this reproducer bundle into a JSON value.
    pub fn to_json(&self) -> Value {
        let mut obj = json!({
            "schema": self.schema,
            "seed": self.seed,
            "program_index": self.program_index,
            "tool_versions": self.tool_versions.to_json(),
            "profile": self.profile.name(),
            "fault": self.fault.as_str(),
            "failing_layer": self.failing_layer.as_str(),
            "disagreement_kind": self.disagreement_kind.as_str(),
            "expected": self.expected.to_json(),
            "observed": self.observed.to_json(),
            "input": self.input.to_json(),
            "spec": self.spec.to_json(),
            "mir_text": self.mir_text,
            "plan_json": self.plan_json,
            "reduction": self.reduction.as_ref().map(ReductionStats::to_json),
        });
        if let Some(probe) = &self.malformed_probe {
            obj["malformed_probe"] = json!(probe);
        }
        obj
    }

    /// Parses a [`Reproducer`] bundle from JSON, checking its schema tag.
    pub fn from_json(v: &Value) -> Result<Self> {
        let schema = req_str(v, "schema")?.to_owned();
        if schema != REPRO_SCHEMA {
            bail!(
                "unsupported reproducer schema `{schema}`; expected `{REPRO_SCHEMA}`{}",
                crate::legacy::schema_note(&schema)
            );
        }
        let plan_json = match v.get("plan_json") {
            None | Some(Value::Null) => None,
            Some(s) => {
                Some(s.as_str().ok_or_else(|| anyhow!("field `plan_json`: expected string or null"))?.to_owned())
            }
        };
        let reduction = match v.get("reduction") {
            None | Some(Value::Null) => None,
            Some(obj) => Some(ReductionStats::from_json(obj)?),
        };
        let malformed_probe = match v.get("malformed_probe") {
            None | Some(Value::Null) => None,
            Some(s) => {
                Some(s.as_str().ok_or_else(|| anyhow!("field `malformed_probe`: expected string or null"))?.to_owned())
            }
        };
        // A bundle from before the campaign took a profile ran the default one.
        let profile = match v.get("profile") {
            None => solc::Profile::Default,
            Some(_) => {
                let name = req_str(v, "profile")?;
                solc::Profile::parse(name).ok_or_else(|| anyhow!("field `profile`: unknown profile `{name}`"))?
            }
        };
        Ok(Self {
            schema,
            seed: req_u64(v, "seed")?,
            program_index: req_usize(v, "program_index")?,
            tool_versions: ToolVersions::from_json(req_field(v, "tool_versions")?)?,
            profile,
            fault: Fault::from_json(req_field(v, "fault")?)?,
            failing_layer: Layer::from_json(req_field(v, "failing_layer")?)?,
            disagreement_kind: DisagreementKind::from_json(req_field(v, "disagreement_kind")?)?,
            expected: SpecOutcome::from_json(req_field(v, "expected")?)?,
            observed: SpecOutcome::from_json(req_field(v, "observed")?)?,
            input: SpecInput::from_json(req_field(v, "input")?)?,
            spec: SpecProgram::from_json(req_field(v, "spec")?)?,
            mir_text: req_str(v, "mir_text")?.to_owned(),
            plan_json,
            reduction,
            malformed_probe,
        })
    }

    /// Writes this reproducer as pretty-printed JSON with a trailing newline to `path`.
    pub fn write_file(&self, path: &Path) -> Result<()> {
        if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
            fs::create_dir_all(parent).with_context(|| format!("could not create directory {}", parent.display()))?;
        }
        let mut text = serde_json::to_string_pretty(&self.to_json()).context("could not serialize reproducer JSON")?;
        text.push('\n');
        fs::write(path, text).with_context(|| format!("could not write {}", path.display()))
    }

    /// Reads and validates a [`Reproducer`] bundle from `path`.
    pub fn read_file(path: &Path) -> Result<Self> {
        let text = fs::read_to_string(path).with_context(|| format!("could not read reproducer {}", path.display()))?;
        let value: Value =
            serde_json::from_str(&text).with_context(|| format!("{} is not valid JSON", path.display()))?;
        Self::from_json(&value).with_context(|| format!("invalid reproducer in {}", path.display()))
    }
}

impl Serialize for Reproducer {
    fn serialize<S: Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
        self.to_json().serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for Reproducer {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
        let value = Value::deserialize(deserializer)?;
        Reproducer::from_json(&value).map_err(serde::de::Error::custom)
    }
}

/// Outcome of replaying a saved [`Reproducer`] bundle via [`replay`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayResult {
    /// Whether the exact recorded disagreement (`failing_layer`, `disagreement_kind`, `expected`,
    /// `observed`) reproduced cleanly.
    pub reproduced: bool,
    /// Layer executed during replay.
    pub layer: Layer,
    /// Independently recomputed expected outcome from `repro.spec.eval(&repro.input)`.
    pub expected: SpecOutcome,
    /// Outcome observed during replay.
    pub observed: SpecOutcome,
    /// Concrete disagreement observed during replay, if any.
    pub disagreement: Option<Disagreement>,
    /// Human-readable replay summary.
    pub detail: String,
}

/// Replays a saved [`Reproducer`] standalone from any clean checkout without running the original
/// campaign search.
///
/// Verifies internal bundle consistency (`mir_text` and `plan_json` match `emit_mir(&repro.spec)`),
/// re-validates the MIR export, independently re-evaluates `repro.spec.eval(&repro.input)`, and
/// executes `repro.failing_layer` with `repro.fault`.
pub fn replay(repro: &Reproducer, solc: Option<&Path>, anvil: Option<&Path>) -> Result<ReplayResult> {
    if repro.schema != REPRO_SCHEMA {
        bail!(
            "unsupported reproducer schema `{}`; expected `{REPRO_SCHEMA}`{}",
            repro.schema,
            crate::legacy::schema_note(&repro.schema)
        );
    }

    // 1. Parse and validate the recorded MIR text, and verify it matches `emit_mir(&repro.spec)`.
    let parsed = export::parse(&repro.mir_text).context("reproducer mir_text failed to parse")?;
    validate_export(&parsed).context("reproducer mir_text failed validation")?;
    let compiler_hash = parsed.compiler.to_string();
    let re_emitted = emit_mir(&repro.spec, &parsed.crate_name, &compiler_hash)
        .context("could not re-emit MIR from reproducer spec")?;
    if re_emitted.mir_text != repro.mir_text {
        bail!("reproducer mir_text does not match emit_mir(&repro.spec)");
    }
    if re_emitted.plan_json != repro.plan_json {
        bail!("reproducer plan_json does not match emit_mir(&repro.spec)");
    }

    // 2. Independently recompute the specification outcome (malformed-call probes always expect Revert).
    let recomputed_expected =
        if repro.malformed_probe.is_some() { SpecOutcome::Revert } else { repro.spec.eval(&repro.input) };
    if recomputed_expected != repro.expected {
        bail!(
            "reproducer expected outcome {:?} does not match expected {:?} for replay",
            repro.expected,
            recomputed_expected
        );
    }

    // 3. Execute the recorded failing layer directly (starting a disposable Anvil only when needed).
    let maybe_node = if repro.failing_layer == Layer::Anvil {
        let anvil_bin = anvil.unwrap_or_else(|| Path::new("anvil"));
        Some(Node::start_without_tracing(anvil_bin)?)
    } else {
        None
    };
    let anvil_ctx = maybe_node.as_ref().map(|node| AnvilContext {
        compiler: Compiler { solc: solc.unwrap_or_else(|| Path::new("solc")), profile: repro.profile },
        node,
    });

    let disagreement = check_single_layer_with_probe(
        &repro.spec,
        &parsed.crate_name,
        &repro.input,
        repro.failing_layer,
        repro.fault,
        anvil_ctx.as_ref(),
        repro.malformed_probe.as_deref(),
    )?;

    match disagreement {
        Some(d) => {
            let exact_match = d.layer == repro.failing_layer
                && d.kind == repro.disagreement_kind
                && d.expected == repro.expected
                && d.observed == repro.observed
                && d.malformed_probe == repro.malformed_probe;
            let detail = if exact_match {
                format!("reproduced exact {} disagreement ({}) at layer {}", d.kind, d.detail, d.layer)
            } else {
                format!(
                    "observed different disagreement: recorded ({}, {}, {:?} vs {:?}), replayed ({}, {}, {:?} vs {:?})",
                    repro.failing_layer,
                    repro.disagreement_kind,
                    repro.expected,
                    repro.observed,
                    d.layer,
                    d.kind,
                    d.expected,
                    d.observed
                )
            };
            Ok(ReplayResult {
                reproduced: exact_match,
                layer: d.layer,
                expected: d.expected.clone(),
                observed: d.observed.clone(),
                disagreement: Some(d),
                detail,
            })
        }
        None => Ok(ReplayResult {
            reproduced: false,
            layer: repro.failing_layer,
            expected: recomputed_expected.clone(),
            observed: recomputed_expected,
            disagreement: None,
            detail: format!(
                "no disagreement reproduced at layer {} (expected and observed agreed)",
                repro.failing_layer
            ),
        }),
    }
}

fn req_field<'a>(v: &'a Value, name: &str) -> Result<&'a Value> {
    v.get(name).ok_or_else(|| anyhow!("missing field `{name}`"))
}

fn req_str<'a>(v: &'a Value, name: &str) -> Result<&'a str> {
    req_field(v, name)?.as_str().ok_or_else(|| anyhow!("field `{name}`: expected string"))
}

fn req_u64(v: &Value, name: &str) -> Result<u64> {
    req_field(v, name)?.as_u64().ok_or_else(|| anyhow!("field `{name}`: expected u64"))
}

fn req_usize(v: &Value, name: &str) -> Result<usize> {
    usize::try_from(req_u64(v, name)?).with_context(|| format!("field `{name}` out of usize range"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diff::exec::check_single_layer;
    use crate::diff::shrink::shrink;
    use crate::diff::spec::distinguishing_cases;

    #[test]
    fn reproducer_round_trips_and_replays_standalone() {
        let cases = distinguishing_cases();
        let prog = &cases[4].program; // word_mul_or_div_inline
        let input = &cases[4].vectors[0].0; // (0, 7, 3, 0) -> 21
        let initial = check_single_layer(prog, "repro_test", input, Layer::Interpreter, Fault::WrongResult, None)
            .expect("check")
            .expect("must disagree");

        let shrunk = shrink(prog, input, &initial, &mut |cand_p, cand_i| {
            check_single_layer(cand_p, "repro_test", cand_i, Layer::Interpreter, Fault::WrongResult, None)
                .ok()
                .flatten()
        });

        let repro = Reproducer::from_shrink(123, 4, "repro_test", solc::Profile::Default, Fault::WrongResult, &shrunk)
            .expect("build repro");
        assert!(repro.to_json().get("malformed_probe").is_none());
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("repro.json");
        repro.write_file(&path).expect("write");
        let loaded = Reproducer::read_file(&path).expect("read");
        assert_eq!(repro, loaded);

        let res = replay(&loaded, None, None).expect("replay");
        assert!(res.reproduced, "expected replay to reproduce: {}", res.detail);
        assert_eq!(res.layer, Layer::Interpreter);
        assert!(res.disagreement.is_some());
    }

    #[test]
    fn malformed_probe_reproducer_round_trips() {
        let cases = distinguishing_cases();
        let prog = &cases[3].program; // u8 x + 2
        let input = &cases[3].vectors[0].0; // x = 253 (normal eval returns 255, malformed probe expects Revert)
        let disagreement = Disagreement {
            layer: Layer::Anvil,
            kind: DisagreementKind::WrongAdmission,
            input: input.clone(),
            expected: SpecOutcome::Revert,
            observed: SpecOutcome::Return(vec!["0x".to_owned()]),
            detail: "malformed call (non-zero callvalue (1 wei)) did not revert with empty data".to_owned(),
            malformed_probe: Some("non-zero callvalue (1 wei)".to_owned()),
        };

        let repro = Reproducer::from_disagreement(
            7,
            0,
            "malformed_rt",
            solc::Profile::Default,
            Fault::None,
            prog.clone(),
            &disagreement,
            None,
        )
        .expect("build malformed repro");
        let json_val = repro.to_json();
        assert_eq!(json_val["malformed_probe"], json!("non-zero callvalue (1 wei)"));
        let parsed = Reproducer::from_json(&json_val).expect("parse malformed repro");
        assert_eq!(repro, parsed);

        let mut null_probe = json_val.clone();
        null_probe["malformed_probe"] = Value::Null;
        let parsed_null = Reproducer::from_json(&null_probe).expect("parse null probe");
        assert_eq!(parsed_null.malformed_probe, None);
    }
}
