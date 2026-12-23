//! Canonical recomputable identities and MIR-to-Lean term rendering for RFC 0026.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context, Result};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use super::{ClaimedManifest, LoadedArtifactDir};
use crate::RATTLE_REVISION;
use crate::artifacts::{self, sha256_hex};
use crate::codegen::abi::Abi;
use crate::lang::publish::{Published, SOURCES_FILE};
use crate::mir::export::Export;
use crate::mir::ir::{BinOp, IntTy, Loc, Mode, Op, Operand, Ty};
use crate::tools::solc::{self, Profile};
use crate::wrapper::{self, Wrapper};

/// One `mir.txt` operation line paired with its corresponding Lean `AutoMir.Stmt` term.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirLeanMapping {
    /// Operation location matching `mir.txt` (for example `op 0`, `op 1.then.0`, `op 1.else.1`).
    pub loc: String,
    /// Verbatim operation line from `mir.txt`.
    pub mir_line: String,
    /// Rendered Lean `AutoMir.Stmt` term corresponding to `mir_line`.
    pub lean_term: String,
}

impl MirLeanMapping {
    /// Serializes this mapping entry as a JSON object.
    pub fn to_json(&self) -> Value {
        json!({
            "loc": self.loc,
            "mir_line": self.mir_line,
            "lean_term": self.lean_term,
        })
    }
}

/// Complete MIR-to-Lean term rendering for a supported single-function `u8`/`u16` contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanMirTranslation {
    /// Canonical Lean `AutoMir.Func` term (`{ ty := ..., ops := [...] }`).
    pub term: String,
    /// Lowercase hex SHA-256 digest of `term`'s UTF-8 bytes.
    pub sha256: String,
    /// Op-by-op mapping from every `mir.txt` op line to its Lean `AutoMir.Stmt` term.
    pub op_map: Vec<MirLeanMapping>,
}

/// Recomputable identity for the proved program and its MIR-to-Lean correspondence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProgramIdentity {
    /// Exported crate name.
    pub crate_name: String,
    /// Single exported qualified item name (`<crate>::<fn>`), or `None` for multi-function crates.
    pub item: Option<String>,
    /// Single exported Rattle item ID (decimal string), or `None` for multi-function crates.
    pub item_id: Option<String>,
    /// All exported `(item, item_id)` pairs in export order.
    pub items: Vec<(String, String)>,
    /// Canonical SHA-256 over sorted `(path, sha256)` source input pairs from `build.json`.
    pub sources_sha256: String,
    /// Recorded `proof.crate.verified_mir.sha256` from `build.json`, when present.
    pub verified_mir_sha256: Option<String>,
    /// Lowercase hex SHA-256 of `mir.txt`.
    pub mir_export_sha256: String,
    /// Rendered Lean `AutoMir.Func` term (`{ ty := ..., ops := [...] }`) for single-function `u8`/`u16` exports, or `None` if unsupported.
    pub lean_mir_term: Option<String>,
    /// Lowercase hex SHA-256 of `lean_mir_term`, when `Some`.
    pub lean_mir_term_sha256: Option<String>,
    /// Op-by-op mapping from `mir.txt` lines to Lean `AutoMir.Stmt` terms, when supported.
    pub mir_to_lean_map: Option<Vec<MirLeanMapping>>,
}

impl ProgramIdentity {
    /// Serializes this program identity as JSON.
    pub fn to_json(&self) -> Value {
        let items: Vec<Value> = self.items.iter().map(|(i, id)| json!({ "item": i, "item_id": id })).collect();
        json!({
            "crate_name": self.crate_name,
            "item": self.item,
            "item_id": self.item_id,
            "items": items,
            "sources_sha256": self.sources_sha256,
            "verified_mir_sha256": self.verified_mir_sha256,
            "mir_export_sha256": self.mir_export_sha256,
            "lean_mir_term": self.lean_mir_term,
            "lean_mir_term_sha256": self.lean_mir_term_sha256,
            "mir_to_lean_map": self.mir_to_lean_map.as_ref().map(|m| m.iter().map(MirLeanMapping::to_json).collect::<Vec<_>>()),
        })
    }
}

/// One public ABI endpoint identity with an independently computed Keccak-256 selector.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbiEndpointIdentity {
    /// Public Solidity function name.
    pub name: String,
    /// Canonical ABI signature (for example `increment(uint8)`).
    pub signature: String,
    /// 4-byte Keccak-256 selector (`0x` + 8 lowercase hex digits).
    pub selector: String,
    /// Solidity state mutability (`pure`, `view`, `nonpayable`).
    pub mutability: String,
}

impl AbiEndpointIdentity {
    /// Serializes this endpoint identity as JSON.
    pub fn to_json(&self) -> Value {
        json!({
            "name": self.name,
            "signature": self.signature,
            "selector": self.selector,
            "mutability": self.mutability,
        })
    }
}

/// Recomputable identity for a contract's ABI.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbiIdentity {
    /// Lowercase hex SHA-256 of `abi.json`.
    pub abi_sha256: String,
    /// Ordered ABI endpoints with independently derived selectors.
    pub endpoints: Vec<AbiEndpointIdentity>,
}

impl AbiIdentity {
    /// Serializes this ABI identity as JSON.
    pub fn to_json(&self) -> Value {
        json!({
            "abi_sha256": self.abi_sha256,
            "endpoints": self.endpoints.iter().map(AbiEndpointIdentity::to_json).collect::<Vec<_>>(),
        })
    }
}

/// Recomputable identity for the contract wrapper or declaration configuration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConfigurationIdentity {
    /// Configuration kind: `"pure"`, `"stored-counter"`, `"caller"`, or `"contract-plan"`.
    pub kind: String,
    /// SHA-256 of published `EVM.json`, when present.
    pub wrapper_sha256: Option<String>,
    /// SHA-256 of committed `CONTRACT` declaration input, when present.
    pub declare_sha256: Option<String>,
}

impl ConfigurationIdentity {
    /// Serializes this configuration identity as JSON.
    pub fn to_json(&self) -> Value {
        json!({
            "kind": self.kind,
            "wrapper_sha256": self.wrapper_sha256,
            "declare_sha256": self.declare_sha256,
        })
    }
}

/// Recomputable identity for the compiler and `solc` build profile.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProfileIdentity {
    /// Profile name (`"default"` or `"optimized"`).
    pub name: String,
    /// Exact `evm` JSON object recorded for this profile.
    pub evm: Value,
    /// Pinned `solc` version string.
    pub solc_version: String,
    /// Pinned `vendor/rattle` Git revision.
    pub rattle_revision: String,
    /// Pinned Rattle compiler `SOURCE_HASH`.
    pub compiler_source_hash: String,
}

impl ProfileIdentity {
    /// Serializes this profile identity as JSON.
    pub fn to_json(&self) -> Value {
        json!({
            "name": self.name,
            "evm": self.evm,
            "solc_version": self.solc_version,
            "rattle_revision": self.rattle_revision,
            "compiler_source_hash": self.compiler_source_hash,
        })
    }
}

/// Recomputable identity for generated Yul, creation bytecode, and runtime bytecode.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeIdentity {
    /// SHA-256 of `runtime.hex` file bytes.
    pub runtime_file_sha256: String,
    /// SHA-256 of decoded raw runtime bytecode bytes.
    pub runtime_bytes_sha256: String,
    /// Byte length of decoded runtime bytecode.
    pub runtime_len: usize,
    /// SHA-256 of `creation.hex` file bytes.
    pub creation_file_sha256: String,
    /// SHA-256 of decoded raw creation bytecode bytes.
    pub creation_bytes_sha256: String,
    /// Byte length of decoded creation bytecode.
    pub creation_len: usize,
    /// SHA-256 of `<crate>.yul` file bytes.
    pub yul_sha256: String,
}

impl RuntimeIdentity {
    /// Serializes this runtime identity as JSON.
    pub fn to_json(&self) -> Value {
        json!({
            "runtime_file_sha256": self.runtime_file_sha256,
            "runtime_bytes_sha256": self.runtime_bytes_sha256,
            "runtime_len": self.runtime_len,
            "creation_file_sha256": self.creation_file_sha256,
            "creation_bytes_sha256": self.creation_bytes_sha256,
            "creation_len": self.creation_len,
            "yul_sha256": self.yul_sha256,
        })
    }
}

/// All five canonical, independently recomputable identities for a proved build (RFC 0026).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonicalIdentities {
    /// Proved program, MIR, and Lean term identity.
    pub program: ProgramIdentity,
    /// Public ABI and selector identity.
    pub abi: AbiIdentity,
    /// Wrapper/declaration configuration identity.
    pub configuration: ConfigurationIdentity,
    /// Compiler and `solc` profile identity.
    pub profile: ProfileIdentity,
    /// Yul, creation bytecode, and runtime bytecode identity.
    pub runtime: RuntimeIdentity,
}

impl CanonicalIdentities {
    /// Serializes all five canonical identities as a JSON object.
    pub fn to_json(&self) -> Value {
        json!({
            "program": self.program.to_json(),
            "abi": self.abi.to_json(),
            "configuration": self.configuration.to_json(),
            "profile": self.profile.to_json(),
            "runtime": self.runtime.to_json(),
        })
    }
}

/// Renders a single-function `u8` or `u16` MIR export into canonical Lean `AutoMir.Func` terms and an
/// op-by-op mapping against the verbatim `mir.txt` lines.
///
/// Matches `BarchanVerify.AutoMir.Func.render` byte-for-byte. Returns `None` for multi-function crates,
/// word-profile functions, or operations outside the supported `u8`/`u16` arithmetic and branch fragment.
pub fn render_lean_mir_term(export: &Export, mir_text: &str) -> Option<LeanMirTranslation> {
    if export.functions.len() != 1 {
        return None;
    }
    let func = &export.functions[0];
    let [param_ty] = func.params.as_slice() else {
        return None;
    };
    let ty_s = render_int_ty(param_ty)?;
    if &func.result != param_ty {
        return None;
    }

    let op_lines = extract_mir_op_lines(mir_text);
    let mut op_map = Vec::new();
    let mut top_terms = Vec::with_capacity(func.body.len());

    for (idx, op) in func.body.iter().enumerate() {
        let loc = Loc::top(idx);
        let term = render_op(op, &loc, &op_lines, &mut op_map)?;
        top_terms.push(term);
    }

    let term = format!("{{ ty := {ty_s}, ops := [{}] }}", top_terms.join(", "));
    let sha256 = sha256_hex(term.as_bytes());
    Some(LeanMirTranslation { term, sha256, op_map })
}

fn extract_mir_op_lines(mir_text: &str) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    for line in mir_text.lines() {
        if let Some(rest) = line.strip_prefix("op ")
            && let Some(path) = rest.split_whitespace().next()
        {
            map.insert(format!("op {path}"), line.to_owned());
        }
    }
    map
}

fn render_int_ty(ty: &Ty) -> Option<&'static str> {
    match ty {
        Ty::Int(IntTy { signed: false, bits: 8 }) => Some(".u8"),
        Ty::Int(IntTy { signed: false, bits: 16 }) => Some(".u16"),
        _ => None,
    }
}

fn render_operand(op: &Operand) -> Option<String> {
    match op {
        Operand::Local(id) => Some(format!(".copy {id}")),
        Operand::Const { ty, bits } => Some(format!(".const {} {bits}", render_int_ty(ty)?)),
    }
}

fn render_op(
    op: &Op,
    loc: &Loc,
    op_lines: &BTreeMap<String, String>,
    out_map: &mut Vec<MirLeanMapping>,
) -> Option<String> {
    let loc_str = loc.to_string();
    let mir_line = op_lines.get(&loc_str).cloned().unwrap_or_else(|| loc_str.clone());
    match op {
        Op::Copy { dst, src } => {
            let term = format!(".assignCopy {dst} ({})", render_operand(src)?);
            out_map.push(MirLeanMapping { loc: loc_str, mir_line, lean_term: term.clone() });
            Some(term)
        }
        Op::Binary { dst, op: bin_op, mode, ty, lhs, rhs } => {
            let ty_s = render_int_ty(ty)?;
            let lhs_s = render_operand(lhs)?;
            let rhs_s = render_operand(rhs)?;
            let op_s = match (bin_op, mode) {
                (BinOp::Add, Some(Mode::Strict)) => ".addStrict",
                (BinOp::Sub, Some(Mode::Strict)) => ".subStrict",
                (BinOp::Mul, Some(Mode::Strict)) => ".mulStrict",
                (BinOp::Lt, None) => ".lt",
                _ => return None,
            };
            let term = format!(".assignBin {dst} {op_s} {ty_s} ({lhs_s}) ({rhs_s})");
            out_map.push(MirLeanMapping { loc: loc_str, mir_line, lean_term: term.clone() });
            Some(term)
        }
        Op::Cond { test, then_ops, else_ops } => {
            let test_s = render_operand(test)?;
            let cond_idx = out_map.len();
            out_map.push(MirLeanMapping { loc: loc_str, mir_line, lean_term: String::new() });
            let mut then_terms = Vec::with_capacity(then_ops.len());
            for (k, inner) in then_ops.iter().enumerate() {
                then_terms.push(render_op(inner, &loc.arm(true, k), op_lines, out_map)?);
            }
            let mut else_terms = Vec::with_capacity(else_ops.len());
            for (k, inner) in else_ops.iter().enumerate() {
                else_terms.push(render_op(inner, &loc.arm(false, k), op_lines, out_map)?);
            }
            let term = format!(".cond ({test_s}) [{}] [{}]", then_terms.join(", "), else_terms.join(", "));
            out_map[cond_idx].lean_term = term.clone();
            Some(term)
        }
        Op::Return { value } => {
            let term = format!(".ret ({})", render_operand(value)?);
            out_map.push(MirLeanMapping { loc: loc_str, mir_line, lean_term: term.clone() });
            Some(term)
        }
        Op::Construct { .. } | Op::Call { .. } | Op::Extract { .. } | Op::Unsupported { .. } => None,
    }
}

/// Computes a canonical SHA-256 digest over sorted `(name, sha256)` source input pairs.
pub fn hash_source_inputs(inputs: &[(String, String)]) -> String {
    let mut sorted = inputs.to_vec();
    sorted.sort();
    let mut hasher = Sha256::new();
    for (name, sha) in &sorted {
        hasher.update(name.as_bytes());
        hasher.update([0]);
        hasher.update(sha.as_bytes());
        hasher.update(b"\n");
    }
    hex::encode(hasher.finalize())
}

/// Extracts sorted source `(name, sha256)` pairs from `build.json["inputs"]`, excluding `mir_export`,
/// `crate_mir`, and top-level `EVM.json`.
pub(crate) fn recorded_source_inputs(manifest: ClaimedManifest<'_>) -> Vec<(String, String)> {
    let mut out = Vec::new();
    if let Some(obj) = manifest.value()["inputs"].as_object() {
        for (key, entry) in obj {
            if matches!(key.as_str(), "mir_export" | "crate_mir" | wrapper::FILE) {
                continue;
            }
            let sha = entry.get("sha256").and_then(Value::as_str).unwrap_or_default().to_owned();
            out.push((key.clone(), sha));
        }
    }
    out.sort();
    out
}

/// Computes all five canonical identities from a published artifact directory and its decoded components.
pub fn compute_identities(
    artifact_dir: &Path,
    manifest: &Value,
    export: &Export,
    mir_text: &str,
    abi: &Abi,
    wrapper: Option<&Wrapper>,
    profile: Profile,
) -> Result<CanonicalIdentities> {
    let loaded = LoadedArtifactDir::load(artifact_dir)?;
    compute_identities_from_loaded(&loaded, ClaimedManifest(manifest), export, mir_text, abi, wrapper, profile)
}

/// Computes all five canonical identities from an already-loaded [`LoadedArtifactDir`] without re-reading disk.
pub(crate) fn compute_identities_from_loaded(
    loaded: &LoadedArtifactDir,
    manifest: ClaimedManifest<'_>,
    export: &Export,
    mir_text: &str,
    abi: &Abi,
    wrapper: Option<&Wrapper>,
    profile: Profile,
) -> Result<CanonicalIdentities> {
    let source_inputs = recorded_source_inputs(manifest);
    let sources_sha256 = hash_source_inputs(&source_inputs);
    let verified_mir_sha256 = manifest.str("/proof/crate/verified_mir/sha256").map(ToOwned::to_owned);
    let mir_export_sha256 =
        loaded.file_sha256("mir.txt").map(ToOwned::to_owned).unwrap_or_else(|| sha256_hex(mir_text.as_bytes()));
    let lean_translation = render_lean_mir_term(export, mir_text);

    let items: Vec<(String, String)> =
        export.functions.iter().map(|f| (f.qualified_name(), f.item_id.to_string())).collect();
    let (item, item_id) =
        if let [only] = items.as_slice() { (Some(only.0.clone()), Some(only.1.clone())) } else { (None, None) };

    let program = ProgramIdentity {
        crate_name: export.crate_name.clone(),
        item,
        item_id,
        items,
        sources_sha256,
        verified_mir_sha256,
        mir_export_sha256,
        lean_mir_term: lean_translation.as_ref().map(|t| t.term.clone()),
        lean_mir_term_sha256: lean_translation.as_ref().map(|t| t.sha256.clone()),
        mir_to_lean_map: lean_translation.map(|t| t.op_map),
    };

    let abi_sha256 = loaded
        .file_sha256("abi.json")
        .with_context(|| format!("missing regular file {}", loaded.dir.join("abi.json").display()))?
        .to_owned();
    let endpoints = abi
        .functions
        .iter()
        .map(|f| AbiEndpointIdentity {
            name: f.name.clone(),
            signature: f.signature(),
            selector: f.selector_hex(),
            mutability: f.mutability.spelling().to_owned(),
        })
        .collect();
    let abi_id = AbiIdentity { abi_sha256, endpoints };

    let kind = match wrapper {
        None => "pure",
        Some(Wrapper::StoredCounter(_)) => "stored-counter",
        Some(Wrapper::Caller(_)) => "caller",
        Some(Wrapper::Contract(_)) => "contract-plan",
    }
    .to_owned();
    let wrapper_sha256 = loaded.file_sha256(wrapper::FILE).map(ToOwned::to_owned);
    let declare_sha256 = source_inputs.iter().find_map(|(k, sha)| k.ends_with("/CONTRACT").then(|| sha.clone()));
    let configuration = ConfigurationIdentity { kind, wrapper_sha256, declare_sha256 };

    let profile_id = ProfileIdentity {
        name: profile.name().to_owned(),
        evm: artifacts::evm(profile),
        solc_version: manifest.str("/tools/solc").unwrap_or(solc::VERSION).to_owned(),
        rattle_revision: manifest.str("/rattle/revision").unwrap_or(RATTLE_REVISION).to_owned(),
        compiler_source_hash: export.compiler.to_string(),
    };

    let runtime = runtime_identity(loaded, &format!("{}.yul", export.crate_name))?;
    Ok(CanonicalIdentities { program, abi: abi_id, configuration, profile: profile_id, runtime })
}

/// The identity of the published Yul `yul_name` and its bytecode.
fn runtime_identity(loaded: &LoadedArtifactDir, yul_name: &str) -> Result<RuntimeIdentity> {
    let runtime_file_sha256 = loaded
        .file_sha256("runtime.hex")
        .with_context(|| format!("missing regular file {}", loaded.dir.join("runtime.hex").display()))?
        .to_owned();
    let runtime_bytes = loaded
        .runtime_bytes
        .as_deref()
        .with_context(|| format!("{} is not valid hex", loaded.dir.join("runtime.hex").display()))?;
    let runtime_bytes_sha256 = loaded.runtime_bytes_sha256.clone().expect("present with runtime_bytes");
    let creation_file_sha256 = loaded
        .file_sha256("creation.hex")
        .with_context(|| format!("missing regular file {}", loaded.dir.join("creation.hex").display()))?
        .to_owned();
    let creation_bytes = loaded
        .creation_bytes
        .as_deref()
        .with_context(|| format!("{} is not valid hex", loaded.dir.join("creation.hex").display()))?;
    let creation_bytes_sha256 = loaded.creation_bytes_sha256.clone().expect("present with creation_bytes");
    let yul_sha256 = loaded
        .file_sha256(yul_name)
        .with_context(|| format!("missing regular file {}", loaded.dir.join(yul_name).display()))?
        .to_owned();

    Ok(RuntimeIdentity {
        runtime_file_sha256,
        runtime_bytes_sha256,
        runtime_len: runtime_bytes.len(),
        creation_file_sha256,
        creation_bytes_sha256,
        creation_len: creation_bytes.len(),
        yul_sha256,
    })
}

/// The identities of a program's build (RFC 0033). `published` is what `loaded` holds.
pub(crate) fn program_identities(
    loaded: &LoadedArtifactDir,
    manifest: ClaimedManifest<'_>,
    published: &Published,
) -> Result<Value> {
    let export = published.export.as_ref();
    let items: Vec<Value> = export
        .into_iter()
        .flat_map(|e| &e.functions)
        .map(|f| json!({ "item": f.qualified_name(), "item_id": f.item_id.to_string() }))
        .collect();
    let endpoints: Vec<Value> = manifest.value()["endpoints"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|e| json!({ "name": e["name"], "signature": e["signature"], "selector": e["selector"], "mutability": e["mutability"] }))
        .collect();
    Ok(json!({
        "program": {
            "name": published.name,
            "contract": published.program.name,
            "items": items,
            "sources_sha256": hash_source_inputs(&recorded_source_inputs(manifest)),
            "sources_file_sha256": loaded.file_sha256(SOURCES_FILE),
            "mir_export_sha256": published.mir_sha256,
            "verified_mir_sha256": manifest.str("/proof/crate/verified_mir/sha256"),
        },
        "abi": { "abi_sha256": loaded.file_sha256("abi.json"), "endpoints": endpoints },
        "profile": {
            "name": published.profile.name(),
            "evm": artifacts::evm(published.profile),
            "solc_version": solc::VERSION,
            "rattle_revision": manifest.str("/rattle/revision"),
            "compiler_source_hash": export.map(|e| e.compiler.to_string()),
        },
        "runtime": runtime_identity(loaded, &format!("{}.yul", published.name))?.to_json(),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::export;

    #[test]
    fn render_lean_mir_term_handles_u8_add_and_boundary_constants() {
        let template = |k: u8| {
            format!(
                "\
barchan-mir 2
adapter barchan-export 0.2.0
compiler 178810e5606b0129
limits max-type-depth 128
crate demo
target //gen/project/demo:demo
functions 1
function {} demo::step
generics 0 0
entry start
params 1 u8
result u8
locals 2
local 0 param u8
local 1 var u8
ops 2
op 0 assign 1 binary add strict u8 copy 0 const u8 {k}
op 1 return copy 1
end
",
                crate::mir::ir::item_id(&["demo", "step"])
            )
        };

        for k in [0u8, 17, 255] {
            let text = template(k);
            let parsed = export::parse(&text).unwrap();
            let tr = render_lean_mir_term(&parsed, &text).expect("u8 add should render");
            assert_eq!(
                tr.term,
                format!(
                    "{{ ty := .u8, ops := [.assignBin 1 .addStrict .u8 (.copy 0) (.const .u8 {k}), .ret (.copy 1)] }}"
                )
            );
            assert_eq!(tr.sha256, sha256_hex(tr.term.as_bytes()));
            assert_eq!(tr.op_map.len(), 2);
            assert_eq!(tr.op_map[0].loc, "op 0");
            assert_eq!(tr.op_map[0].mir_line, format!("op 0 assign 1 binary add strict u8 copy 0 const u8 {k}"));
            assert_eq!(tr.op_map[0].lean_term, format!(".assignBin 1 .addStrict .u8 (.copy 0) (.const .u8 {k})"));
            assert_eq!(tr.op_map[1].loc, "op 1");
            assert_eq!(tr.op_map[1].mir_line, "op 1 return copy 1");
            assert_eq!(tr.op_map[1].lean_term, ".ret (.copy 1)");
        }
    }

    #[test]
    fn render_lean_mir_term_handles_u16_piecewise_branch() {
        let text = format!(
            "\
barchan-mir 3
adapter barchan-export 0.3.0
compiler 178810e5606b0129
limits max-type-depth 128
crate piecewise
target //gen/project/piecewise:piecewise
functions 1
function {} piecewise::quote
generics 0 0
entry start
params 1 u16
result u16
locals 4
local 0 param u16
local 1 var u16
local 2 var bool
local 3 var u16
ops 3 6
op 0 assign 2 binary lt - u16 copy 0 const u16 7
op 1 cond copy 2 then 1 else 2
op 1.then.0 assign 1 binary add strict u16 copy 0 const u16 3
op 1.else.0 assign 3 binary sub strict u16 copy 0 const u16 7
op 1.else.1 assign 1 binary mul strict u16 copy 3 const u16 5
op 2 return copy 1
end
",
            crate::mir::ir::item_id(&["piecewise", "quote"])
        );
        let parsed = export::parse(&text).unwrap();
        let tr = render_lean_mir_term(&parsed, &text).expect("u16 piecewise should render");
        assert_eq!(tr.op_map.len(), 6);
        assert_eq!(tr.op_map[0].loc, "op 0");
        assert_eq!(tr.op_map[1].loc, "op 1");
        assert_eq!(tr.op_map[2].loc, "op 1.then.0");
        assert_eq!(tr.op_map[3].loc, "op 1.else.0");
        assert_eq!(tr.op_map[4].loc, "op 1.else.1");
        assert_eq!(tr.op_map[5].loc, "op 2");
        assert_eq!(
            tr.term,
            "{ ty := .u16, ops := [.assignBin 2 .lt .u16 (.copy 0) (.const .u16 7), \
             .cond (.copy 2) [.assignBin 1 .addStrict .u16 (.copy 0) (.const .u16 3)] \
             [.assignBin 3 .subStrict .u16 (.copy 0) (.const .u16 7), \
             .assignBin 1 .mulStrict .u16 (.copy 3) (.const .u16 5)], \
             .ret (.copy 1)] }"
        );
    }
}
