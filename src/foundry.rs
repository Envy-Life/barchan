//! RFC 0029: one published build as a Foundry-shaped artifact, for tools that read what `forge build` writes.
//!
//! The artifact adds nothing to the build and changes none of its bytes. It joins what a Solidity tool expects in one
//! file: the ABI, both bytecodes with source maps, method identifiers and a storage layout, in solc's shapes.
//!
//! **Source maps.** Given the crate's `CONTRACT`, the plan is lowered again with comments that name each
//! statement's byte range, and solc maps the bytecode to it. The result must equal the published bytes exactly, so
//! the map describes the deployed code. Each instruction maps to:
//!
//! - the statement whose Yul it came from, a parameter for its decoding, an endpoint's or the constructor's head
//!   for its calldata checks, or the final `return`;
//! - for a proved item or a shared external-call helper, its `item` or `extern` declaration. Several statements
//!   can call one such function, so its code belongs to none of them. A debugger finds the calling statement from the
//!   caller's jump into the function, which solc marks `i`;
//! - the whole file for the selector switch and other shared code.
//!
//! solc maps the switch's comparisons to whatever it printed last, a statement of the endpoint before, so
//! `map_switch` corrects those entries afterwards. A call with an unknown selector thus maps to no endpoint.
//!
//! The optimizer may merge equal `revert(0, 0)` blocks, so a failed check is located by the last conditional jump
//! before the revert rather than by the revert itself. It may also keep constants after the code, which a map does not
//! cover, as in any solc output.
//!
//! Without a `CONTRACT`, each instruction maps to a line of the published Yul, the switch's comparisons to its `switch`
//! line, and `sources` holds only that file. This is always so for a `.barchan` program (RFC 0030), whose generator
//! records no source ranges.
//!
//! **What is missing.** There is no `metadata`, `ast` or documentation: solc never compiled a Solidity source, and
//! the runtime carries no metadata hash. `storageLayout`'s `astId` is the field's index among the declared fields,
//! since no AST exists, and an enum's type identifier has no AST number.
//!
//! **`bytesN` in a program's storage.** Every field takes a whole word, and a program keeps a `bytesN` in the word's
//! high bytes, where Solidity uses the low ones. A field's `offset` says so. A mapping's value has no offset, so its
//! type is `bytes32`, the padded word that is really there.
//!
//! **Chosen slots and contract types.** A field `at` a slot is listed with that slot, in decimal as solc writes every
//! slot, and in slot order. A contract type is `contract Name`, whose identifier has no AST number either.
//!
//! **Created contracts.** `children` gives the ABI, the selectors and the layout of each contract that a program
//! creates. It is absent for a program that creates none. Their code is data after the program's own instructions, and
//! a map covers only those, so no map covers it.

use std::path::Path;

use anyhow::{Context, Result, bail, ensure};
use num_bigint::BigUint;
use serde_json::{Map, Value, json};

use crate::artifacts::{Published, sha256_hex};
use crate::codegen::abi::AbiType;
use crate::codegen::{self, yul};
use crate::contract::Field;
use crate::declare;
use crate::declare::origins::{BodyOrigins, Origins, Span};
use crate::lang::ir::{self, Program, Ty};
use crate::lang::publish;
use crate::mir::ir::IntTy;
use crate::tools::solc::{self, Mapped, MappedCode, Profile};
use crate::wrapper::Wrapper;

/// The schema of the artifact.
pub const SCHEMA: &str = "barchan.foundry-artifact/1";

/// The Foundry-shaped artifact of the published build `p`. `source` is the name and text of the `CONTRACT` it was
/// declared in, which must resolve to exactly the published plan. If the build recorded the file's digest, `source`
/// must be that exact file: the plan holds no parameter or event-field names, and the maps point into the text. Fails
/// if solc does not reproduce the published bytes under the recorded profile.
pub fn artifact(p: &Published, source: Option<(&str, &str)>, solc: &Path) -> Result<Value> {
    let crate_name = &p.export.crate_name;
    let object = yul::object_name(crate_name);
    let yul_name = format!("{crate_name}.yul");
    let mut abi = p.abi.json();
    let (source_name, content, annotated) = match source {
        None => (yul_name.as_str(), p.yul(), map_lines(&yul_name, p.yul())),
        Some((name, text)) => {
            // The name is written inside a quoted solc comment, which takes only ASCII.
            ensure!(
                !name.is_empty() && name.chars().all(|c| matches!(c, ' '..='~') && !matches!(c, '"' | '\\')),
                "`{}` cannot name a source; use printable ASCII without quotes and backslashes",
                name.escape_debug()
            );
            let (plan, origins) = declare::parse_with_origins(text).with_context(|| format!("in {name}"))?;
            let Some(Wrapper::Contract(published)) = &p.wrapper else {
                bail!("{crate_name} was not built from a contract plan, so {name} is not its source");
            };
            ensure!(plan == *published, "{name} declares a different contract from the published {crate_name}");
            let given = sha256_hex(text.as_bytes());
            if let Some(built) = p.source_digest.as_ref().filter(|built| **built != given) {
                bail!(
                    "{name} is not the file that {crate_name} was built from, so its names and positions may be wrong: \
                     build.json records SHA-256 {built} for the CONTRACT it was built from, and the given file has \
                     {given}; give the original file, or build again"
                );
            }
            label(&mut abi, &origins);
            let (_, annotated) = codegen::plan_contract(&plan, &p.export, Some((name, &origins)))?;
            (name, text, annotated)
        }
    };
    // solc gives a file an index only if it is an input, so the annotated Yul stands in under the source's name.
    let mapped = solc::compile_mapped(solc, source_name, &object, &annotated, p.profile)?;
    check_mapped(&mapped, crate_name, &p.creation, &p.runtime, p.profile)?;
    let methods = p.abi.functions.iter().map(|f| (f.signature(), hex::encode(f.selector()).into())).collect();
    let fields = state_fields(p.wrapper.as_ref());
    assemble(Parts { object: &object, source_name, content, abi, mapped, methods, fields, profile: p.profile })
}

/// `artifact` for the published program `p`. Its maps point into the published Yul.
pub fn program_artifact(p: &publish::Published, solc: &Path) -> Result<Value> {
    let source_name = format!("{}.yul", p.name);
    let mapped = solc::compile_mapped(solc, &source_name, p.object(), &map_lines(&source_name, p.yul()), p.profile)?;
    check_mapped(&mapped, &p.name, &p.creation, &p.runtime, p.profile)?;
    let mut artifact = assemble(Parts {
        object: p.object(),
        source_name: &source_name,
        content: p.yul(),
        abi: publish::abi(&p.program),
        mapped,
        methods: method_identifiers(&p.program),
        fields: program_fields(&p.program),
        profile: p.profile,
    })?;
    if !p.program.children.is_empty() {
        artifact["children"] = p.program.children.iter().map(|c| child(&source_name, c)).collect();
    }
    Ok(artifact)
}

/// What a tool needs to talk to a contract that the program creates. It has no artifact of its own, and its code is
/// data in the program's.
fn child(source_name: &str, program: &Program) -> Value {
    let contract = format!("{source_name}:{}", yul::object_name(&program.name));
    let children: Vec<Value> = program.children.iter().map(|c| child(source_name, c)).collect();
    json!({
        "contractName": program.name,
        "abi": publish::abi(program),
        "methodIdentifiers": method_identifiers(program),
        "storageLayout": storage_layout(program_fields(program), &contract),
        "children": children,
    })
}

/// Each entry point's signature and its selector, without `0x`, as `forge build` writes them.
fn method_identifiers(program: &Program) -> Map<String, Value> {
    let methods = publish::selectors(program).into_iter();
    methods.map(|(signature, id)| (signature, id.trim_start_matches("0x").into())).collect()
}

/// The generated `yul`, with comments that map each line of its code to itself in the file `name`.
///
/// Without them solc's maps would mislead: it prints the Yul again, without comments and maybe optimized, and maps to
/// that text, which nobody has.
fn map_lines(name: &str, yul: &str) -> String {
    let mut out = String::new();
    let mut start = 0;
    for line in yul.split_inclusive('\n') {
        let text = line.trim();
        let indent = line.len() - line.trim_start().len();
        if text.starts_with("object ") {
            // solc reads the source list from the comment before each object.
            out += &format!("/// @use-src 0:\"{name}\"\n");
        } else if !(text.is_empty() || text.starts_with("//") || text == "code {" || text == "}") {
            let span = Span { start: start + indent, end: start + indent + text.len() };
            out += &format!("{}\n", span.annotation());
        }
        out += line;
        start += line.len();
    }
    out
}

/// Fails unless the mapped code is exactly the published code, so that the maps describe it.
fn check_mapped(mapped: &Mapped, name: &str, creation: &[u8], runtime: &[u8], profile: Profile) -> Result<()> {
    ensure!(
        mapped.creation.code == creation && mapped.runtime.code == runtime,
        "solc's mapped bytecode for {name} differs from the published bytes under the {profile} profile"
    );
    Ok(())
}

/// The source map of `runtime`, with the selector switch's comparisons mapped to where the switch reads the selector.
///
/// solc ignores the location of a `case` and reuses the last one of the case before. The comparisons are found in the
/// code: both profiles emit them in one straight run after the first `calldataload`, each as a conditional jump after
/// a push of a selector, which `methods` holds. solc drops a comparison whose endpoint does what an unknown selector
/// does, so a selector may be absent.
fn map_switch(runtime: &MappedCode, methods: &Map<String, Value>) -> Result<String> {
    const CALLDATALOAD: u8 = 0x35;
    const JUMPI: u8 = 0x57;
    /// STOP, JUMP, JUMPDEST, RETURN, REVERT and INVALID: a straight run of code ends before or at each.
    const ENDS: [u8; 6] = [0x00, 0x56, 0x5b, 0xf3, 0xfd, 0xfe];

    // A push omits leading zeros, and selector 0 may be tested without one.
    let selectors: Vec<&str> =
        methods.values().map(|id| id.as_str().expect("a selector is a string").trim_start_matches('0')).collect();
    let (mut load, mut end, mut pushed) = (None, None, vec![]);
    let (mut index, mut rest) = (0, runtime.code.as_slice());
    while let Some((op, after)) = rest.split_first().filter(|(op, _)| !ENDS.contains(op)) {
        let width = if (0x60..=0x7f).contains(op) { usize::from(op - 0x5f) } else { 0 };
        let (value, after) = after.split_at_checked(width).context("the runtime code ends inside a push")?;
        (index, rest) = (index + 1, after);
        match *op {
            CALLDATALOAD if load.is_none() => load = Some(index - 1),
            JUMPI if load.is_some() => {
                let compares = |id: &&str| id.is_empty() || pushed.iter().any(|v: &String| v == id);
                if !selectors.iter().any(compares) {
                    break;
                }
                end = Some(index);
                pushed.clear();
            }
            _ => pushed.push(hex::encode(value).trim_start_matches('0').to_owned()),
        }
    }
    let (Some(load), Some(end)) = (load, end) else { return Ok(runtime.source_map.clone()) };

    // An empty entry or field repeats the one before, so the entry after the switch must be written in full.
    let mut fields = ["0", "0", "-1", "-", "0"];
    let entries = runtime.source_map.split(';').enumerate().map(|(i, entry)| {
        for (field, new) in fields.iter_mut().zip(entry.split(':')).filter(|(_, new)| !new.is_empty()) {
            *field = new;
        }
        if i > load && i < end {
            String::new()
        } else if i == end {
            fields.join(":")
        } else {
            entry.to_owned()
        }
    });
    Ok(entries.collect::<Vec<_>>().join(";"))
}

/// What an artifact says about one build.
struct Parts<'a> {
    object: &'a str,
    /// The one source that the maps point into, and its text.
    source_name: &'a str,
    content: &'a str,
    abi: Value,
    mapped: Mapped,
    methods: Map<String, Value>,
    fields: Vec<StateField>,
    profile: Profile,
}

fn assemble(parts: Parts) -> Result<Value> {
    let Parts { object, source_name, content, abi, mapped, methods, fields, profile } = parts;
    let runtime_map = map_switch(&mapped.runtime, &methods)?;
    let contract = format!("{source_name}:{object}");
    let code = |c: &MappedCode| json!({ "object": format!("0x{}", hex::encode(&c.code)), "sourceMap": c.source_map, "linkReferences": {} });
    let mut deployed = code(&mapped.runtime);
    deployed["sourceMap"] = runtime_map.into();
    deployed["immutableReferences"] = json!({});
    Ok(json!({
        "schema": SCHEMA,
        "contractName": object,
        "sourceName": source_name,
        "abi": abi,
        "bytecode": code(&mapped.creation),
        "deployedBytecode": deployed,
        "methodIdentifiers": methods,
        "storageLayout": storage_layout(fields, &contract),
        "sources": { source_name: { "id": 0, "content": content, "sha256": sha256_hex(content.as_bytes()) } },
        "compiler": {
            "name": "barchan",
            "version": env!("CARGO_PKG_VERSION"),
            "backend": { "name": "solc", "version": solc::VERSION, "language": "Yul" },
        },
        "settings": {
            "profile": profile.name(),
            "evmVersion": solc::EVM_VERSION,
            "optimizer": profile.optimizer(),
        },
        "id": 0,
    }))
}

/// Names the ABI's parameters and event fields as `CONTRACT` does. The published ABI leaves them empty.
fn label(abi: &mut Value, origins: &Origins) {
    let params = |b: &BodyOrigins| b.params.iter().map(|p| p.label.clone()).collect();
    let functions: Vec<Vec<String>> = origins.endpoints.iter().map(params).collect();
    let constructor: Vec<Vec<String>> = origins.constructor.iter().map(params).collect();
    for (kind, names) in [("function", &functions), ("constructor", &constructor), ("event", &origins.events)] {
        let entries = abi.as_array_mut().expect("an ABI is an array").iter_mut().filter(|e| e["type"] == kind);
        for (entry, names) in entries.zip(names) {
            let inputs = entry["inputs"].as_array_mut().expect("inputs are an array");
            for (input, name) in inputs.iter_mut().zip(names) {
                input["name"] = name.as_str().into();
            }
        }
    }
}

/// A declared storage field: its root slot, its mapping keys, outermost first, and its value's type.
struct StateField {
    name: String,
    root: BigUint,
    keys: Vec<WordType>,
    ty: WordType,
}

/// A type of one storage word or mapping key, as solc's `storageLayout` describes it.
struct WordType {
    id: String,
    label: String,
    bytes: u16,
    /// Whether the value fills the word's high bytes instead of its low ones.
    left_aligned: bool,
}

impl WordType {
    /// The type that Solidity spells `label`.
    fn elementary(label: String, bytes: u16) -> WordType {
        WordType { id: format!("t_{label}"), label, bytes, left_aligned: false }
    }

    /// `ty` as a word type of the program.
    fn of(program: &Program, ty: &Ty) -> WordType {
        let bytes = match ty {
            Ty::Uint(bits) | Ty::Int(bits) => bits / 8,
            Ty::Bool => 1,
            Ty::Address => 20,
            Ty::Bytes(n) => {
                return WordType { left_aligned: true, ..WordType::elementary(program.abi_name(ty), u16::from(*n)) };
            }
            Ty::Enum(i) => {
                let id = format!("t_enum({})", program.enums[*i].name);
                return WordType { id, label: program.internal_name(ty), bytes: 1, left_aligned: false };
            }
            Ty::Contract(i) => {
                let id = format!("t_contract({})", program.contracts[*i]);
                return WordType { id, label: program.internal_name(ty), bytes: 20, left_aligned: false };
            }
            Ty::DynBytes
            | Ty::String
            | Ty::Struct(_)
            | Ty::Array(..)
            | Ty::List(_)
            | Ty::Map(..)
            | Ty::Unit
            | Ty::Tuple(_) => {
                unreachable!("storage holds word types")
            }
        };
        WordType::elementary(program.abi_name(ty), bytes)
    }
}

impl From<AbiType> for WordType {
    fn from(ty: AbiType) -> WordType {
        let bytes = match ty {
            AbiType::Int(t) => t.bits / 8,
            AbiType::Uint256 => 32,
            AbiType::Bool => 1,
            AbiType::Address => 20,
        };
        WordType::elementary(ty.abi_name(), bytes)
    }
}

/// The wrapper's declared state.
fn state_fields(wrapper: Option<&Wrapper>) -> Vec<StateField> {
    match wrapper {
        Some(Wrapper::Contract(plan)) => {
            let field = |f: &Field| StateField {
                name: f.name.clone(),
                root: f.root.into(),
                keys: f.keys.iter().map(|k| WordType::from(*k)).collect(),
                ty: f.ty.into(),
            };
            plan.state.iter().map(field).collect()
        }
        // RFC 0002 stores one byte and does not name it.
        Some(Wrapper::StoredCounter(c)) => {
            let ty = AbiType::Int(IntTy::U8).into();
            vec![StateField { name: "value".to_owned(), root: c.slot.into(), keys: vec![], ty }]
        }
        Some(Wrapper::Caller(_)) | None => vec![],
    }
}

/// The program's storage, base contracts' fields included.
fn program_fields(program: &Program) -> Vec<StateField> {
    let field = |f: &ir::Field| {
        let mut ty = WordType::of(program, &f.ty);
        if ty.left_aligned && !f.keys.is_empty() {
            ty = WordType::elementary("bytes32".to_owned(), 32);
        }
        let keys = f.keys.iter().map(|k| WordType::of(program, k)).collect();
        StateField { name: f.name.clone(), root: f.slot.clone(), keys, ty }
    };
    program.storage.iter().map(field).collect()
}

/// solc's `storageLayout` for `fields`, in slot order.
fn storage_layout(fields: Vec<StateField>, contract: &str) -> Value {
    let mut types = Map::new();
    let mut storage: Vec<(BigUint, Value)> = fields
        .into_iter()
        .enumerate()
        .map(|(id, StateField { name, root, keys, ty })| {
            let offset = if ty.left_aligned { 32 - ty.bytes } else { 0 };
            let (ty, _) = storage_type(&keys, &ty, &mut types);
            let entry = json!({
                "astId": id, "contract": contract, "label": name, "offset": offset, "slot": root.to_string(),
                "type": ty,
            });
            (root, entry)
        })
        .collect();
    storage.sort_by(|(a, _), (b, _)| a.cmp(b));
    let storage: Vec<Value> = storage.into_iter().map(|(_, entry)| entry).collect();
    json!({ "storage": storage, "types": types })
}

/// Adds a mapping from `keys`, outermost first, to `ty`, and every type inside it, to `types`. Returns its solc type
/// identifier and label.
fn storage_type(keys: &[WordType], ty: &WordType, types: &mut Map<String, Value>) -> (String, String) {
    let Some((key, rest)) = keys.split_first() else {
        let WordType { id, label, bytes, .. } = ty;
        types.insert(id.clone(), json!({ "encoding": "inplace", "label": label, "numberOfBytes": bytes.to_string() }));
        return (id.clone(), label.clone());
    };
    let (key_id, key_label) = storage_type(&[], key, types);
    let (value_id, value_label) = storage_type(rest, ty, types);
    let (id, label) = (format!("t_mapping({key_id},{value_id})"), format!("mapping({key_label} => {value_label})"));
    types.insert(
        id.clone(),
        json!({ "encoding": "mapping", "key": key_id, "label": label, "numberOfBytes": "32", "value": value_id }),
    );
    (id, label)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::export;

    /// Every declared example with a real export that its declarations fit.
    const DECLARED: [(&str, &str); 11] = [
        ("ledger", "contract/real-balance_math"),
        ("ledger_alt", "contract/real-balance_math"),
        ("token", "token/real-token"),
        ("token_alt", "token/real-token"),
        ("managed_token", "managed/real-managed_token"),
        ("managed_token_alt", "managed/real-managed_token"),
        ("word_math", "word_math/real-word_math"),
        ("word_math_alt", "word_math/real-word_math_alt"),
        ("word_div", "word_div/real-word_div"),
        ("word_div_alt", "word_div/real-word_div_alt"),
        ("pool", "pool/real-pool"),
    ];

    fn read(rel: &str) -> String {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(rel);
        std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    }

    #[test]
    fn annotations_are_the_only_change_to_the_published_yul() {
        for (name, mir) in DECLARED {
            let text = read(&format!("rattle/examples/{name}/CONTRACT"));
            let export = export::parse(&read(&format!("tests/fixtures/{mir}.txt"))).unwrap();
            let (plan, origins) = declare::parse_with_origins(&text).unwrap();
            let (_, published) = codegen::contract(&export, Some(&Wrapper::Contract(plan.clone()))).unwrap();
            let (_, annotated) = codegen::plan_contract(&plan, &export, Some(("CONTRACT", &origins))).unwrap();
            let is_annotation = |l: &&str| l.trim_start().starts_with("/// @");
            let stripped: String = annotated.lines().filter(|l| !is_annotation(l)).map(|l| format!("{l}\n")).collect();
            assert_eq!(stripped, published, "{name}");
            assert_eq!(annotated.matches("/// @use-src 0:\"CONTRACT\"").count(), 2, "{name}: one per object");
        }
    }

    #[test]
    fn shared_code_maps_to_its_declaration_and_other_code_to_its_owner() {
        let mut seen = [0; 5];
        for (name, mir) in DECLARED {
            let text = read(&format!("rattle/examples/{name}/CONTRACT"));
            let export = export::parse(&read(&format!("tests/fixtures/{mir}.txt"))).unwrap();
            let (plan, origins) = declare::parse_with_origins(&text).unwrap();
            let (abi, annotated) = codegen::plan_contract(&plan, &export, Some(("CONTRACT", &origins))).unwrap();
            let lines = annotated.lines().map(str::trim).filter(|l| !l.starts_with("// "));
            let lines: Vec<&str> = lines.collect();
            for (i, line) in lines.iter().enumerate() {
                let named = |prefix: &str| line.strip_prefix(prefix)?.split('(').next();
                // Which kind of code starts here, and the declaration that it must map to.
                let (kind, want) = if let Some(f) = named("function fn_") {
                    // An item that only other items call has no declaration.
                    (0, origins.items.get(f).map_or(text.clone(), |_| format!("item {f}(")))
                } else if let Some(f) = named("function ext_") {
                    (1, format!("extern {f}("))
                } else if *line == "default { revert(0, 0) }" {
                    (2, text.clone())
                } else if line.starts_with("datacopy(") {
                    (3, if plan.constructor.is_some() { "constructor(".to_owned() } else { text.clone() })
                } else {
                    continue;
                };
                seen[kind] += 1;
                let span = lines[i - 1].strip_prefix("/// @src 0:").and_then(|s| s.split_once(':'));
                let (start, end) = span.unwrap_or_else(|| panic!("{name}: `{line}` has no location"));
                let at = &text[start.parse().unwrap()..end.parse().unwrap()];
                assert!(at.starts_with(&want), "{name}: `{line}` maps to `{at}`");
                assert_eq!(at == text, want == text, "{name}: `{line}`");
            }

            let mut abi = abi.json();
            label(&mut abi, &origins);
            for f in abi.as_array().unwrap() {
                let inputs: Vec<&str> =
                    f["inputs"].as_array().unwrap().iter().map(|i| i["name"].as_str().unwrap()).collect();
                assert!(inputs.iter().all(|n| !n.is_empty()), "{name}: {f}");
                if f["type"] == "constructor" && !inputs.is_empty() {
                    seen[4] += 1;
                    assert!(text.contains(&format!("constructor({}: ", inputs[0])), "{name}: {inputs:?}");
                }
            }
        }
        assert!(seen.iter().all(|n| *n > 0), "a kind of code that no example has: {seen:?}");
    }

    #[test]
    fn only_the_switch_is_remapped() {
        let methods = |ids: &[&str]| ids.iter().map(|id| ((*id).to_owned(), Value::from(*id))).collect();
        // PUSH0 CALLDATALOAD PUSH1 224 SHR, a comparison with each selector, the second without leading zeros, a revert.
        let hex = "5f3560e01c80630102030414601a57610506146020575f80fd";
        let map = "0:9:0:-:0;;;;5:1;;;;;;;;3:2;;7:1;";
        let switch = MappedCode { code: hex::decode(hex).unwrap(), source_map: map.to_owned() };
        let fixed = map_switch(&switch, &methods(&["01020304", "00000506"])).unwrap();
        assert_eq!(fixed, "0:9:0:-:0;;;;;;;;;;;;;3:2:0:-:0;7:1;");
        // solc drops a last comparison whose endpoint only reverts, as an unknown selector does. The next jump is code of
        // an endpoint.
        let one = map_switch(&switch, &methods(&["01020304", "0a0b0c0d"])).unwrap();
        assert_eq!(one, "0:9:0:-:0;;;;;;;;;5:1:0:-:0;;;3:2;;7:1;");
        assert_eq!(map_switch(&switch, &Map::new()).unwrap(), map, "nothing to dispatch");
    }

    /// `tests/foundry_artifact.rs` compares the same kinds of entries with solc's.
    #[test]
    fn a_chosen_slot_and_a_contract_type_are_described() {
        let source = "interface IPeer { fn get() external; }\n\
                      contract C {\n    storage high: IPeer at 0x{}fe;\n    storage low: bool;\n\
                      \x20   storage peers: IPeer => uint256;\n}\n";
        let dir = tempfile::TempDir::new().unwrap();
        std::fs::write(dir.path().join("contract.barchan"), source.replace("{}", &"ff".repeat(31))).unwrap();
        let layout = storage_layout(program_fields(&publish::read(dir.path()).unwrap()), "c.yul:C");
        let at = |i: usize| {
            let e = &layout["storage"][i];
            [&e["label"], &e["slot"], &e["type"]].map(|v| v.as_str().unwrap().to_owned())
        };
        let max = "115792089237316195423570985008687907853269984665640564039457584007913129639934";
        assert_eq!(at(0), ["low", "0", "t_bool"]);
        assert_eq!(at(1), ["peers", "1", "t_mapping(t_contract(IPeer),t_uint256)"]);
        assert_eq!(at(2), ["high", max, "t_contract(IPeer)"]);
        let types = &layout["types"];
        let peer = json!({ "encoding": "inplace", "label": "contract IPeer", "numberOfBytes": "20" });
        assert_eq!(types["t_contract(IPeer)"], peer);
        assert_eq!(types["t_mapping(t_contract(IPeer),t_uint256)"]["label"], "mapping(contract IPeer => uint256)");
    }

    #[test]
    fn spans_are_the_statements_text() {
        let text = "# ⌊non-ASCII⌋ text before the declarations shifts bytes, not characters\n\
                    storage total: uint256 @ 3\n\
                    nonpayable set(who: address,\n    v: uint256) -> (bool) {\n\
                    \x20   require who != 0 # ⌊a⌋\n    if caller == who {\n        total = v\n    } else {\n\
                    \x20       let old =\n            total\n    }\n    return true\n}\n";
        let (_, o) = declare::parse_with_origins(text).unwrap();
        let at = |s: Span| &text[s.start..s.end];
        let set = &o.endpoints[0];
        assert_eq!(at(set.head), "nonpayable set(who: address,\n    v: uint256) -> (bool)");
        assert_eq!(set.params.iter().map(|p| at(p.span)).collect::<Vec<_>>(), ["who: address", "v: uint256"]);
        let steps: Vec<&str> = set.steps.iter().map(|s| at(*s)).collect();
        assert_eq!(steps, ["require who != 0", "if caller == who", "total = v", "let old =\n            total"]);
        assert_eq!(at(set.end), "return true");
    }
}
