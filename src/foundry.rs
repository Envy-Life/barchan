//! RFC 0029: one published build as a Foundry-shaped artifact, for tools that read what `forge build` writes.
//!
//! The artifact adds nothing to the build and changes none of its bytes. It joins what a Solidity tool expects in one
//! file: the ABI, both bytecodes with source maps, method identifiers and a storage layout, in solc's shapes.
//!
//! **Source maps.** `sourcemap` says which source each instruction of the published code comes from. The artifact writes
//! that as solc's own source maps, for tools that step through code. Each instruction maps to:
//!
//! - in a crate given with its `CONTRACT`, the statement whose Yul it came from, a parameter for its decoding, an
//!   endpoint's or the constructor's head for its calldata checks, or the final `return`;
//! - in a `.barchan` program, the expression or statement it came from, in whichever file holds it, a parameter for its
//!   decoding, or the function that the compiler's own code serves;
//! - for a proved item or a shared external-call helper, its `item` or `extern` declaration. Several statements
//!   can call one such function, so its code belongs to none of them. A debugger finds the calling statement from the
//!   caller's jump into the function, which solc marks `i`;
//! - the whole root file for the selector switch and code that belongs to no one place, such as the helper that all
//!   checked subtractions share.
//!
//! solc's format has no word for how exact an entry is, and the optimizer may merge equal `revert` blocks. A failed check
//! is located by the last conditional jump before the revert rather than by the revert itself. `barchan debug` does
//! that, and says when a place is generated, shared or one of several.
//!
//! The optimizer may also keep constants after the code, which a map does not cover, as in any solc output.
//!
//! A crate without a `CONTRACT` maps to the lines of its published Yul, and `sources` holds only that file.
//!
//! **What is missing.** There is no `metadata`, `ast` or documentation: solc never compiled a Solidity source, and
//! the runtime carries no metadata hash. `storageLayout`'s `astId` is the field's index among the declared fields,
//! since no AST exists, and an enum's type identifier has no AST number.
//!
//! **Layout rules.** `storageLayout` always names its rule in `layoutRule`, which solc does not write. `packed` is
//! Solidity's layout, and the rest of the object is solc's. Under `whole` a word field has a slot of its own and an
//! `intN` or `bytesN` fills it, so each such field has `"packing": "whole"`. A `CONTRACT` is always `whole`, and its types
//! read the same under both rules. `either` is a program that names no rule, because both would do the same. A `bytesN`
//! that fills its slot is in the slot's high bytes, as the field's `offset` says. A mapping's value has no offset, so its
//! type is `bytes32`, the padded word that is really there.
//!
//! **Chosen slots and contract types.** A field `at` a slot is listed with that slot, in decimal as solc writes every
//! slot, and in slot order. A contract type is `contract Name`, whose identifier has no AST number either.
//!
//! **Immutables.** `deployedBytecode.immutableReferences` has the places that the creation code fills in, as solc's
//! does, and `object` has zeros there. solc names an immutable by the number of its declaration in the AST; without one,
//! the key is `Contract.name`.
//!
//! **Created contracts.** `children` gives the ABI, the selectors and the layout of each contract that a program
//! creates. It is absent for a program that creates none. Their code is data after the program's own instructions, and
//! a map covers only those, so no map here covers it. `barchan debug` maps such a contract by its own code.

use std::path::Path;

use anyhow::Result;
use num_bigint::BigUint;
use serde_json::{Value, json};

use crate::artifacts::Published;
use crate::codegen::abi::AbiType;
use crate::codegen::yul;
use crate::contract::Field;
use crate::declare::origins::{BodyOrigins, Origins};
use crate::lang::ir::{Program, Region};
use crate::lang::publish;
use crate::mir::ir::IntTy;
use crate::sourcemap::encode::{self, Entry};
use crate::sourcemap::sources::SourceText;
use crate::sourcemap::{self, Code, Instruction, Map};
use crate::tools::solc::{self, immutable_references_json};
use crate::wrapper::Wrapper;

type JsonMap = serde_json::Map<String, Value>;

/// The schema of the artifact.
pub const SCHEMA: &str = "barchan.foundry-artifact/2";

/// The Foundry-shaped artifact of the published build `p`. `source` is the name and text of the `CONTRACT` it was
/// declared in, which must resolve to exactly the published plan. If the build recorded the file's digest, `source`
/// must be that exact file: the plan holds no parameter or event-field names, and the maps point into the text. Fails
/// if solc does not reproduce the published bytes under the recorded profile.
pub fn artifact(p: &Published, source: Option<(&str, &str)>, solc: &Path) -> Result<Value> {
    let map = sourcemap::of_crate(p, source, None, solc)?;
    let object = yul::object_name(&p.export.crate_name);
    let mut abi = p.abi.json();
    if let Some((name, text)) = source {
        label(&mut abi, &sourcemap::declaration(p, name, text)?.1);
    }
    let methods = p.abi.functions.iter().map(|f| (f.signature(), hex::encode(f.selector()).into())).collect();
    let layout = storage_layout(state_fields(p.wrapper.as_ref()), &format!("{}:{object}", map.files[0].path));
    Ok(assemble(Parts { object: &object, map: &map, abi, methods, layout }))
}

/// `artifact` for the published program `p`, whose maps point into the `.barchan` files that the build holds.
pub fn program_artifact(p: &publish::Published, solc: &Path) -> Result<Value> {
    let map = sourcemap::of_program(p, None, solc)?;
    let source_name = &map.files[0].path;
    let contract = format!("{source_name}:{}", p.object());
    let mut artifact = assemble(Parts {
        object: p.object(),
        map: &map,
        abi: publish::abi(&p.program),
        methods: method_identifiers(&p.program),
        layout: publish::storage_layout(&p.program, Region::Persistent, &contract),
    });
    artifact["transientStorageLayout"] = publish::storage_layout(&p.program, Region::Transient, &contract);
    if !p.program.children.is_empty() {
        artifact["children"] = p.program.children.iter().map(|c| child(source_name, c)).collect();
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
        "storageLayout": publish::storage_layout(program, Region::Persistent, &contract),
        "transientStorageLayout": publish::storage_layout(program, Region::Transient, &contract),
        "children": children,
    })
}

/// Each entry point's signature and its selector, without `0x`, as `forge build` writes them.
fn method_identifiers(program: &Program) -> JsonMap {
    let methods = publish::selectors(program).into_iter();
    methods.map(|(signature, id)| (signature, id.trim_start_matches("0x").into())).collect()
}

/// What an artifact says about one build.
struct Parts<'a> {
    object: &'a str,
    map: &'a Map,
    abi: Value,
    methods: JsonMap,
    /// solc's `storageLayout`.
    layout: Value,
}

fn assemble(parts: Parts) -> Value {
    let Parts { object, map, abi, methods, layout } = parts;
    let code = |c: &Code| json!({ "object": format!("0x{}", hex::encode(&c.bytes)), "sourceMap": solc_map(map, c), "linkReferences": {} });
    let mut deployed = code(&map.runtime);
    deployed["immutableReferences"] = immutable_references_json(&map.immutables);
    let source =
        |(id, f): (usize, &SourceText)| (f.path.clone(), json!({ "id": id, "content": f.text, "sha256": f.sha256 }));
    let sources: JsonMap = map.files.iter().enumerate().map(source).collect();
    json!({
        "schema": SCHEMA,
        "contractName": object,
        "sourceName": map.files[0].path,
        "abi": abi,
        "bytecode": code(&map.creation),
        "deployedBytecode": deployed,
        "methodIdentifiers": methods,
        "storageLayout": layout,
        "sources": sources,
        "compiler": {
            "name": "barchan",
            "version": env!("CARGO_PKG_VERSION"),
            "backend": { "name": "solc", "version": solc::VERSION, "language": "Yul" },
        },
        "settings": {
            "profile": map.profile.name(),
            "evmVersion": solc::EVM_VERSION,
            "optimizer": map.profile.optimizer(),
        },
        "id": 0,
    })
}

/// The map of `code` as solc writes one. What has an origin but no place of its own maps to the whole root file.
fn solc_map(map: &Map, code: &Code) -> String {
    let entry = |i: &Instruction| {
        let Some(id) = i.origin else { return Entry::nowhere(i.jump) };
        let (start, end, source) = match map.origin(id).span {
            Some(s) => (s.start.into(), s.end.into(), s.file.into()),
            None => (0, map.files[0].text.len() as i64, 0),
        };
        Entry { start, length: end - start, source, jump: i.jump }
    };
    encode::encode(&code.instructions.iter().map(entry).collect::<Vec<_>>())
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
}

impl WordType {
    /// The type that Solidity spells `label`.
    fn elementary(label: String, bytes: u16) -> WordType {
        WordType { id: format!("t_{label}"), label, bytes }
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

/// solc's `storageLayout` for `fields`, in slot order.
fn storage_layout(fields: Vec<StateField>, contract: &str) -> Value {
    let mut types = JsonMap::new();
    let mut storage: Vec<(BigUint, Value)> = fields
        .into_iter()
        .enumerate()
        .map(|(id, StateField { name, root, keys, ty })| {
            let (ty, _) = storage_type(&keys, &ty, &mut types);
            let entry = json!({
                "astId": id, "contract": contract, "label": name, "offset": 0, "slot": root.to_string(),
                "type": ty,
            });
            (root, entry)
        })
        .collect();
    storage.sort_by(|(a, _), (b, _)| a.cmp(b));
    let storage: Vec<Value> = storage.into_iter().map(|(_, entry)| entry).collect();
    json!({ "storage": storage, "types": types, publish::RULE_KEY: publish::WHOLE })
}

/// Adds a mapping from `keys`, outermost first, to `ty`, and every type inside it, to `types`. Returns its solc type
/// identifier and label.
fn storage_type(keys: &[WordType], ty: &WordType, types: &mut JsonMap) -> (String, String) {
    let Some((key, rest)) = keys.split_first() else {
        let WordType { id, label, bytes } = ty;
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
    use crate::codegen::{self, Notes};
    use crate::declare;
    use crate::declare::origins::Span;
    use crate::mir::export::{self, Export};
    use crate::sourcemap::items::Items;
    use crate::sourcemap::origin::{Marks, Origin};
    use crate::tools::solc::Profile;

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

    /// The plan's Yul with marks, and their origins.
    fn annotated(
        plan: &crate::contract::Plan,
        export: &Export,
        profile: Profile,
        origins: &Origins,
    ) -> (codegen::abi::Abi, String, Vec<Origin>) {
        let marks = Marks::default();
        let items = Items::declared(export, |f| origins.items.get(f).map(|s| s.mapped()));
        let notes = Notes { marks: &marks, file: "a.yul", origins, items: &items };
        let (abi, yul) = codegen::plan_contract(plan, export, profile, Some(notes)).unwrap();
        (abi, yul, marks.into_origins())
    }

    #[test]
    fn annotations_are_the_only_change_to_the_published_yul() {
        for (name, mir) in DECLARED {
            let text = read(&format!("rattle/examples/{name}/CONTRACT"));
            let export = export::parse(&read(&format!("tests/fixtures/{mir}.txt"))).unwrap();
            let (plan, origins) = declare::parse_with_origins(&text).unwrap();
            for profile in Profile::ALL {
                let wrapper = Wrapper::Contract(plan.clone());
                let (_, published) = codegen::contract(&export, Some(&wrapper), profile).unwrap();
                let (_, annotated, _) = annotated(&plan, &export, profile, &origins);
                let is_annotation = |l: &&str| l.trim_start().starts_with("/// @");
                let stripped: String =
                    annotated.lines().filter(|l| !is_annotation(l)).map(|l| format!("{l}\n")).collect();
                assert_eq!(stripped, published, "{name}, {profile}");
                assert_eq!(annotated.matches("/// @use-src 0:\"a.yul\"").count(), 2, "{name}: one per object");
            }
        }
    }

    #[test]
    fn shared_code_maps_to_its_declaration_and_other_code_to_its_owner() {
        let mut seen = [0; 5];
        for (name, mir) in DECLARED {
            let text = read(&format!("rattle/examples/{name}/CONTRACT"));
            let export = export::parse(&read(&format!("tests/fixtures/{mir}.txt"))).unwrap();
            let (plan, origins) = declare::parse_with_origins(&text).unwrap();
            let (abi, annotated, table) = annotated(&plan, &export, Profile::Default, &origins);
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
                let id = lines[i - 1].strip_prefix("/// @src 0:").and_then(|s| s.split(':').next());
                let id: usize = id.unwrap_or_else(|| panic!("{name}: `{line}` has no mark")).parse().unwrap();
                let at = table[id].span.map_or(text.as_str(), |s| &text[s.start as usize..s.end as usize]);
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

    /// `tests/foundry_artifact.rs` compares the same kinds of entries with solc's.
    #[test]
    fn a_chosen_slot_and_a_contract_type_are_described() {
        let source = "interface IPeer { fn get() external; }\n\
                      contract C {\n    storage high: IPeer at 0x{}fe;\n    storage low: bool;\n\
                      \x20   storage peers: IPeer => uint256;\n}\n";
        let dir = tempfile::TempDir::new().unwrap();
        std::fs::write(dir.path().join("contract.barchan"), source.replace("{}", &"ff".repeat(31))).unwrap();
        let layout = publish::storage_layout(&publish::read(dir.path()).unwrap(), Region::Persistent, "c.yul:C");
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
