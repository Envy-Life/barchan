//! Where a program keeps its fields, in the form of solc's `storageLayout` and `transientStorageLayout`.
//!
//! The form has no place for how a value fills its slot. Under `layout whole` an `intN` or `bytesN` fills it, where
//! Solidity uses the low bytes. So the object for the persistent fields names the rule in `layoutRule`, which solc never
//! writes: `packed`, `whole`, or `either` when both would do the same. Each field stored in the other form has
//! `"packing": "whole"`. The positions are the true ones: a `bytes4` field is at byte 28,
//! and a mapping to `bytes4` is one to `bytes32`, the padded word that is really there, with `"valueType": "bytes4"`.
//!
//! No AST exists. An `astId` is an index: a field's among the declared fields, or a member's in its struct. A struct's
//! identifier has its index in place of the AST number, and those of enums and contracts have none.

use num_bigint::BigUint;
use serde_json::{Map, Value, json};

use crate::lang::ir::{Field, Packing, Program, Region, Ty};
use crate::lang::layout;

/// The key with the name of the rule that places the persistent fields.
pub const RULE_KEY: &str = "layoutRule";
pub const WHOLE: &str = "whole";
/// Every name that `rule` gives.
pub(super) const RULES: [&str; 3] = ["packed", WHOLE, "either"];
/// The key with the declared type of a mapping's values where the layout gives the padded word.
pub(super) const VALUE_KEY: &str = "valueType";

/// The rule that places the persistent fields. `either` when the program names none, because both do the same then.
pub fn rule(program: &Program) -> &'static str {
    match program.packing {
        Some(Packing::Packed) => "packed",
        Some(Packing::Whole) => WHOLE,
        None => "either",
    }
}

/// Whether the field's word fills its slot although its type is shorter, in a way that differs from Solidity's.
pub(super) fn fills_slot(f: &Field) -> bool {
    let short = matches!(f.ty, Ty::Int(bits) if bits < 256) || matches!(f.ty, Ty::Bytes(n) if n < 32);
    f.packing == Packing::Whole && short
}

/// Whether the field, or each entry of its mapping, is a word with less than its slot. Reading one says nothing about
/// the other bytes, and writing one keeps them.
pub(super) fn is_partial(f: &Field) -> bool {
    f.packing == Packing::Packed && f.ty.is_word() && layout::width(&f.ty).is_some_and(|bytes| bytes < 32)
}

/// The persistent or transient fields of `program` as solc describes them, in slot order. `contract` is the label of
/// the deployed contract, as solc's `path:Name`.
pub fn storage_layout(program: &Program, region: Region, contract: &str) -> Value {
    let mut types = Types { program, contract, out: Map::new() };
    let mut entries: Vec<(&BigUint, u8, Value)> = vec![];
    for (id, f) in program.storage.iter().enumerate().filter(|(_, f)| f.region == region) {
        let fills = fills_slot(f);
        let is_padded_entry = fills && !f.keys.is_empty() && matches!(f.ty, Ty::Bytes(_));
        let (offset, value) = match f.ty {
            _ if is_padded_entry => (0, Ty::Bytes(32)),
            Ty::Bytes(n) if fills => (32 - n, f.ty.clone()),
            _ => (f.offset, f.ty.clone()),
        };
        let ty = f.keys.iter().rev().fold(value, |value, key| Ty::Map(Box::new(key.clone()), Box::new(value)));
        let mut entry = types.entry(id, &f.name, offset, &f.slot, &ty);
        if fills {
            entry["packing"] = WHOLE.into();
        }
        if is_padded_entry {
            entry[VALUE_KEY] = program.abi_name(&f.ty).into();
        }
        entries.push((&f.slot, offset, entry));
    }
    entries.sort_by_key(|(slot, offset, _)| (*slot, *offset));
    let storage: Vec<Value> = entries.into_iter().map(|(_, _, entry)| entry).collect();
    let mut out = json!({ "storage": storage, "types": types.out });
    if region == Region::Persistent {
        out[RULE_KEY] = rule(program).into();
    }
    out
}

/// The identifier of the enum `name`.
pub(super) fn enum_id(name: &str) -> String {
    format!("t_enum({name})")
}

struct Types<'a> {
    program: &'a Program,
    contract: &'a str,
    /// Each type by its identifier.
    out: Map<String, Value>,
}

impl Types<'_> {
    fn entry(&mut self, id: usize, label: &str, offset: u8, slot: &BigUint, ty: &Ty) -> Value {
        json!({
            "astId": id, "contract": self.contract, "label": label, "offset": offset, "slot": slot.to_string(),
            "type": self.add(ty),
        })
    }

    /// Adds `ty` and every type inside it, and returns its identifier.
    fn add(&mut self, ty: &Ty) -> String {
        let program = self.program;
        let whole_slots = || (layout::slots(ty, &program.structs) * 32u8).to_string();
        let (id, encoding, bytes, parts) = match ty {
            Ty::Struct(i) => {
                let s = &program.structs[*i];
                let name = s.name.rsplit('.').next().unwrap_or(&s.name).split('$').next().unwrap_or_default();
                let fields = s.fields.iter().map(|(_, ty)| ty);
                let (positions, _) = layout::place(fields, &program.structs, Packing::Packed, BigUint::ZERO);
                let members = s.fields.iter().zip(positions).enumerate();
                let members: Vec<Value> =
                    members.map(|(n, ((name, ty), at))| self.entry(n, name, at.offset, &at.slot, ty)).collect();
                (format!("t_struct({name}){i}_storage"), "inplace", whole_slots(), json!({ "members": members }))
            }
            Ty::Array(element, len) => {
                let base = self.add(element);
                (format!("t_array({base}){len}_storage"), "inplace", whole_slots(), json!({ "base": base }))
            }
            Ty::List(element) => {
                let base = self.add(element);
                (format!("t_array({base})dyn_storage"), "dynamic_array", whole_slots(), json!({ "base": base }))
            }
            Ty::Map(key, value) => {
                let key = if key.is_dynamic() { self.dynamic(key, "memory_ptr") } else { self.add(key) };
                let value = self.add(value);
                let parts = json!({ "key": key, "value": value });
                (format!("t_mapping({key},{value})"), "mapping", whole_slots(), parts)
            }
            Ty::DynBytes | Ty::String => return self.dynamic(ty, "storage"),
            word => {
                let id = match word {
                    Ty::Enum(i) => enum_id(&program.enums[*i].name),
                    Ty::Contract(i) => format!("t_contract({})", program.contracts[*i].name),
                    _ => format!("t_{}", program.abi_name(word)),
                };
                let width = layout::width(word).expect("every other stored type is a word");
                (id, "inplace", width.to_string(), json!({}))
            }
        };
        self.insert(id, ty, encoding, &bytes, parts)
    }

    /// `bytes` or `string`, whose identifier says where solc keeps the value.
    fn dynamic(&mut self, ty: &Ty, location: &str) -> String {
        self.insert(format!("t_{}_{location}", self.program.abi_name(ty)), ty, "bytes", "32", json!({}))
    }

    fn insert(&mut self, id: String, ty: &Ty, encoding: &str, bytes: &str, parts: Value) -> String {
        let label = self.program.internal_name(ty);
        let mut described = json!({ "encoding": encoding, "label": label, "numberOfBytes": bytes });
        described.as_object_mut().expect("an object").extend(parts.as_object().cloned().unwrap_or_default());
        self.out.insert(id.clone(), described);
        id
    }
}

/// The manifest's `layout`: the rule by its name, then the layouts. `None` for a program that names no rule and whose
/// fields are all persistent words or mappings from words to words. `storage` says everything about such a one.
pub(super) fn section(program: &Program) -> Option<Value> {
    let plain = |f: &Field| f.region == Region::Persistent && f.ty.is_word() && f.keys.iter().all(Ty::is_word);
    if program.packing.is_none() && program.storage.iter().all(plain) {
        return None;
    }
    let mut out = json!({
        "rule": rule(program),
        "storageLayout": storage_layout(program, Region::Persistent, &program.name),
    });
    if program.storage.iter().any(|f| f.region == Region::Transient) {
        out["transientStorageLayout"] = storage_layout(program, Region::Transient, &program.name);
    }
    Some(out)
}
