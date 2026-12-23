//! Reads and writes storage at Solidity's locations.
//!
//! `layout` says where the parts of a value are. A word has only its own bytes of a slot: a read checks only those, and a
//! write keeps the others. A field that `Packing::Whole` placed has all of its slot instead.
//!
//! Larger values go through helpers, one per type and operation: `load_T` copies a value to memory, `save_T` stores one
//! and clears what the old one leaves behind, and `clear_T` stores the initial value. An array owns all of its slots, so
//! storing or clearing one also clears the bytes that no element uses.

use num_bigint::BigUint;

use super::effects::full_word;
use super::memory::{in_one_word, suffix};
use super::ops::{self, Helpers, literal, mask};
use super::tree::{S, Y, run};
use crate::lang::ir::{Field, Packing, Program, Region, Ty};
use crate::lang::layout::{self, Position};

/// The helpers that never vary.
pub const HELPERS: [(&str, &str); 13] = [
    (
        // The first `count` bytes of a word, then zeros. A shift by 256 bits or more leaves nothing.
        "first_bytes",
        "function first_bytes(word, count) -> r {\n    r := and(word, not(shr(shl(3, count), not(0))))\n}",
    ),
    ("data_slot", "function data_slot(slot) -> r {\n    mstore(0, slot)\n    r := keccak256(0, 32)\n}"),
    (
        // The key's bytes, with no padding, and then the slot.
        "map_slot_bytes",
        "function map_slot_bytes(key, parent) -> s {
    let size := mload(key)
    let at := mload(64)
    mcopy(at, add(key, 32), size)
    mstore(add(at, size), parent)
    s := keccak256(at, add(size, 32))
}",
    ),
    (
        // The length of the `bytes` whose slot holds `word`. The lowest bit tells whether its data is elsewhere.
        "bytes_size",
        "function bytes_size(word) -> r {
    r := shr(1, word)
    if iszero(and(word, 1)) { r := and(r, 0x7f) }
    if eq(and(word, 1), lt(r, 32)) { panic(0x22) }
}",
    ),
    (
        "load_bytes",
        "function load_bytes(slot) -> r {
    let word := sload(slot)
    let size := bytes_size(word)
    r := allocate_bytes(size)
    let to := add(r, 32)
    if lt(size, 32) {
        mstore(to, and(word, not(0xff)))
        leave
    }
    let end := add(to, size)
    slot := data_slot(slot)
    for { } lt(to, end) { to := add(to, 32) } {
        mstore(to, sload(slot))
        slot := add(slot, 1)
    }
}",
    ),
    (
        "save_bytes",
        "function save_bytes(slot, data) {
    let size := mload(data)
    let old := bytes_size(sload(slot))
    let from := add(data, 32)
    let to := data_slot(slot)
    if gt(old, 31) {
        let kept := 0
        if gt(size, 31) { kept := shr(5, add(size, 31)) }
        let used := shr(5, add(old, 31))
        if gt(used, kept) { clear_slots(add(to, kept), add(to, used)) }
    }
    if lt(size, 32) {
        sstore(slot, or(first_bytes(mload(from), size), shl(1, size)))
        leave
    }
    sstore(slot, or(shl(1, size), 1))
    for { } gt(size, 31) { size := sub(size, 32) } {
        sstore(to, mload(from))
        to := add(to, 1)
        from := add(from, 32)
    }
    if size { sstore(to, first_bytes(mload(from), size)) }
}",
    ),
    (
        "clear_bytes",
        "function clear_bytes(slot) {
    let old := bytes_size(sload(slot))
    sstore(slot, 0)
    if gt(old, 31) {
        let data := data_slot(slot)
        clear_slots(data, add(data, shr(5, add(old, 31))))
    }
}",
    ),
    (
        // `end` is 0 after the last slot of storage, so it is not always the greater one. The same holds for
        // `clear_items`.
        "clear_slots",
        "function clear_slots(slot, end) {\n    for { } xor(slot, end) { slot := add(slot, 1) } { sstore(slot, 0) }\n}",
    ),
    (
        // Adds an element to an array and returns its index.
        "grow",
        "function grow(slot) -> index {
    index := sload(slot)
    if shr(64, index) { panic(0x41) }
    sstore(slot, add(index, 1))
}",
    ),
    (
        // Takes the last element off an array and returns its index.
        "shrink",
        "function shrink(slot) -> index {
    index := sload(slot)
    if iszero(index) { panic(0x31) }
    index := sub(index, 1)
    sstore(slot, index)
}",
    ),
    (
        "stored_element",
        "function stored_element(slot, index, size) -> r {
    if iszero(lt(index, sload(slot))) { panic(0x32) }
    r := add(data_slot(slot), mul(index, size))
}",
    ),
    (
        // The slot of an element that shares it with others, `per` to a slot.
        "stored_part",
        "function stored_part(slot, index, per) -> r {
    if iszero(lt(index, sload(slot))) { panic(0x32) }
    r := add(data_slot(slot), div(index, per))
}",
    ),
    (
        "fixed_part",
        "function fixed_part(slot, index, len, per) -> r {
    if iszero(lt(index, len)) { panic(0x32) }
    r := add(slot, div(index, per))
}",
    ),
];

/// Which bytes of its slot a word takes.
#[derive(Debug, Clone)]
pub enum Byte {
    /// All of them, as the stack holds the word.
    Whole,
    /// The type's own width from this byte on, counted from the least significant one. 0 for a larger value.
    At(Y),
}

/// Where a value is. A value of several slots starts at `slot`.
#[derive(Debug, Clone)]
pub struct Location {
    pub region: Region,
    pub slot: Y,
    pub byte: Byte,
}

impl Location {
    /// A field whose slot is known, or an entry of its mapping there.
    pub fn of_field(field: &Field, slot: Y) -> Location {
        let byte = if field.packing == Packing::Whole { Byte::Whole } else { Byte::At(Y::num(field.offset)) };
        Location { region: field.region, slot, byte }
    }

    /// Byte `byte` of a slot of persistent storage.
    fn part(slot: Y, byte: Y) -> Location {
        Location { region: Region::Persistent, slot, byte: Byte::At(byte) }
    }

    fn start(slot: Y) -> Location {
        Self::part(slot, Y::num(0))
    }

    /// Field `i` of the struct `s` that is here.
    pub fn field(&self, p: &Program, s: usize, i: usize) -> Location {
        let Position { slot, offset } = places(p, s).swap_remove(i);
        Location::part(plus(self.slot.clone(), &slot), Y::num(offset))
    }

    /// Element `index` of an array that starts here and has this many elements, or an index panic.
    pub fn index(&self, p: &Program, element: &Ty, len: usize, index: Y) -> Location {
        if let Y::Num(n) = &index
            && let Ok(i) = n.parse::<usize>()
            && i < len
        {
            return self.element(p, element, index);
        }
        let slot = self.slot.clone();
        match Elements::of(p, element) {
            Elements::Parts { per, width } => {
                let part = Y::call("fixed_part", [slot, index.clone(), Y::num(len), Y::num(per)]);
                Location::part(part, byte_of(index, per, width))
            }
            Elements::Slots(size) => {
                let at = Y::call("element", [slot, index, Y::num(len), literal(&size)]);
                Location::start(at)
            }
        }
    }

    /// Element `index` of the `List` here, or an index panic.
    pub fn list_index(&self, p: &Program, element: &Ty, index: Y) -> Location {
        let slot = self.slot.clone();
        match Elements::of(p, element) {
            Elements::Parts { per, width } => {
                let part = Y::call("stored_part", [slot, index.clone(), Y::num(per)]);
                Location::part(part, byte_of(index, per, width))
            }
            Elements::Slots(size) => Location::start(Y::call("stored_element", [slot, index, literal(&size)])),
        }
    }

    /// Where the elements of the `List` here start.
    pub fn list_data(&self) -> Location {
        Location::start(Y::call("data_slot", [self.slot.clone()]))
    }

    /// Element `index`, which exists, of the elements that start here.
    pub fn element(&self, p: &Program, element: &Ty, index: Y) -> Location {
        let known = if let Y::Num(n) = &index { n.parse::<usize>().ok() } else { None };
        match (Elements::of(p, element), known) {
            (Elements::Parts { per, width }, Some(i)) => {
                let slot = plus(self.slot.clone(), &BigUint::from(i / per));
                Location::part(slot, Y::num(i % per * width))
            }
            (Elements::Parts { per, width }, None) => {
                let slot = Y::call("add", [self.slot.clone(), Y::call("div", [index.clone(), Y::num(per)])]);
                Location::part(slot, byte_of(index, per, width))
            }
            (Elements::Slots(size), Some(i)) => Location::start(plus(self.slot.clone(), &(size * i))),
            (Elements::Slots(size), None) => {
                let distance = Y::call("mul", [index, literal(&size)]);
                Location::start(Y::call("add", [self.slot.clone(), distance]))
            }
        }
    }

    /// The entry of the mapping here at `key`.
    pub fn entry(&self, key_type: &Ty, key: Y) -> Location {
        Location::start(map_entry(key_type, key, self.slot.clone()))
    }

    /// The instructions that load and store a slot here.
    fn instructions(&self) -> (&'static str, &'static str) {
        match self.region {
            Region::Persistent => ("sload", "sstore"),
            Region::Transient => ("tload", "tstore"),
        }
    }

    /// Everything in the slot.
    pub fn whole_slot(&self) -> Y {
        Y::call(self.instructions().0, [self.slot.clone()])
    }

    /// The value here, which one word of the stack holds. Reverts with empty data when it is not canonical.
    pub fn load(&self, p: &Program, helpers: &mut Helpers, ty: &Ty) -> Y {
        if !ty.is_word() {
            return Y::call(load_helper(p, helpers, ty), [self.slot.clone()]);
        }
        word_from(p, helpers, ty, self.whole_slot(), &self.byte)
    }

    /// Copies the struct or array here to memory at `to`.
    pub fn load_into(&self, p: &Program, helpers: &mut Helpers, ty: &Ty, to: Y) -> S {
        run(&load_helper(p, helpers, ty), [self.slot.clone(), to])
    }

    /// Stores `y`, a word or the pointer to a larger value.
    pub fn save(&self, p: &Program, helpers: &mut Helpers, ty: &Ty, y: Y) -> S {
        if !ty.is_word() {
            return run(&save_helper(p, helpers, ty), [self.slot.clone(), y]);
        }
        let (load, store) = self.instructions();
        match &self.byte {
            Byte::Whole => run(store, [self.slot.clone(), y]),
            Byte::At(_) if full_word(ty) => run(store, [self.slot.clone(), y]),
            Byte::At(byte) => {
                let width = layout::width(ty).expect("a word type");
                let set = if self.region == Region::Transient { "set_transient" } else { "set" };
                let name = format!("{set}_{}", suffix(p, ty));
                let lines = [
                    "offset := shl(3, offset)".to_owned(),
                    format!(
                        "let others := and({load}(slot), not(shl(offset, {})))",
                        literal(&mask(8 * u32::from(width)))
                    ),
                    format!("{store}(slot, or(others, shl(offset, {})))", low_bytes(ty, Y::var("value"))),
                ];
                helpers.procedure(&name, "slot, offset, value", &lines);
                run(&name, [self.slot.clone(), byte.clone(), y])
            }
        }
    }

    /// Stores the initial value. Mappings keep their entries.
    pub fn clear(&self, p: &Program, helpers: &mut Helpers, ty: &Ty) -> Option<S> {
        if ty.is_word() {
            return Some(self.save(p, helpers, ty, Y::num(0)));
        }
        clear_helper(p, helpers, ty).map(|name| run(&name, [self.slot.clone()]))
    }
}

/// The byte in its slot where element `index` of a packed array starts.
fn byte_of(index: Y, per: usize, width: usize) -> Y {
    let place = Y::call("mod", [index, Y::num(per)]);
    if width == 1 { place } else { Y::call("mul", [place, Y::num(width)]) }
}

/// The slot of the entry at `key` of the mapping at `parent`.
pub fn map_entry(key_type: &Ty, key: Y, parent: Y) -> Y {
    Y::call(if key_type.is_dynamic() { "map_slot_bytes" } else { "map_slot" }, [key, parent])
}

/// The slot `n` slots after `slot`.
fn plus(slot: Y, n: &BigUint) -> Y {
    if n.bits() == 0 {
        return slot;
    }
    if let Y::Num(text) = &slot {
        let known = match text.strip_prefix("0x") {
            Some(hex) => BigUint::parse_bytes(hex.as_bytes(), 16),
            None => text.parse().ok(),
        };
        if let Some(known) = known {
            return literal(&(known + n));
        }
    }
    Y::call("add", [slot, literal(n)])
}

/// How the elements of an array lie in its slots.
enum Elements {
    /// `per` words of `width` bytes to a slot.
    Parts { per: usize, width: usize },
    /// Each takes this many whole slots.
    Slots(BigUint),
}

impl Elements {
    fn of(p: &Program, element: &Ty) -> Elements {
        match (layout::per_slot(element), layout::width(element)) {
            (Some(per), Some(width)) if width < 32 => Elements::Parts { per, width: width.into() },
            _ => Elements::Slots(layout::slots(element, &p.structs)),
        }
    }

    /// The slots that `count` elements take.
    fn slots(&self, count: Y) -> Y {
        match self {
            Elements::Parts { per, .. } => Y::call("div", [Y::call("add", [count, Y::num(per - 1)]), Y::num(per)]),
            Elements::Slots(size) => Y::call("mul", [count, literal(size)]),
        }
    }
}

/// The fields of a struct that begin in one slot.
struct Group {
    slot: BigUint,
    fields: Vec<Part>,
}

struct Part {
    index: usize,
    byte: u8,
    ty: Ty,
}

impl Group {
    /// Whether the fields are words with bytes of the slot each, and not one value with all of it.
    fn shared(&self) -> bool {
        layout::width(&self.fields[0].ty).is_some_and(|width| width < 32)
    }

    /// The bits that the fields use.
    fn used(&self) -> BigUint {
        let bits =
            |f: &Part| mask(8 * u32::from(layout::width(&f.ty).expect("words share"))) << (8 * u32::from(f.byte));
        self.fields.iter().map(bits).sum()
    }
}

/// Where the fields of struct `s` are, from its first slot.
fn places(p: &Program, s: usize) -> Vec<Position> {
    let types = p.structs[s].fields.iter().map(|(_, ty)| ty);
    layout::place(types, &p.structs, Packing::Packed, BigUint::ZERO).0
}

/// The fields of struct `s` by the slot in which they begin, in order.
fn struct_slots(p: &Program, s: usize) -> Vec<Group> {
    let mut out: Vec<Group> = vec![];
    for ((index, (_, ty)), Position { slot, offset }) in p.structs[s].fields.iter().enumerate().zip(places(p, s)) {
        let part = Part { index, byte: offset, ty: ty.clone() };
        match out.last_mut() {
            Some(group) if group.slot == slot => group.fields.push(part),
            _ => out.push(Group { slot, fields: vec![part] }),
        }
    }
    out
}

/// The word of type `ty` at `byte` of a slot that holds `slot`.
fn word_from(p: &Program, helpers: &mut Helpers, ty: &Ty, slot: Y, byte: &Byte) -> Y {
    let Byte::At(byte) = byte else { return ops::canonical(p, helpers, ty, slot) };
    if full_word(ty) {
        return slot;
    }
    let here = Y::call("shr", [Y::call("shl", [Y::num(3), Y::var("offset")]), Y::var("word")]);
    let width = layout::width(ty).expect("a word type");
    let value = match ty {
        Ty::Bytes(n) => Y::call("shl", [Y::num(256 - 8 * u16::from(*n)), here]),
        Ty::Int(_) => Y::call("signextend", [Y::num(width - 1), here]),
        Ty::Bool | Ty::Enum(_) => ops::canonical(p, helpers, ty, Y::call("and", [here, Y::num("0xff")])),
        _ => Y::call("and", [here, literal(&mask(8 * u32::from(width)))]),
    };
    let name = helpers.define(format!("get_{}", suffix(p, ty)), "word, offset", &[format!("r := {value}")]);
    Y::call(name, [slot, byte.clone()])
}

/// The value's own bytes in the least significant ones, with zeros above them.
fn low_bytes(ty: &Ty, y: Y) -> Y {
    match ty {
        Ty::Int(n) if *n < 256 => Y::call("and", [y, literal(&mask(u32::from(*n)))]),
        Ty::Bytes(n) if *n < 32 && y != Y::num(0) => Y::call("shr", [Y::num(256 - 8 * u16::from(*n)), y]),
        _ => y,
    }
}

/// `load_T(slot) -> r` for a value whose pointer is one word, and `load_T(slot, to)` for a struct or array.
fn load_helper(p: &Program, helpers: &mut Helpers, ty: &Ty) -> String {
    let name = format!("load_{}", suffix(p, ty));
    if helpers.has(&name) {
        return name;
    }
    match ty {
        Ty::List(element) => {
            let items = load_items(p, helpers, element);
            let lines = [
                "let count := sload(slot)".to_owned(),
                format!("r := allocate_list(count, {})", 32 * p.words(element)),
                format!("{items}(data_slot(slot), add(r, 32), mload(r))"),
            ];
            helpers.define(name, "slot", &lines)
        }
        Ty::Array(element, len) => {
            let items = load_items(p, helpers, element);
            helpers.procedure(&name, "slot, to", &[format!("{items}(slot, to, {len})")]);
            name
        }
        Ty::Struct(s) => {
            let lines = load_struct(p, helpers, *s);
            helpers.procedure(&name, "slot, to", &lines);
            name
        }
        _ => unreachable!("checked: `load_bytes` is always there, and no other value is loaded"),
    }
}

/// The lines of `load_T` for struct `s`. Fields that share a slot come from one read of it.
fn load_struct(p: &Program, helpers: &mut Helpers, s: usize) -> Vec<String> {
    let groups = struct_slots(p, s);
    let mut lines = declare_word(&groups);
    for group in &groups {
        let slot = plus(Y::var("slot"), &group.slot);
        let to = |part: &Part| Y::var("to").offset(field_offset(p, s, part.index));
        if !group.shared() {
            let part = &group.fields[0];
            lines.push(load_line(p, helpers, &Location::start(slot), &part.ty, to(part)));
            continue;
        }
        lines.push(format!("word := sload({slot})"));
        for part in &group.fields {
            let y = word_from(p, helpers, &part.ty, Y::var("word"), &Byte::At(Y::num(part.byte)));
            lines.push(run("mstore", [to(part), y]).to_line());
        }
    }
    lines
}

/// The line that declares `word`, which holds a slot with several fields, if a struct has such a slot.
fn declare_word(groups: &[Group]) -> Vec<String> {
    if groups.iter().any(Group::shared) { vec!["let word".to_owned()] } else { vec![] }
}

/// The words of memory before field `i` of struct `s`.
fn field_offset(p: &Program, s: usize, i: usize) -> usize {
    p.structs[s].fields[..i].iter().map(|(_, ty)| p.words(ty)).sum()
}

/// Copies the value at `from` to memory at `to`.
fn load_line(p: &Program, helpers: &mut Helpers, from: &Location, ty: &Ty, to: Y) -> String {
    if in_one_word(ty) {
        let y = from.load(p, helpers, ty);
        run("mstore", [to, y]).to_line()
    } else {
        from.load_into(p, helpers, ty, to).to_line()
    }
}

/// `load_items_T(slot, to, count)`: copies consecutive array elements to memory.
fn load_items(p: &Program, helpers: &mut Helpers, element: &Ty) -> String {
    let name = format!("load_items_{}", suffix(p, element));
    if helpers.has(&name) {
        return name;
    }
    let size = 32 * p.words(element);
    let end = format!("let end := add(to, mul(count, {size}))");
    let lines = match Elements::of(p, element) {
        Elements::Parts { per, width } => {
            let y = word_from(p, helpers, element, Y::var("word"), &Byte::At(Y::var("offset")));
            vec![
                format!("for {{ {end} }} lt(to, end) {{ slot := add(slot, 1) }} {{"),
                "    let word := sload(slot)".to_owned(),
                format!(
                    "    for {{ let offset := 0 }} and(lt(offset, {}), lt(to, end)) {{ offset := add(offset, {width}) }} {{",
                    per * width
                ),
                format!("        mstore(to, {y})"),
                "        to := add(to, 32)".to_owned(),
                "    }".to_owned(),
                "}".to_owned(),
            ]
        }
        Elements::Slots(slots) => {
            let from = Location::start(Y::var("slot"));
            vec![
                format!("for {{ {end} }} lt(to, end) {{ to := add(to, {size}) }} {{"),
                format!("    {}", load_line(p, helpers, &from, element, Y::var("to"))),
                format!("    slot := add(slot, {})", literal(&slots)),
                "}".to_owned(),
            ]
        }
    };
    helpers.procedure(&name, "slot, to, count", &lines);
    name
}

/// `save_T(slot, from)`: stores the value in memory at `from`.
fn save_helper(p: &Program, helpers: &mut Helpers, ty: &Ty) -> String {
    let name = format!("save_{}", suffix(p, ty));
    if helpers.has(&name) {
        return name;
    }
    let lines = match ty {
        Ty::List(element) => {
            let items = save_items(p, helpers, element);
            let elements = Elements::of(p, element);
            let mut lines = vec![
                "let count := mload(from)".to_owned(),
                "let old := sload(slot)".to_owned(),
                "sstore(slot, count)".to_owned(),
                "slot := data_slot(slot)".to_owned(),
            ];
            if let Some(clear) = clear_items(p, helpers, element) {
                let end = |count: &str| Y::call("add", [Y::var("slot"), elements.slots(Y::var(count))]);
                lines.push(format!("if gt(old, count) {{ {clear}({}, {}) }}", end("count"), end("old")));
            }
            lines.push(format!("{items}(slot, add(from, 32), count)"));
            lines
        }
        Ty::Array(element, len) => vec![format!("{}(slot, from, {len})", save_items(p, helpers, element))],
        Ty::Struct(s) => save_struct(p, helpers, *s),
        _ => unreachable!("checked: `save_bytes` is always there, and no other value is stored"),
    };
    helpers.procedure(&name, "slot, from", &lines);
    name
}

/// The lines of `save_T` for struct `s`. Fields that share a slot go there in one write.
fn save_struct(p: &Program, helpers: &mut Helpers, s: usize) -> Vec<String> {
    let groups = struct_slots(p, s);
    let mut lines = declare_word(&groups);
    for group in &groups {
        let slot = plus(Y::var("slot"), &group.slot);
        let from = |part: &Part| Y::var("from").offset(field_offset(p, s, part.index));
        if !group.shared() {
            let part = &group.fields[0];
            lines.push(save_line(p, helpers, &Location::start(slot), &part.ty, from(part)));
            continue;
        }
        lines.push(format!("word := {}", others(&slot, group)));
        for part in &group.fields {
            let y = low_bytes(&part.ty, Y::load(from(part)));
            let y = if part.byte == 0 { y } else { Y::call("shl", [Y::num(8 * u32::from(part.byte)), y]) };
            lines.push(format!("word := or(word, {y})"));
        }
        lines.push(format!("sstore({slot}, word)"));
    }
    lines
}

/// What `slot` holds beside the fields of `group`.
fn others(slot: &Y, group: &Group) -> Y {
    let used = group.used();
    if used == mask(256) {
        return Y::num(0);
    }
    Y::call("and", [Y::call("sload", [slot.clone()]), literal(&(mask(256) ^ used))])
}

/// Stores the value in memory at `from`.
fn save_line(p: &Program, helpers: &mut Helpers, to: &Location, ty: &Ty, from: Y) -> String {
    to.save(p, helpers, ty, if in_one_word(ty) { Y::load(from) } else { from }).to_line()
}

/// `save_items_T(slot, from, count)`: stores consecutive array elements, and zeros in the rest of the last slot.
fn save_items(p: &Program, helpers: &mut Helpers, element: &Ty) -> String {
    let name = format!("save_items_{}", suffix(p, element));
    if helpers.has(&name) {
        return name;
    }
    let size = 32 * p.words(element);
    let end = format!("let end := add(from, mul(count, {size}))");
    let lines = match Elements::of(p, element) {
        Elements::Parts { per, width } => vec![
            format!("for {{ {end} }} lt(from, end) {{ slot := add(slot, 1) }} {{"),
            "    let word := 0".to_owned(),
            format!(
                "    for {{ let bit := 0 }} and(lt(bit, {}), lt(from, end)) {{ bit := add(bit, {}) }} {{",
                8 * per * width,
                8 * width
            ),
            format!("        word := or(word, shl(bit, {}))", low_bytes(element, Y::load(Y::var("from")))),
            "        from := add(from, 32)".to_owned(),
            "    }".to_owned(),
            "    sstore(slot, word)".to_owned(),
            "}".to_owned(),
        ],
        Elements::Slots(slots) => {
            let to = Location::start(Y::var("slot"));
            vec![
                format!("for {{ {end} }} lt(from, end) {{ from := add(from, {size}) }} {{"),
                format!("    {}", save_line(p, helpers, &to, element, Y::var("from"))),
                format!("    slot := add(slot, {})", literal(&slots)),
                "}".to_owned(),
            ]
        }
    };
    helpers.procedure(&name, "slot, from, count", &lines);
    name
}

/// `clear_T(slot)`. `None` when there is nothing to clear, as in a mapping.
fn clear_helper(p: &Program, helpers: &mut Helpers, ty: &Ty) -> Option<String> {
    let name = format!("clear_{}", suffix(p, ty));
    if helpers.has(&name) {
        return Some(name);
    }
    let lines = match ty {
        Ty::Map(..) => return None,
        Ty::List(element) => {
            let mut lines = vec!["let old := sload(slot)".to_owned(), "sstore(slot, 0)".to_owned()];
            if let Some(clear) = clear_items(p, helpers, element) {
                let end = Y::call("add", [Y::var("slot"), Elements::of(p, element).slots(Y::var("old"))]);
                lines.push("slot := data_slot(slot)".to_owned());
                lines.push(format!("{clear}(slot, {end})"));
            }
            lines
        }
        Ty::Array(element, _) => {
            let clear = clear_items(p, helpers, element)?;
            vec![format!("{clear}(slot, {})", plus(Y::var("slot"), &layout::slots(ty, &p.structs)))]
        }
        Ty::Struct(s) => {
            let mut lines = vec![];
            for group in struct_slots(p, *s) {
                let slot = plus(Y::var("slot"), &group.slot);
                if group.shared() {
                    lines.push(format!("sstore({slot}, {})", others(&slot, &group)));
                } else {
                    let clear = Location::start(slot).clear(p, helpers, &group.fields[0].ty);
                    lines.extend(clear.map(|s| s.to_line()));
                }
            }
            if lines.is_empty() {
                return None;
            }
            lines
        }
        _ => unreachable!("checked: `clear_bytes` is always there, and a word needs no helper"),
    };
    helpers.procedure(&name, "slot", &lines);
    Some(name)
}

/// `clear_items_T(slot, end)`: clears the array elements from `slot` up to `end`.
fn clear_items(p: &Program, helpers: &mut Helpers, element: &Ty) -> Option<String> {
    if element.is_word() {
        return Some("clear_slots".to_owned());
    }
    let name = format!("clear_items_{}", suffix(p, element));
    if !helpers.has(&name) {
        let clear = clear_helper(p, helpers, element)?;
        let size = literal(&layout::slots(element, &p.structs));
        let line = format!("for {{ }} xor(slot, end) {{ slot := add(slot, {size}) }} {{ {clear}(slot) }}");
        helpers.procedure(&name, "slot, end", &[line]);
    }
    Some(name)
}

/// The length of the `List`, `bytes` or `string` at `at`.
pub fn length(at: &Location, ty: &Ty) -> Y {
    let word = at.whole_slot();
    if ty.is_dynamic() { Y::call("bytes_size", [word]) } else { word }
}
