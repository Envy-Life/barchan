//! The ABI's encoding and decoding of every type, and the encoding that an event's indexed fields hash.
//!
//! The encoding of a static value is the words that memory holds for it. A dynamic one has an offset in its tuple's head
//! and the rest after the head. An encoder writes from the free memory pointer on, before it reserves that memory, so its
//! operands must have their values by then.
//!
//! Decoding accepts what Solidity's does: offsets may lead anywhere in the data, tails may overlap, and nothing looks at
//! bytes that no value uses. Data that is too short, an offset or length past its end and a word that is not canonical
//! all revert with empty data. The result never shares memory with the input, except `bytes` and `string` values, which
//! nothing changes.

use super::abi::shl;
use super::effects::full_word;
use super::func::Word;
use super::memory::{has_pointer, in_one_word, suffix};
use super::ops::{self, Helpers};
use super::tree::{S, Y, run};
use crate::lang::ir::{Program, Ty};

/// The helpers that never vary.
pub const HELPERS: [(&str, &str); 6] = [
    (
        // The word after the bytes is free, so clearing all of it is allowed.
        "append_bytes",
        "function append_bytes(to, data) -> end {
    mstore(to, mload(data))
    end := place_bytes(add(to, 32), data)
}",
    ),
    (
        // Only the bytes, with zeros up to a whole word.
        "place_bytes",
        "function place_bytes(to, data) -> end {
    let size := mload(data)
    mcopy(to, add(data, 32), size)
    mstore(add(to, size), 0)
    end := add(to, and(add(size, 31), not(31)))
}",
    ),
    (
        // The place that the offset at `head` leads to. `base` is where the head's tuple starts.
        "tail_calldata",
        "function tail_calldata(base, head) -> at {
    at := calldataload(head)
    if shr(64, at) { revert(0, 0) }
    at := add(base, at)
}",
    ),
    (
        "tail_memory",
        "function tail_memory(base, head) -> at {
    at := mload(head)
    if shr(64, at) { revert(0, 0) }
    at := add(base, at)
}",
    ),
    (
        "read_calldata_bytes",
        "function read_calldata_bytes(at, end) -> data {
    let size := size_calldata(at, end, 1)
    data := allocate_bytes(size)
    calldatacopy(add(data, 32), add(at, 32), size)
}",
    ),
    (
        // The value stays where it is.
        "read_memory_bytes",
        "function read_memory_bytes(at, end) -> data {
    pop(size_memory(at, end, 1))
    data := at
}",
    ),
];

/// `size_S(at, end, unit)`: the number of elements at `at`, each at least `unit` bytes long, which must end by `end`.
fn size_helper(source: Source) -> (String, String) {
    let name = format!("size_{}", source.name());
    let text = format!(
        "function {name}(at, end, unit) -> size {{
    if gt(add(at, 32), end) {{ revert(0, 0) }}
    size := {}(at)
    if gt(size, div(sub(end, add(at, 32)), unit)) {{ revert(0, 0) }}
}}",
        source.load()
    );
    (name, text)
}

/// The helpers that are the same for both sources.
pub fn source_helpers() -> [(String, String); 2] {
    [size_helper(Source::Calldata), size_helper(Source::Memory)]
}

/// The words that a value of type `ty` takes in the head of a tuple.
fn head_words(p: &Program, ty: &Ty) -> usize {
    if has_pointer(p, ty) { 1 } else { p.words(ty) }
}

/// The bytes of the head of a tuple of `types`.
pub fn head_size<'t>(p: &Program, types: impl IntoIterator<Item = &'t Ty>) -> usize {
    types.into_iter().map(|ty| 32 * head_words(p, ty)).sum()
}

/// The bytes from `from` to `to`.
pub fn distance(from: &Y, to: &Y) -> Y {
    let ((base, start), (other, end)) = (split(from), split(to));
    if base == other { Y::num(end - start) } else { Y::call("sub", [to.clone(), from.clone()]) }
}

/// A pointer as another one and a fixed number of bytes.
fn split(pointer: &Y) -> (&Y, usize) {
    if let Y::Call(name, args, _) = pointer
        && name == "add"
        && let [base, Y::Num(n)] = args.as_slice()
        && let Ok(n) = n.parse()
    {
        return (base, n);
    }
    (pointer, 0)
}

/// Where an encoder has come to. A value without a fixed size moves it by an amount that only the running code knows.
pub struct Cursor<F> {
    pub at: Y,
    /// Makes the place that holds such a position.
    temporary: Option<F>,
    word: Option<Word>,
}

impl<F: FnOnce() -> Word> Cursor<F> {
    pub fn new(at: Y, temporary: F) -> Self {
        Cursor { at, temporary: Some(temporary), word: None }
    }

    /// Appends the value at `data` with `helper`.
    pub fn append(&mut self, out: &mut Vec<S>, helper: &str, data: Y) {
        let y = Y::call(helper, [self.at.clone(), data]);
        if let Some(word) = &self.word {
            out.push(word.set(y));
            self.at = word.read();
            return;
        }
        let word = self.temporary.take().expect("taken only with `word`")();
        out.push(word.declare(y));
        self.at = word.read();
        self.word = Some(word);
    }
}

/// Writes the encoding of `values` as a tuple from `at`, and returns its end. Each value is one word or the pointer to a
/// struct or fixed array. `temporary` makes a place for the end when that is not a fixed distance away.
pub fn encode(
    p: &Program,
    helpers: &mut Helpers,
    out: &mut Vec<S>,
    at: &Y,
    values: Vec<(Y, &Ty)>,
    temporary: impl FnOnce() -> Word,
) -> Y {
    let head = head_size(p, values.iter().map(|(_, ty)| *ty));
    let mut end = Cursor::new(at.clone().plus(head), temporary);
    let mut to = at.clone();
    for (y, ty) in values {
        if has_pointer(p, ty) {
            out.push(run("mstore", [to.clone(), distance(at, &end.at)]));
            end.append(out, &append_helper(p, helpers, ty), y);
        } else {
            out.push(place_static(p, ty, to.clone(), y));
        }
        to = to.offset(head_words(p, ty));
    }
    end.at
}

/// Writes `values` from `at`, each in its own width and with nothing between them, and returns the end. The
/// elements of an array fill whole words. `temporary` makes a place for the end when that is not a fixed distance away.
pub fn encode_packed(
    p: &Program,
    helpers: &mut Helpers,
    out: &mut Vec<S>,
    at: &Y,
    values: Vec<(Y, &Ty)>,
    temporary: impl FnOnce() -> Word,
) -> Y {
    let mut end = Cursor::new(at.clone(), temporary);
    for (y, ty) in values {
        let bytes = match ty {
            Ty::DynBytes | Ty::String => {
                end.append(out, "append_packed", y);
                continue;
            }
            Ty::Bytes(n) => usize::from(*n),
            Ty::Uint(bits) | Ty::Int(bits) => usize::from(bits / 8),
            Ty::Bool | Ty::Enum(_) => 1,
            Ty::Address | Ty::Contract(_) => 20,
            Ty::List(_) => {
                end.append(out, &place_helper(p, helpers, ty), y);
                continue;
            }
            Ty::Array(..) => {
                out.push(place_static(p, ty, end.at.clone(), y));
                end.at = end.at.offset(p.words(ty));
                continue;
            }
            _ => unreachable!("checked: a type with a packed encoding"),
        };
        // What the word holds beyond the value's own bytes is overwritten or never read.
        let left = if matches!(ty, Ty::Bytes(_)) || bytes == 32 { y } else { shl(256 - 8 * bytes, y) };
        out.push(run("mstore", [end.at.clone(), left]));
        end.at = end.at.plus(bytes);
    }
    end.at
}

/// Writes a static value at `to`.
fn place_static(p: &Program, ty: &Ty, to: Y, y: Y) -> S {
    match p.words(ty) {
        _ if in_one_word(ty) => run("mstore", [to, y]),
        1 => run("mstore", [to, Y::load(y)]),
        words => run("mcopy", [to, y, Y::num(32 * words)]),
    }
}

/// The value of type `ty` in memory at `at`.
fn value_at(ty: &Ty, at: Y) -> Y {
    if in_one_word(ty) { Y::load(at) } else { at }
}

/// `append_T(to, data) -> end`: writes the tail of a dynamic value, which starts at `to`.
fn append_helper(p: &Program, helpers: &mut Helpers, ty: &Ty) -> String {
    let name = format!("append_{}", suffix(p, ty));
    if helpers.has(&name) {
        return name;
    }
    let (to, data, end) = (Y::var("to"), Y::var("data"), Y::var("end"));
    let lines = match ty {
        Ty::List(element) => {
            let items = append_items(p, helpers, element);
            vec![
                "mstore(to, mload(data))".to_owned(),
                format!("end := {items}(add(to, 32), add(data, 32), mload(data))"),
            ]
        }
        Ty::Array(element, len) => vec![format!("end := {}(to, data, {len})", append_items(p, helpers, element))],
        Ty::Struct(s) => {
            let fields = &p.structs[*s].fields;
            let mut lines = vec![format!("end := add(to, {})", head_size(p, fields.iter().map(|(_, ty)| ty)))];
            let (mut head, mut from) = (to.clone(), data);
            for (_, ty) in fields {
                let y = value_at(ty, from.clone());
                if has_pointer(p, ty) {
                    lines.push(run("mstore", [head.clone(), Y::call("sub", [end.clone(), to.clone()])]).to_line());
                    lines.push(format!("end := {}(end, {y})", append_helper(p, helpers, ty)));
                } else {
                    lines.push(place_static(p, ty, head.clone(), y).to_line());
                }
                head = head.offset(head_words(p, ty));
                from = from.offset(p.words(ty));
            }
            lines
        }
        _ => unreachable!("`append_bytes` is always there, and no other type is dynamic"),
    };
    helpers.function(&name, "to, data", "end", &lines);
    name
}

/// `append_items_T(to, data, count) -> end`: writes array elements as a tuple.
fn append_items(p: &Program, helpers: &mut Helpers, element: &Ty) -> String {
    let name = format!("append_items_{}", suffix(p, element));
    if helpers.has(&name) {
        return name;
    }
    let size = 32 * p.words(element);
    let lines = if has_pointer(p, element) {
        let append = append_helper(p, helpers, element);
        vec![
            "end := add(to, shl(5, count))".to_owned(),
            "for { let head := to } count { count := sub(count, 1) } {".to_owned(),
            "    mstore(head, sub(end, to))".to_owned(),
            format!("    end := {append}(end, {})", value_at(element, Y::var("data"))),
            "    head := add(head, 32)".to_owned(),
            format!("    data := add(data, {size})"),
            "}".to_owned(),
        ]
    } else {
        copy_items(size)
    };
    helpers.function(&name, "to, data, count", "end", &lines);
    name
}

/// The lines that copy `count` elements of `size` bytes.
fn copy_items(size: usize) -> Vec<String> {
    vec![
        format!("let size := mul(count, {size})"),
        "mcopy(to, data, size)".to_owned(),
        "end := add(to, size)".to_owned(),
    ]
}

/// The topic of an indexed event field: the value itself if it is a word, else the hash of its parts one after another,
/// with no offset and no length. Every part inside another value fills whole words.
pub fn topic(p: &Program, helpers: &mut Helpers, ty: &Ty, y: Y) -> Y {
    match ty {
        _ if ty.is_word() => y,
        Ty::DynBytes | Ty::String => Y::call("hash_bytes", [y]),
        _ => {
            let place = place_helper(p, helpers, ty);
            let lines = ["let at := mload(64)".to_owned(), format!("r := keccak256(at, sub({place}(at, data), at))")];
            Y::call(helpers.define(format!("hash_{}", suffix(p, ty)), "data", &lines), [y])
        }
    }
}

/// `place_T(to, data) -> end`: writes a value's parts with no offset and no length.
fn place_helper(p: &Program, helpers: &mut Helpers, ty: &Ty) -> String {
    let name = format!("place_{}", suffix(p, ty));
    if helpers.has(&name) {
        return name;
    }
    let lines = match ty {
        _ if !has_pointer(p, ty) => {
            let end = Y::var("to").offset(p.words(ty));
            vec![place_static(p, ty, Y::var("to"), Y::var("data")).to_line(), format!("end := {end}")]
        }
        Ty::List(element) => {
            vec![format!("end := {}(to, add(data, 32), mload(data))", place_items(p, helpers, element))]
        }
        Ty::Array(element, len) => vec![format!("end := {}(to, data, {len})", place_items(p, helpers, element))],
        Ty::Struct(s) => {
            let mut lines = vec!["end := to".to_owned()];
            let mut from = Y::var("data");
            for (_, ty) in &p.structs[*s].fields {
                let place = place_helper(p, helpers, ty);
                lines.push(format!("end := {place}(end, {})", value_at(ty, from.clone())));
                from = from.offset(p.words(ty));
            }
            lines
        }
        _ => unreachable!("`place_bytes` is always there, and no other type is dynamic"),
    };
    helpers.function(&name, "to, data", "end", &lines);
    name
}

/// `place_items_T(to, data, count) -> end`
fn place_items(p: &Program, helpers: &mut Helpers, element: &Ty) -> String {
    let name = format!("place_items_{}", suffix(p, element));
    if helpers.has(&name) {
        return name;
    }
    let size = 32 * p.words(element);
    let lines = if has_pointer(p, element) {
        let place = place_helper(p, helpers, element);
        vec![
            "end := to".to_owned(),
            "for { } count { count := sub(count, 1) } {".to_owned(),
            format!("    end := {place}(end, {})", value_at(element, Y::var("data"))),
            format!("    data := add(data, {size})"),
            "}".to_owned(),
        ]
    } else {
        copy_items(size)
    };
    helpers.function(&name, "to, data, count", "end", &lines);
    name
}

/// Where the data that a decoder reads is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Source {
    Calldata,
    Memory,
}

impl Source {
    fn name(self) -> &'static str {
        match self {
            Source::Calldata => "calldata",
            Source::Memory => "memory",
        }
    }

    fn load(self) -> &'static str {
        match self {
            Source::Calldata => "calldataload",
            Source::Memory => "mload",
        }
    }

    fn copy(self) -> &'static str {
        match self {
            Source::Calldata => "calldatacopy",
            Source::Memory => "mcopy",
        }
    }
}

/// An encoded tuple: its first byte and the end of the data. Its head must be in the data already.
#[derive(Debug, Clone)]
pub struct Encoded {
    pub source: Source,
    pub base: Y,
    pub end: Y,
}

impl Encoded {
    /// The arguments of the current call.
    pub fn arguments() -> Encoded {
        Encoded { source: Source::Calldata, base: Y::num(4), end: Y::call("calldatasize", []) }
    }

    /// The contents of the `bytes` at `data`, a pointer that is free to read again.
    pub fn contents(data: &Y) -> Encoded {
        let base = data.clone().offset(1);
        Encoded { source: Source::Memory, end: Y::call("add", [base.clone(), Y::load(data.clone())]), base }
    }

    /// The value of each of `types`: one word, or the pointer to a new struct or fixed array. An empty revert when it is
    /// not there or not canonical.
    pub fn values<'t>(&self, p: &Program, helpers: &mut Helpers, types: impl IntoIterator<Item = &'t Ty>) -> Vec<Y> {
        let mut head = 0;
        let mut out = vec![];
        for ty in types {
            let at = self.base.clone().plus(head);
            out.push(value_from(p, helpers, self.source, ty, &self.base, at, &self.end));
            head += 32 * head_words(p, ty);
        }
        out
    }
}

/// The value of type `ty` whose head is at `at`, in a tuple that starts at `base`.
fn value_from(p: &Program, helpers: &mut Helpers, source: Source, ty: &Ty, base: &Y, at: Y, end: &Y) -> Y {
    if ty.is_word() {
        return ops::canonical(p, helpers, ty, Y::call(source.load(), [at]));
    }
    Y::call(read_helper(p, helpers, source, ty), [place_of(p, source, ty, base, at), end.clone()])
}

/// Where a value that is not a word starts: its head, or where the offset there leads.
fn place_of(p: &Program, source: Source, ty: &Ty, base: &Y, at: Y) -> Y {
    if has_pointer(p, ty) { Y::call(format!("tail_{}", source.name()), [base.clone(), at]) } else { at }
}

/// `read_S_T(at, end) -> r`: the pointer to a new value.
fn read_helper(p: &Program, helpers: &mut Helpers, source: Source, ty: &Ty) -> String {
    let name = format!("read_{}_{}", source.name(), suffix(p, ty));
    if helpers.has(&name) {
        return name;
    }
    let lines = match ty {
        Ty::List(element) => {
            let unit = 32 * head_words(p, element);
            let items = fill_items(p, helpers, source, element);
            vec![
                format!("let size := size_{}(at, end, {unit})", source.name()),
                format!("r := allocate_list(size, {})", 32 * p.words(element)),
                format!("{items}(add(at, 32), end, add(r, 32), size)"),
            ]
        }
        Ty::Array(..) | Ty::Struct(_) => {
            let fill = fill_helper(p, helpers, source, ty);
            vec![format!("r := allocate({})", 32 * p.words(ty)), format!("{fill}(at, end, r)")]
        }
        _ => unreachable!("`read_S_bytes` is always there, and a word needs no helper"),
    };
    helpers.define(name, "at, end", &lines)
}

/// `fill_S_T(at, end, to)`: writes a struct or fixed array to memory at `to`.
fn fill_helper(p: &Program, helpers: &mut Helpers, source: Source, ty: &Ty) -> String {
    let name = format!("fill_{}_{}", source.name(), suffix(p, ty));
    if helpers.has(&name) {
        return name;
    }
    let types: Vec<&Ty> = match ty {
        Ty::Struct(s) => p.structs[*s].fields.iter().map(|(_, ty)| ty).collect(),
        Ty::Array(element, len) => vec![element; *len],
        _ => unreachable!("only a struct or fixed array is flat"),
    };
    let mut lines = vec![];
    if has_pointer(p, ty) {
        // What encloses a static value has checked that it is there.
        let head = head_size(p, types.iter().copied());
        lines.push(format!("if gt(add(at, {head}), end) {{ revert(0, 0) }}"));
    }
    if let Ty::Array(element, len) = ty {
        lines.push(format!("{}(at, end, to, {len})", fill_items(p, helpers, source, element)));
    } else {
        let (mut head, mut to) = (Y::var("at"), Y::var("to"));
        for ty in types {
            lines.push(fill_line(p, helpers, source, ty, &Y::var("at"), head.clone(), to.clone()));
            head = head.offset(head_words(p, ty));
            to = to.offset(p.words(ty));
        }
    }
    helpers.procedure(&name, "at, end, to", &lines);
    name
}

/// `fill_S_items_T(at, end, to, count)`: writes array elements to memory at `to`.
fn fill_items(p: &Program, helpers: &mut Helpers, source: Source, element: &Ty) -> String {
    let name = format!("fill_{}_items_{}", source.name(), suffix(p, element));
    if helpers.has(&name) {
        return name;
    }
    let size = 32 * p.words(element);
    let lines = if full_word(element) {
        vec![format!("{}(to, at, shl(5, count))", source.copy())]
    } else {
        let line = fill_line(p, helpers, source, element, &Y::var("base"), Y::var("at"), Y::var("to"));
        let mut lines = vec![
            format!("for {{ let last := add(to, mul(count, {size})) }} lt(to, last) {{ to := add(to, {size}) }} {{"),
            format!("    {line}"),
            format!("    at := add(at, {})", 32 * head_words(p, element)),
            "}".to_owned(),
        ];
        if has_pointer(p, element) {
            lines.insert(0, "let base := at".to_owned());
        }
        lines
    };
    helpers.procedure(&name, "at, end, to, count", &lines);
    name
}

/// Writes the value whose head is at `at` to memory at `to`.
fn fill_line(p: &Program, helpers: &mut Helpers, source: Source, ty: &Ty, base: &Y, at: Y, to: Y) -> String {
    let end = Y::var("end");
    if in_one_word(ty) {
        return run("mstore", [to, value_from(p, helpers, source, ty, base, at, &end)]).to_line();
    }
    run(&fill_helper(p, helpers, source, ty), [place_of(p, source, ty, base, at), end, to]).to_line()
}
