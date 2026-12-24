//! Values in memory: `[T]` arrays, `bytes` and `string`.
//!
//! Each is one word: the pointer to its length, which its elements follow, each as flat as in a fixed array. Nothing
//! changes a `bytes` or `string` once it exists, so values may share one, and one may lie inside another.
//!
//! An assignment can change an element of a `[T]`, but only through a local (`Lower::owned`). Such a local has its own
//! copies, made by `copy_T` for one array and by `own_T` for those inside a struct or fixed array.

use super::ops::Helpers;
use super::tree::{S, Y, run};
use crate::lang::ir::{Program, Ty};

/// The helpers that never vary.
pub const HELPERS: [(&str, &str); 10] = [
    (
        // Solidity's limit: the free memory pointer stays below 2^64. `size` is below 2^255.
        "allocate",
        "function allocate(size) -> at {
    at := mload(64)
    let end := add(at, and(add(size, 31), not(31)))
    if shr(64, end) { panic(0x41) }
    mstore(64, end)
}",
    ),
    (
        "allocate_list",
        "function allocate_list(count, size) -> list {
    if shr(64, count) { panic(0x41) }
    list := allocate(add(mul(count, size), 32))
    mstore(list, count)
}",
    ),
    (
        "allocate_bytes",
        "function allocate_bytes(size) -> data {
    if shr(64, size) { panic(0x41) }
    data := allocate(add(size, 32))
    mstore(data, size)
}",
    ),
    (
        // `allocate_bytes` for a size that has a bound: see `BOUNDED`.
        "reserve_bytes",
        "function reserve_bytes(size) -> data {
    data := mload(64)
    mstore(64, and(add(add(data, size), 63), not(31)))
    mstore(data, size)
}",
    ),
    (
        "list_element",
        "function list_element(list, index, size) -> r {
    if iszero(lt(index, mload(list))) { panic(0x32) }
    r := add(add(list, 32), mul(index, size))
}",
    ),
    (
        "repeat_word",
        "function repeat_word(word, count) -> list {
    list := allocate_list(count, 32)
    if count {
        mstore(add(list, 32), word)
        repeat(add(list, 32), 32, mul(count, 32))
    }
}",
    ),
    (
        "repeat_words",
        "function repeat_words(from, count, size) -> list {
    list := allocate_list(count, size)
    if count {
        mcopy(add(list, 32), from, size)
        repeat(add(list, 32), size, mul(count, size))
    }
}",
    ),
    (
        "byte_at",
        "function byte_at(data, index) -> r {
    if iszero(lt(index, mload(data))) { panic(0x32) }
    r := shl(248, byte(0, mload(add(add(data, 32), index))))
}",
    ),
    (
        "slice",
        "function slice(data, start, end) -> r {
    if or(gt(start, end), gt(end, mload(data))) { revert(0, 0) }
    let size := sub(end, start)
    r := allocate_bytes(size)
    mcopy(add(r, 32), add(add(data, 32), start), size)
}",
    ),
    (
        // The first bytes as the most significant ones of a word, with zeros after the last.
        "leading_bytes",
        "function leading_bytes(data, count) -> r {
    let size := mload(data)
    if lt(size, count) { count := size }
    r := first_bytes(mload(add(data, 32)), count)
}",
    ),
];

/// The helpers whose allocation can't reach the limit of `allocate`, so that the optimizer gets one without its checks
/// and can inline it. The size is that of the calldata, of the last reply, of an account's code or of a part of a value
/// in memory. A transaction pays for each of these byte by byte, and all other memory is written once it is allocated,
/// so gas ends the transaction long before the sum of all sizes is 2^64.
pub const BOUNDED: [&str; 5] = ["whole_calldata", "return_data", "code_of", "slice", "read_calldata_bytes"];

/// Whether the stack holds a value of the type as one word: a word, or the pointer to a `[T]`, `bytes` or `string`. A
/// struct or fixed array is flat in the memory that it is part of.
pub fn in_one_word(ty: &Ty) -> bool {
    ty.is_simple() || matches!(ty, Ty::List(_))
}

/// Whether a value of the type holds a `[T]`, so that a copy of its words would share the elements.
pub fn has_list(p: &Program, ty: &Ty) -> bool {
    match ty {
        Ty::List(_) => true,
        Ty::Array(element, _) => has_list(p, element),
        Ty::Struct(s) => p.structs[*s].fields.iter().any(|(_, ty)| has_list(p, ty)),
        Ty::Tuple(types) => types.iter().any(|ty| has_list(p, ty)),
        _ => false,
    }
}

/// Whether the size of a value depends on the value: the ABI's dynamic types. Such a value has pointers.
pub fn has_pointer(p: &Program, ty: &Ty) -> bool {
    match ty {
        Ty::List(_) | Ty::DynBytes | Ty::String => true,
        Ty::Array(element, _) => has_pointer(p, element),
        Ty::Struct(s) => p.structs[*s].fields.iter().any(|(_, ty)| has_pointer(p, ty)),
        Ty::Tuple(types) => types.iter().any(|ty| has_pointer(p, ty)),
        _ => false,
    }
}

/// The type's name inside a helper's name. Types with the same name have the same representation everywhere.
pub fn suffix(p: &Program, ty: &Ty) -> String {
    match ty {
        Ty::Enum(i) => format!("enum_{}", p.enums[*i].variants.len()),
        Ty::DynBytes | Ty::String => "bytes".to_owned(),
        Ty::Struct(i) => format!("struct_{i}"),
        Ty::Array(element, len) => format!("{}_x{len}", suffix(p, element)),
        Ty::List(element) => format!("{}_list", suffix(p, element)),
        Ty::Map(..) => "map".to_owned(),
        other => p.abi_name(other),
    }
}

/// `copy_T(list) -> r`: a copy of a `[T]` that shares only `bytes` and `string` values.
pub fn copy_list(p: &Program, helpers: &mut Helpers, element: &Ty, list: Y) -> Y {
    let name = format!("copy_{}_list", suffix(p, element));
    if !helpers.has(&name) {
        let size = 32 * p.words(element);
        let mut lines = vec![
            format!("r := allocate_list(mload(list), {size})"),
            format!("let total := mul(mload(list), {size})"),
            "mcopy(add(r, 32), add(list, 32), total)".to_owned(),
        ];
        if has_list(p, element) {
            let at = Y::var("at");
            lines.push("let at := add(r, 32)".to_owned());
            lines.push(format!("for {{ let end := add(at, total) }} lt(at, end) {{ at := add(at, {size}) }} {{"));
            lines.extend(own_lines(p, helpers, element, &at).into_iter().map(|line| format!("    {line}")));
            lines.push("}".to_owned());
        }
        helpers.define(name.clone(), "list", &lines);
    }
    Y::call(name, [list])
}

/// `own_T(at)`: replaces every `[T]` in the struct or array at `at` by a copy.
pub fn own(p: &Program, helpers: &mut Helpers, ty: &Ty) -> String {
    let name = format!("own_{}", suffix(p, ty));
    if helpers.has(&name) {
        return name;
    }
    let mut lines = vec![];
    match ty {
        Ty::Struct(s) => {
            let mut at = Y::var("at");
            for (_, ty) in &p.structs[*s].fields {
                lines.extend(own_lines(p, helpers, ty, &at));
                at = at.offset(p.words(ty));
            }
        }
        Ty::Array(element, len) => {
            let size = 32 * p.words(element);
            lines.push(format!(
                "for {{ let end := add(at, {}) }} lt(at, end) {{ at := add(at, {size}) }} {{",
                len * size
            ));
            let inner = own_lines(p, helpers, element, &Y::var("at"));
            lines.extend(inner.into_iter().map(|line| format!("    {line}")));
            lines.push("}".to_owned());
        }
        _ => unreachable!("only a struct or fixed array is flat"),
    }
    helpers.procedure(&name, "at", &lines);
    name
}

/// Gives the value of type `ty` at `at` its own arrays.
fn own_lines(p: &Program, helpers: &mut Helpers, ty: &Ty, at: &Y) -> Option<String> {
    match ty {
        _ if !has_list(p, ty) => None,
        Ty::List(element) => Some(format!("mstore({at}, {})", copy_list(p, helpers, element, Y::load(at.clone())))),
        _ => Some(format!("{}({at})", own(p, helpers, ty))),
    }
}

/// The initial value of a type that is one word. An empty array has nothing that could change, so any may share it.
pub fn initial(ty: &Ty) -> Y {
    if ty.is_word() { Y::num(0) } else { Y::call("allocate_bytes", [Y::num(0)]) }
}

/// Sets the value of type `ty` in memory at `at` to the initial one.
pub fn reset(p: &Program, helpers: &mut Helpers, ty: &Ty, at: Y) -> S {
    if in_one_word(ty) {
        return run("mstore", [at, initial(ty)]);
    }
    if !has_pointer(p, ty) {
        // Reading past the end of calldata gives zeros.
        return run("calldatacopy", [at, Y::call("calldatasize", []), Y::num(32 * p.words(ty))]);
    }
    let name = format!("reset_{}", suffix(p, ty));
    if !helpers.has(&name) {
        let mut parts: Vec<&Ty> = vec![];
        match ty {
            Ty::Struct(s) => parts.extend(p.structs[*s].fields.iter().map(|(_, ty)| ty)),
            Ty::Array(element, len) => parts.extend(std::iter::repeat_n(&**element, *len)),
            _ => unreachable!("only a struct or fixed array is flat"),
        }
        let mut at = Y::var("at");
        let mut lines = vec![];
        for ty in parts {
            lines.push(reset(p, helpers, ty, at.clone()).to_line());
            at = at.offset(p.words(ty));
        }
        helpers.procedure(&name, "at", &lines);
    }
    run(&name, [at])
}
