//! Generates a Yul object for a contract's public endpoints and the MIR functions behind them.
//!
//! The runtime rejects any call value, dispatches on the selector, and checks each entry's exact calldata
//! length and argument encoding, binding the arguments as `a_0`, `a_1`, ... Each entry's case body then does
//! the rest: a pure entry calls its function and returns one word; a wrapper's entry may read or write storage
//! (RFC 0002) or check the caller (RFC 0003). Each backing MIR function becomes a Yul function (`codegen::body`) with a guard before every
//! strict operation.
//! Every revert returns empty data.

use std::fmt::Write;

use anyhow::{Result, bail};

use crate::codegen::abi::{Abi, AbiFunction, AbiType};
use crate::codegen::{Notes, body};
use crate::declare::origins::BodyOrigins;
use crate::mir::export::Export;
use crate::mir::ir::Function;
use crate::sourcemap::items::Items;
use crate::sourcemap::origin::{Lines, Marks, Precision, Role, use_source};

pub const REVERT: &str = "{ revert(0, 0) }";

/// One public endpoint and the Yul that runs after the dispatcher has checked and decoded its calldata.
#[derive(Debug, Clone)]
pub struct Entry {
    pub abi: AbiFunction,
    /// Statements that see the arguments as `a_0`, `a_1`, ... and must end by returning or reverting. A body
    /// calls its backing function, if any, by `function_name`.
    pub body: Vec<String>,
    /// Item IDs of every function the body calls (RFC 0006). An item that the optimized profile writes in place
    /// (RFC 0032) is not among them, though it still is `abi.source` if it is the only one.
    pub calls: Vec<u64>,
}

/// RFC 0006: a constructor in creation code. Its arguments are appended to the creation bytecode, one word
/// each; creation reverts unless exactly those words follow the code, each canonical, and no value is sent.
#[derive(Debug, Clone)]
pub struct Creation {
    /// The constructor's argument types, one appended word each.
    pub params: Vec<AbiType>,
    /// How the code finds its own size, which the arguments follow.
    pub size: CodeSize,
    /// Statements that see the arguments as `a_0`, `a_1`, ... and fall through; creation then returns the
    /// runtime. A revert aborts creation.
    pub body: Vec<String>,
    /// Item IDs of the functions the body calls.
    pub calls: Vec<u64>,
}

/// The Yul expression for the size of creation code without its arguments.
///
/// solc lays out the creation code, then the runtime, then any constants that its optimizer moved out of the
/// creation code: one of many bytes that the code uses twice is cheaper to copy from there.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CodeSize {
    /// The end of the runtime, right only if solc moves no constant. Contracts whose creation bytes have published
    /// proofs (RFC 0024) use it, so it stays for the constructors where it holds.
    ThroughRuntime,
    /// `datasize` of the whole object, always right.
    Object,
}

impl CodeSize {
    fn yul(self, object: &str) -> String {
        match self {
            CodeSize::ThroughRuntime => "add(dataoffset(\"Runtime\"), datasize(\"Runtime\"))".to_owned(),
            CodeSize::Object => format!("datasize(\"{object}\")"),
        }
    }
}

impl Entry {
    /// The pure entry for `abi`: call the backing function and return its one-word result.
    fn pure(f: &Function, abi: &AbiFunction) -> Entry {
        let args: Vec<String> = (0..abi.params.len()).map(|i| format!("a_{i}")).collect();
        let body = vec![format!("mstore(0, {}({}))", function_name(f), args.join(", ")), "return(0, 32)".to_owned()];
        Entry { abi: abi.clone(), body, calls: vec![f.item_id] }
    }
}

/// The pure contract. Assumes every function passed `validate` and that `abi` is `Abi::of(export)`.
pub fn generate(export: &Export, abi: &Abi) -> String {
    let pure = |a: &AbiFunction| Entry::pure(a.backing(export).expect("a pure endpoint has its function"), a);
    let entries: Vec<Entry> = abi.functions.iter().map(pure).collect();
    assemble(export, &entries).expect("every pure entry is backed by an exported function")
}

/// The contract with exactly these endpoints, in order, and the validated functions they call. The caller
/// checks the endpoints' names and selectors with `Abi::new`. Fails if an endpoint's backing function is
/// not in `export`.
pub fn assemble(export: &Export, entries: &[Entry]) -> Result<String> {
    assemble_contract(export, entries, None, (&[], &[]), None)
}

/// `assemble`, with a constructor in creation code (RFC 0006) and the `(runtime, creation)` helper functions, each
/// declared only in the code block that calls it. Without them the output is exactly `assemble`'s.
///
/// With `notes`, comments also map the dispatcher, decoding and item functions to their source; `plan::lower` maps the
/// bodies and helpers. The comments are the only difference.
pub(crate) fn assemble_contract(
    export: &Export,
    entries: &[Entry],
    creation: Option<&Creation>,
    (runtime_helpers, creation_helpers): (&[String], &[String]),
    notes: Option<Notes>,
) -> Result<String> {
    let items = notes.map(|n| (n.marks, n.items));
    let exported = |id: &&u64| Function::by_id(&export.functions, **id).is_some();
    for e in entries {
        let missing = e.abi.source.iter().chain(&e.calls).find(|id| !exported(id));
        if let Some(id) = missing {
            bail!("endpoint {} calls item {id}, which {} does not export", e.abi.signature(), export.crate_name);
        }
    }
    if let Some(id) = creation.and_then(|c| c.calls.iter().find(|id| !exported(id))) {
        bail!("the constructor calls item {id}, which {} does not export", export.crate_name);
    }
    let mut out = Lines::new(notes.map(|n| n.marks));
    out.put(0, Role::CallValue, format!("if callvalue() {REVERT}"));
    out.put(0, Role::Dispatch, "switch shr(224, calldataload(0))");
    for (i, e) in entries.iter().enumerate() {
        let body = notes.map(|n| &n.origins.endpoints[i]);
        out.at(Precision::Generated, body.map(|b| b.head.mapped()));
        out.put(0, Role::Dispatch, format!("case {} {{", e.abi.selector_hex()));
        dispatch(&e.abi, body, &mut out);
        out.extend(e.body.iter().map(|s| format!("    {s}")));
        out.extend(["}".to_owned()]);
    }
    out.at(Precision::Generated, None);
    out.put(0, Role::Dispatch, format!("default {REVERT}"));
    let called = |f: &Function| entries.iter().any(|e| e.calls.contains(&f.item_id));
    out.extend(functions(export, called, runtime_helpers, items));
    let runtime = indented(out, 12);

    let object = object_name(&export.crate_name);
    let creation_code = match creation {
        None => {
            let mut out = Lines::new(notes.map(|n| n.marks));
            INSTALL_RUNTIME.iter().for_each(|s| out.put(0, Role::Install, s));
            indented(out, 8)
        }
        Some(c) => constructor(export, c, creation_helpers, notes),
    };
    let used = |indent: &str| notes.map_or_else(String::new, |n| format!("{indent}{}\n", use_source(n.file)));
    let (outer, inner) = (used(""), used("    "));
    Ok(format!(
        "// Generated by barchan {} from {}. Do not edit.\n\
         {outer}object \"{object}\" {{\n    code {{\n{creation_code}    }}\n{inner}    object \"Runtime\" {{\n        code {{\n{runtime}        }}\n    }}\n}}\n",
        env!("CARGO_PKG_VERSION"),
        export.target,
    ))
}

/// The text of `lines`, each `indent` columns in.
fn indented(lines: Lines, indent: usize) -> String {
    let mut out = String::new();
    lines.into_lines().iter().for_each(|s| writeln!(out, "{:indent$}{s}", "").expect("writing to a string"));
    out
}

/// The creation code with a constructor: reject value and any but the exact argument words, decode them as
/// the dispatcher does, run the body, then install the runtime. The arguments follow the whole object.
fn constructor(export: &Export, c: &Creation, helpers: &[String], notes: Option<Notes>) -> String {
    let mut out = Lines::new(notes.map(|n| n.marks));
    let args = 32 * c.params.len();
    let body = notes.and_then(|n| n.origins.constructor.as_ref());
    let head = body.map(|b| b.head.mapped());
    out.at(Precision::Generated, head);
    out.put(0, Role::CallValue, format!("if callvalue() {REVERT}"));
    let size = c.size.yul(&object_name(&export.crate_name));
    out.put(0, Role::ArgumentLength, format!("if iszero(eq(codesize(), add({size}, {args}))) {REVERT}"));
    if args > 0 {
        out.put(0, Role::ArgumentDecoding, format!("codecopy(0, sub(codesize(), {args}), {args})"));
    }
    for (i, ty) in c.params.iter().enumerate() {
        let arg = format!("a_{i}");
        out.at(Precision::Generated, body.map(|b| b.params[i].span.mapped()));
        out.put(0, Role::ArgumentDecoding, format!("let {arg} := mload({})", 32 * i));
        if let Some(invalid) = ty.invalid_encoding(&arg) {
            out.put(0, Role::ArgumentDecoding, format!("if {invalid} {REVERT}"));
        }
    }
    out.extend(c.body.iter().cloned());
    out.at(Precision::Generated, head);
    INSTALL_RUNTIME.iter().for_each(|s| out.put(0, Role::Install, s));
    out.extend(functions(export, |f| c.calls.contains(&f.item_id), helpers, notes.map(|n| (n.marks, n.items))));
    indented(out, 8)
}

/// The creation code's last statements: copy the runtime to memory and return it.
const INSTALL_RUNTIME: [&str; 2] =
    ["datacopy(0, dataoffset(\"Runtime\"), datasize(\"Runtime\"))", "return(0, datasize(\"Runtime\"))"];

/// The Yul functions one code block declares: the exported functions it calls, directly or through other
/// functions' calls (RFC 0017), in export order, then the helpers, each after a blank line. With `notes`, comments map
/// each function.
pub(crate) fn functions(
    export: &Export,
    called: impl Fn(&Function) -> bool,
    helpers: &[String],
    notes: Option<(&Marks, &Items)>,
) -> Vec<String> {
    let mut needed: Vec<u64> = export.functions.iter().filter(|f| called(f)).map(|f| f.item_id).collect();
    let mut k = 0;
    while let Some(id) = needed.get(k).copied() {
        let f = Function::by_id(&export.functions, id).expect("validated: callees are exported");
        for callee in f.callees() {
            if !needed.contains(&callee) {
                needed.push(callee);
            }
        }
        k += 1;
    }
    let mut out = vec![];
    for f in export.functions.iter().filter(|f| needed.contains(&f.item_id)) {
        out.push(String::new());
        out.extend(body::function(f, &export.functions, notes));
    }
    for h in helpers {
        out.push(String::new());
        out.extend(h.lines().map(str::to_owned));
    }
    out
}

/// The start of one `case`: check the calldata length and decode each argument into `a_<i>`.
fn dispatch(entry: &AbiFunction, origins: Option<&BodyOrigins>, out: &mut Lines) {
    out.put(1, Role::ArgumentLength, format!("if iszero(eq(calldatasize(), {})) {REVERT}", entry.calldata_len()));
    for (i, ty) in entry.params.iter().enumerate() {
        let arg = format!("a_{i}");
        out.at(Precision::Generated, origins.map(|o| o.params[i].span.mapped()));
        out.put(1, Role::ArgumentDecoding, format!("let {arg} := calldataload({})", 4 + 32 * i));
        if let Some(invalid) = ty.invalid_encoding(&arg) {
            out.put(1, Role::ArgumentDecoding, format!("if {invalid} {REVERT}"));
        }
    }
}

/// The Yul name of the function computing `f`.
pub fn function_name(f: &Function) -> String {
    format!("fn_{}", f.name())
}

/// The Yul object name for a crate: `counter` becomes `Counter`, `add_two` becomes `AddTwo`. The object inside it has
/// the name `Runtime`, which solc then allows no other, so `runtime` becomes `CRuntime`.
pub fn object_name(crate_name: &str) -> String {
    let name: String = crate_name
        .split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|s| !s.is_empty())
        .map(|s| s[..1].to_ascii_uppercase() + &s[1..])
        .collect();
    let taken = name.is_empty() || name == "Runtime" || name.starts_with(|c: char| c.is_ascii_digit());
    if taken { format!("C{name}") } else { name }
}

#[cfg(test)]
mod tests {
    use super::object_name;

    #[test]
    fn an_object_name_is_an_identifier_that_solc_allows() {
        for (name, object) in
            [("counter", "Counter"), ("add_two", "AddTwo"), ("7up", "C7up"), ("", "C"), ("runtime", "CRuntime")]
        {
            assert_eq!(object_name(name), object);
        }
    }
}
