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
use crate::codegen::body;
use crate::declare::origins::{BodyOrigins, Origins};
use crate::mir::export::Export;
use crate::mir::ir::Function;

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
/// With `source`, a `CONTRACT` file's name and origins, comments also name the file for solc and map the
/// dispatcher, decoding and item functions to it (RFC 0029); `plan::lower` maps the bodies and helpers. The
/// comments are the only difference.
pub(crate) fn assemble_contract(
    export: &Export,
    entries: &[Entry],
    creation: Option<&Creation>,
    (runtime_helpers, creation_helpers): (&[String], &[String]),
    source: Option<(&str, &Origins)>,
) -> Result<String> {
    let origins = source.map(|(_, o)| o);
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
    let mut runtime = String::new();
    let mut line = |indent: usize, s: &str| writeln!(runtime, "{:indent$}{s}", "", indent = 12 + 4 * indent).unwrap();
    let whole = origins.map(|o| o.file.annotation());
    whole.iter().for_each(|a| line(0, a));
    line(0, &format!("if callvalue() {REVERT}"));
    line(0, "switch shr(224, calldataload(0))");
    for (i, e) in entries.iter().enumerate() {
        let body = origins.map(|o| &o.endpoints[i]);
        body.iter().for_each(|b| line(0, &b.head.annotation()));
        line(0, &format!("case {} {{", e.abi.selector_hex()));
        for s in dispatch(&e.abi, body).iter().chain(&e.body) {
            line(1, s);
        }
        line(0, "}");
    }
    whole.iter().for_each(|a| line(0, a));
    line(0, &format!("default {REVERT}"));
    let called = |f: &Function| entries.iter().any(|e| e.calls.contains(&f.item_id));
    for s in functions(export, called, runtime_helpers, origins) {
        line(0, &s);
    }

    let object = object_name(&export.crate_name);
    let creation_code = match creation {
        None => whole.iter().map(String::as_str).chain(INSTALL_RUNTIME).map(|s| format!("        {s}\n")).collect(),
        Some(c) => constructor(export, c, creation_helpers, origins),
    };
    // solc reads the source list from the comment before each object.
    let used = |indent: &str| match source {
        Some((name, _)) => format!("{indent}/// @use-src 0:\"{name}\"\n"),
        None => String::new(),
    };
    let (outer, inner) = (used(""), used("    "));
    Ok(format!(
        "// Generated by barchan {} from {}. Do not edit.\n\
         {outer}object \"{object}\" {{\n    code {{\n{creation_code}    }}\n{inner}    object \"Runtime\" {{\n        code {{\n{runtime}        }}\n    }}\n}}\n",
        env!("CARGO_PKG_VERSION"),
        export.target,
    ))
}

/// The creation code with a constructor: reject value and any but the exact argument words, decode them as
/// the dispatcher does, run the body, then install the runtime. The arguments follow the whole object.
fn constructor(export: &Export, c: &Creation, helpers: &[String], origins: Option<&Origins>) -> String {
    let mut out = String::new();
    let mut line = |s: &str| writeln!(out, "        {s}").unwrap();
    let args = 32 * c.params.len();
    let body = origins.and_then(|o| o.constructor.as_ref());
    let head = body.map(|b| b.head.annotation());
    head.iter().for_each(|a| line(a));
    line(&format!("if callvalue() {REVERT}"));
    let size = c.size.yul(&object_name(&export.crate_name));
    line(&format!("if iszero(eq(codesize(), add({size}, {args}))) {REVERT}"));
    if args > 0 {
        line(&format!("codecopy(0, sub(codesize(), {args}), {args})"));
    }
    for (i, ty) in c.params.iter().enumerate() {
        let arg = format!("a_{i}");
        body.iter().for_each(|b| line(&b.params[i].span.annotation()));
        line(&format!("let {arg} := mload({})", 32 * i));
        if let Some(invalid) = ty.invalid_encoding(&arg) {
            line(&format!("if {invalid} {REVERT}"));
        }
    }
    for s in c.body.iter().map(String::as_str).chain(head.as_deref()).chain(INSTALL_RUNTIME) {
        line(s);
    }
    for s in functions(export, |f| c.calls.contains(&f.item_id), helpers, origins) {
        line(&s);
    }
    out
}

/// The creation code's last statements: copy the runtime to memory and return it.
const INSTALL_RUNTIME: [&str; 2] =
    ["datacopy(0, dataoffset(\"Runtime\"), datasize(\"Runtime\"))", "return(0, datasize(\"Runtime\"))"];

/// The Yul functions one code block declares: the exported functions it calls, directly or through other
/// functions' calls (RFC 0017), in export order, then the helpers, each after a blank line. With `origins`, a
/// function maps to its `item` declaration, or to the whole file if only other functions call it.
pub(crate) fn functions(
    export: &Export,
    called: impl Fn(&Function) -> bool,
    helpers: &[String],
    origins: Option<&Origins>,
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
        out.extend(origins.map(|o| o.items.get(f.name()).unwrap_or(&o.file).annotation()));
        out.extend(body::function(f, &export.functions));
    }
    for h in helpers {
        out.push(String::new());
        out.extend(h.lines().map(str::to_owned));
    }
    out
}

/// The start of one `case`: check the calldata length and decode each argument into `a_<i>`.
fn dispatch(entry: &AbiFunction, origins: Option<&BodyOrigins>) -> Vec<String> {
    let mut out = vec![format!("if iszero(eq(calldatasize(), {})) {REVERT}", entry.calldata_len())];
    for (i, ty) in entry.params.iter().enumerate() {
        let arg = format!("a_{i}");
        out.extend(origins.map(|o| o.params[i].span.annotation()));
        out.push(format!("let {arg} := calldataload({})", 4 + 32 * i));
        if let Some(invalid) = ty.invalid_encoding(&arg) {
            out.push(format!("if {invalid} {REVERT}"));
        }
    }
    out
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
