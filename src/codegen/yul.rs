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
    /// Item IDs of every function the body calls, `abi.source` included (RFC 0006). Empty when the body calls
    /// only `abi.source`.
    pub calls: Vec<u64>,
}

/// RFC 0006: a constructor in creation code. Its arguments are appended to the creation bytecode, one word
/// each; creation reverts unless exactly those words follow the code, each canonical, and no value is sent.
#[derive(Debug, Clone)]
pub struct Creation {
    /// The constructor's argument types, one appended word each.
    pub params: Vec<AbiType>,
    /// Statements that see the arguments as `a_0`, `a_1`, ... and fall through; creation then returns the
    /// runtime. A revert aborts creation.
    pub body: Vec<String>,
    /// Item IDs of the functions the body calls.
    pub calls: Vec<u64>,
}

impl Entry {
    /// The pure entry for `abi`: call the backing function and return its one-word result.
    fn pure(f: &Function, abi: &AbiFunction) -> Entry {
        let args: Vec<String> = (0..abi.params.len()).map(|i| format!("a_{i}")).collect();
        let body = vec![format!("mstore(0, {}({}))", function_name(f), args.join(", ")), "return(0, 32)".to_owned()];
        Entry { abi: abi.clone(), body, calls: vec![] }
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
    assemble_contract(export, entries, None, &[])
}

/// `assemble`, with a constructor in creation code (RFC 0006) and helper functions declared in both code
/// blocks. Without either, the output is exactly `assemble`'s.
pub fn assemble_contract(
    export: &Export,
    entries: &[Entry],
    creation: Option<&Creation>,
    helpers: &[&str],
) -> Result<String> {
    assemble_contract_with_helpers(export, entries, creation, helpers, helpers)
}

/// `assemble_contract`, with separate helper lists for the runtime and creation code blocks so neither emits
/// helpers that only the other calls.
pub fn assemble_contract_with_helpers(
    export: &Export,
    entries: &[Entry],
    creation: Option<&Creation>,
    runtime_helpers: &[&str],
    creation_helpers: &[&str],
) -> Result<String> {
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
    line(0, &format!("if callvalue() {REVERT}"));
    line(0, "switch shr(224, calldataload(0))");
    for e in entries {
        line(0, &format!("case {} {{", e.abi.selector_hex()));
        for s in dispatch(&e.abi).iter().chain(&e.body) {
            line(1, s);
        }
        line(0, "}");
    }
    line(0, &format!("default {REVERT}"));
    let called = |f: &Function| entries.iter().any(|e| e.abi.source == Some(f.item_id) || e.calls.contains(&f.item_id));
    for s in functions(export, called, runtime_helpers) {
        line(0, &s);
    }

    let object = object_name(&export.crate_name);
    let creation_code = match creation {
        None => INSTALL_RUNTIME.iter().map(|s| format!("        {s}\n")).collect(),
        Some(c) => constructor(export, c, creation_helpers),
    };
    Ok(format!(
        "// Generated by barchan {} from {}. Do not edit.\n\
         object \"{object}\" {{\n    code {{\n{creation_code}    }}\n    object \"Runtime\" {{\n        code {{\n{runtime}        }}\n    }}\n}}\n",
        env!("CARGO_PKG_VERSION"),
        export.target,
    ))
}

/// The creation code with a constructor: reject value and any but the exact argument words, decode them as
/// the dispatcher does, run the body, then install the runtime. The arguments follow the whole object, whose
/// last part is the runtime.
fn constructor(export: &Export, c: &Creation, helpers: &[&str]) -> String {
    let mut out = String::new();
    let mut line = |s: &str| writeln!(out, "        {s}").unwrap();
    let args = 32 * c.params.len();
    line(&format!("if callvalue() {REVERT}"));
    line(&format!(
        "if iszero(eq(codesize(), add(add(dataoffset(\"Runtime\"), datasize(\"Runtime\")), {args}))) {REVERT}"
    ));
    if args > 0 {
        line(&format!("codecopy(0, sub(codesize(), {args}), {args})"));
    }
    for (i, ty) in c.params.iter().enumerate() {
        let arg = format!("a_{i}");
        line(&format!("let {arg} := mload({})", 32 * i));
        if let Some(invalid) = ty.invalid_encoding(&arg) {
            line(&format!("if {invalid} {REVERT}"));
        }
    }
    for s in c.body.iter().map(String::as_str).chain(INSTALL_RUNTIME) {
        line(s);
    }
    for s in functions(export, |f| c.calls.contains(&f.item_id), helpers) {
        line(&s);
    }
    out
}

/// The creation code's last statements: copy the runtime to memory and return it.
const INSTALL_RUNTIME: [&str; 2] =
    ["datacopy(0, dataoffset(\"Runtime\"), datasize(\"Runtime\"))", "return(0, datasize(\"Runtime\"))"];

/// The Yul functions one code block declares: the exported functions it calls, directly or through other
/// functions' calls (RFC 0017), in export order, then the helpers, each after a blank line.
pub(crate) fn functions(export: &Export, called: impl Fn(&Function) -> bool, helpers: &[&str]) -> Vec<String> {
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
        out.extend(body::function(f, &export.functions));
    }
    for h in helpers {
        out.push(String::new());
        out.extend(h.lines().map(str::to_owned));
    }
    out
}

/// The start of one `case`: check the calldata length and decode each argument into `a_<i>`.
fn dispatch(entry: &AbiFunction) -> Vec<String> {
    let mut out = vec![format!("if iszero(eq(calldatasize(), {})) {REVERT}", entry.calldata_len())];
    for (i, ty) in entry.params.iter().enumerate() {
        let arg = format!("a_{i}");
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

/// The Yul object name for a crate: `counter` becomes `Counter`, `add_two` becomes `AddTwo`.
pub fn object_name(crate_name: &str) -> String {
    let name: String = crate_name
        .split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|s| !s.is_empty())
        .map(|s| s[..1].to_ascii_uppercase() + &s[1..])
        .collect();
    if name.is_empty() || name.starts_with(|c: char| c.is_ascii_digit()) { format!("C{name}") } else { name }
}
