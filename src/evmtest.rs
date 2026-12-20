//! Runs a published artifact directory on a disposable Anvil node: the pure call matrix (RFC 0001) for every
//! exported function, or a wrapper's matrix (`storage`, RFC 0002; `caller`, RFC 0003).

mod caller;
mod storage;

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};

use crate::artifacts;
use crate::codegen;
use crate::codegen::abi::{Abi, AbiFunction, AbiType, word};
use crate::mir::export::{self, Export};
use crate::mir::interp::interpret;
use crate::mir::ir::Function;
use crate::mir::validate::validate;
use crate::oracle::Oracle;
use crate::tools::anvil::{Node, Outcome};
use crate::wrapper::{self, Wrapper};

/// Parameter types at most this wide are tested on every value.
const EXHAUSTIVE_BITS: u16 = 16;

pub struct Report {
    pub passed: Vec<String>,
    pub failed: Vec<String>,
}

impl Report {
    fn check(&mut self, name: String, ok: bool, detail: impl FnOnce() -> String) {
        if ok { self.passed.push(name) } else { self.failed.push(format!("{name}: {}", detail())) }
    }

    /// Passes `name` when `ok` holds and no failure was recorded since `start` (a `failed.len()`). The
    /// individual failures are already listed.
    fn since(&mut self, start: usize, name: String, ok: bool) {
        let clean = self.failed.len() == start;
        self.check(name, clean && ok, || "see the failures above".to_owned());
    }
}

fn read_hex(path: &Path) -> Result<Vec<u8>> {
    let text = fs::read_to_string(path).with_context(|| format!("could not read {}", path.display()))?;
    Ok(hex::decode(text.trim().trim_start_matches("0x"))?)
}

/// Reads and checks the export published with the artifacts.
pub fn published_export(dir: &Path) -> Result<Export> {
    let path = dir.join("mir.txt");
    let export =
        export::parse(&fs::read_to_string(&path).with_context(|| format!("could not read {}", path.display()))?)
            .with_context(|| format!("could not decode {}", path.display()))?;
    for f in &export.functions {
        validate(f)?;
    }
    Ok(export)
}

/// A verified artifact directory: its decoded export, wrapper and ABI, and the bytecode to deploy.
pub struct Published {
    pub export: Export,
    pub wrapper: Option<Wrapper>,
    pub abi: Abi,
    pub creation: Vec<u8>,
    pub runtime: Vec<u8>,
}

/// Reads `dir` and checks that it is one complete build. Beyond the digests, a schema 3 directory must hold
/// exactly the expected files, and its configuration, endpoints, Yul and ABI must be what the translator
/// derives from its `mir.txt` and `EVM.json`. Nothing here starts a node.
pub fn published(dir: &Path) -> Result<Published> {
    let manifest = artifacts::read_verified(dir)?;
    let export = published_export(dir)?;
    let wrapper = read_wrapper(dir, &manifest)?;
    let (abi, source) = codegen::contract(&export, wrapper.as_ref())?;
    if manifest["schema"] == artifacts::SCHEMA_3 {
        check_derived(dir, &manifest, &export, &abi, &source, wrapper.is_some())?;
    }
    // The labels must describe mir.txt: a relabelled manifest would have skipped the checks above.
    let at = dir.join("build.json");
    let schema = artifacts::manifest_schema(&export, wrapper.is_some());
    ensure!(
        manifest["schema"] == schema,
        "{}: schema {} does not match mir.txt (MIR schema {}), which needs {schema}",
        at.display(),
        manifest["schema"],
        export.schema
    );
    ensure!(
        manifest["rattle"]["adapter_version"] == export.adapter_version.as_str(),
        "{}: `rattle.adapter_version` does not match mir.txt",
        at.display()
    );
    Ok(Published {
        export,
        wrapper,
        abi,
        creation: read_hex(&dir.join("creation.hex"))?,
        runtime: read_hex(&dir.join("runtime.hex"))?,
    })
}

/// The wrapper `dir` was built with: none under schema 2, which must not hold an `EVM.json`, else the saved
/// file, which must match the recorded `wrapper` and input digest.
fn read_wrapper(dir: &Path, manifest: &Value) -> Result<Option<Wrapper>> {
    let build_json = dir.join("build.json");
    let config = dir.join(wrapper::FILE);
    if manifest["schema"] != artifacts::SCHEMA_3 {
        let has_config = wrapper::present(dir)? || manifest["outputs"].get(wrapper::FILE).is_some();
        ensure!(!has_config, "{} has {} but schema {}", dir.display(), wrapper::FILE, manifest["schema"]);
        return Ok(None);
    }
    if manifest["wrapper"].is_null() {
        return Ok(None);
    }
    let at = build_json.display();
    let bytes = fs::read(&config).with_context(|| format!("{at}: the wrapper has no EVM.json"))?;
    let w = Wrapper::parse(&bytes).with_context(|| format!("{at}: the saved EVM.json is invalid"))?;
    ensure!(manifest["wrapper"] == w.json(), "{at}: `wrapper` does not match the saved EVM.json");
    ensure!(
        manifest["inputs"][wrapper::FILE]["sha256"] == artifacts::sha256_hex(&bytes),
        "{at}: the EVM.json input digest does not match the saved file"
    );
    Ok(Some(w))
}

/// Checks a schema 3 directory against what the translator derives from its `mir.txt` and wrapper: exactly
/// the expected files, the recorded endpoints and MIR items, and the saved Yul and ABI.
fn check_derived(dir: &Path, manifest: &Value, export: &Export, abi: &Abi, yul: &str, wrapped: bool) -> Result<()> {
    let build_json = dir.join("build.json");
    let at = build_json.display();
    let expected: BTreeSet<String> = artifacts::output_names(&export.crate_name, wrapped).into_iter().collect();
    let listed: BTreeSet<String> =
        manifest["outputs"].as_object().into_iter().flatten().map(|(k, _)| k.clone()).collect();
    let mut present = BTreeSet::new();
    for e in fs::read_dir(dir).with_context(|| format!("could not read {}", dir.display()))? {
        let name = e?.file_name().to_string_lossy().into_owned();
        if name != "build.json" {
            present.insert(name);
        }
    }
    ensure!(
        listed == expected && present == expected,
        "{at}: expected exactly the outputs {expected:?}; build.json lists {listed:?} and the directory holds {present:?}"
    );
    ensure!(
        manifest["endpoints"] == artifacts::endpoints(export, abi),
        "{at}: `endpoints` differ from those the wrapper and MIR define"
    );
    ensure!(
        manifest["mir"] == json!({ "schema": export.schema, "items": artifacts::source_items(export) }),
        "{at}: `mir` does not describe mir.txt"
    );
    let yul_name = format!("{}.yul", export.crate_name);
    ensure!(
        fs::read_to_string(dir.join(&yul_name))? == yul,
        "{at}: {yul_name} is not what the translator generates from mir.txt and the wrapper"
    );
    ensure!(
        fs::read(dir.join("abi.json"))? == artifacts::pretty(&abi.json()),
        "{at}: abi.json differs from the endpoints"
    );
    Ok(())
}

/// `oracle` must list exactly the exported functions, by their source names. `host`, if given, holds what
/// Rattle's interpreter returned for each function (in export order) on the inputs `0..host[i].len()`, its
/// guard's domain; inputs past it were never given to the Rattle function, and must revert on the chain.
pub fn run(dir: &Path, anvil: &Path, oracle: &Oracle, host: Option<&[Vec<u128>]>) -> Result<Report> {
    let p = published(dir)?;
    let export = &p.export;
    for f in &export.functions {
        if !oracle.lists(f.name()) {
            bail!("the oracle does not list {}", f.qualified_name());
        }
    }
    if let Some(extra) = oracle.names().find(|n| !export.functions.iter().any(|f| f.name() == *n)) {
        bail!("the oracle lists `{extra}`, which the crate does not export");
    }
    if host.is_some_and(|h| h.len() != export.functions.len()) {
        bail!("the host run covers a different number of functions than the export");
    }

    let node = Node::start(anvil)?;
    let mut report = Report { passed: vec![], failed: vec![] };
    let Some(address) = deploy(&node, &p, &mut report)? else { return Ok(report) };

    match &p.wrapper {
        None => {
            for entry in &p.abi.functions {
                let i = export.functions.iter().position(|f| Some(f.item_id) == entry.source);
                let i = i.expect("a pure endpoint has its function");
                let (f, host) = (&export.functions[i], host.map(|h| h[i].as_slice()));
                function_matrix(&node, &address, f, entry, oracle, host, &mut report)?;
            }
        }
        Some(Wrapper::StoredCounter(c)) => {
            let host = host.map(|h| h[0].as_slice());
            storage::run(&node, &address, &p, c, oracle, host, &mut report)?;
        }
        Some(Wrapper::Caller(c)) => {
            let host = host.map(|h| h[0].as_slice());
            caller::run(&node, &address, &p, c, oracle, host, &mut report)?;
        }
    }

    // Calls that match no entry.
    let selectors: Vec<[u8; 4]> = p.abi.functions.iter().map(AbiFunction::selector).collect();
    let unknown = (0u32..).map(u32::to_be_bytes).find(|s| !selectors.contains(s)).expect("a free selector");
    let unknown_call = [&unknown[..], &[0u8; 32]].concat();
    for (name, data) in
        [("an unknown selector", unknown_call), ("empty calldata", vec![]), ("three bytes of calldata", vec![0xff; 3])]
    {
        let got = node.call(&address, &data, 0)?;
        report.check(format!("{name} reverts with empty data"), got == Outcome::Reverted(vec![]), || {
            format!("got {got:?}")
        });
    }
    Ok(report)
}

/// Deploys the creation code and checks the installed runtime before any other transaction. Returns the
/// address, or `None` after recording a mismatch.
fn deploy(node: &Node, p: &Published, report: &mut Report) -> Result<Option<String>> {
    let (address, installed) = node.deploy(&p.creation)?;
    let ok = installed == p.runtime;
    report
        .check("deployment installs the expected runtime".into(), ok, || format!("got 0x{}", hex::encode(&installed)));
    Ok(ok.then_some(address))
}

/// What `f` must return for `x`, or `None` where it must revert. The translator's interpreter, the independent
/// oracle (looked up by `f`'s source name, with results up to `result_max`) and, if given, Rattle's host run must
/// all agree; otherwise the error describes each model's answer. `host` covers the inputs `0..host.len()`.
fn expected(
    f: &Function,
    oracle: &Oracle,
    result_max: u128,
    host: Option<&[u128]>,
    x: u128,
) -> Result<Option<u128>, String> {
    let model = interpret(f, &[x]);
    let independent = oracle.eval(f.name(), result_max, x);
    let rattle = host.map(|h| usize::try_from(x).ok().and_then(|i| h.get(i)).copied());
    if model != independent || rattle.is_some_and(|r| r != model) {
        return Err(format!("translator's interpreter {model:?}, oracle {independent:?}, Rattle {rattle:?}"));
    }
    Ok(model)
}

/// The inputs to sweep: every value of a narrow type, else the boundaries.
fn inputs(max: u128, bits: u16) -> Vec<u128> {
    if bits <= EXHAUSTIVE_BITS { (0..=max).collect() } else { vec![0, 1, 41, max / 2, max - 1, max] }
}

fn function_matrix(
    node: &Node,
    address: &str,
    f: &Function,
    entry: &AbiFunction,
    oracle: &Oracle,
    host: Option<&[u128]>,
    report: &mut Report,
) -> Result<()> {
    let ([param], [AbiType::Int(ret)]) = (entry.params.as_slice(), entry.outputs.as_slice()) else {
        bail!("{}: the call matrix needs exactly one parameter and one result", f.qualified_name())
    };
    let name = &entry.name;
    let selector = entry.selector();
    let calldata = |arg: [u8; 32]| [&selector[..], &arg[..]].concat();
    let max = param.max_unsigned();
    let result_max = ret.max_unsigned();

    // Every valid argument: the translator's interpreter, Rattle's interpreter and the independent oracle
    // must agree with each other and with the chain.
    let (mut returns, mut reverts) = (0usize, 0usize);
    for x in inputs(max, param.bits) {
        let model = match expected(f, oracle, result_max, host, x) {
            Ok(model) => model,
            Err(detail) => {
                report.check(format!("models agree on {name}({x})"), false, || detail);
                continue;
            }
        };
        let got = node.call(address, &calldata(word(x)), 0)?;
        let want = match model {
            Some(y) => Outcome::Returned(word(y).to_vec()),
            None => Outcome::Reverted(vec![]),
        };
        if got == want {
            if model.is_some() { returns += 1 } else { reverts += 1 }
        } else {
            report.check(format!("{name}({x})"), false, || format!("expected {want:?}, got {got:?}"));
        }
    }
    let agree = if host.is_some() { "Rattle's interpreter and the oracle" } else { "the oracle (no Rattle run)" };
    report.check(format!("{name}: {returns} in-domain inputs return the value of {agree}"), returns > 0, || {
        "no input returned".to_owned()
    });
    report.passed.push(format!("{name}: {reverts} valid but out-of-domain inputs revert with empty data"));

    // A repeated call sees no state from the first.
    let x = 41.min(max);
    if let Some(y) = oracle.eval(name, result_max, x) {
        let a = node.call(address, &calldata(word(x)), 0)?;
        let b = node.call(address, &calldata(word(x)), 0)?;
        let want = Outcome::Returned(word(y).to_vec());
        report.check(format!("{name}: a repeated call returns the same value"), a == want && b == want, || {
            format!("{a:?} then {b:?}")
        });
    }

    // Calls outside the calling convention.
    for m in malformed(entry, 0) {
        let got = node.call(address, &m.data, m.value)?;
        report.check(format!("{} reverts with empty data", m.what), got == Outcome::Reverted(vec![]), || {
            format!("got {got:?}")
        });
    }
    Ok(())
}

/// A call to one endpoint outside the calling convention. It must revert with empty data and change nothing.
pub(super) struct Malformed {
    /// The endpoint's name and what is wrong with the call.
    pub what: String,
    pub data: Vec<u8>,
    /// The call value in wei.
    pub value: u64,
}

/// The malformed calls that every matrix sends to `entry`, derived from its ABI: a call carrying one wei, one
/// byte short and one with a trailing byte, and for an entry with parameters, the selector alone, a first
/// argument word with a nonzero high byte and one just past its type's maximum. Every argument word of the
/// well-formed call they start from is `arg`. Each matrix sends them with its own call and adds its own cases.
pub(super) fn malformed(entry: &AbiFunction, arg: u128) -> Vec<Malformed> {
    let selector = entry.selector();
    let with_first = |first: [u8; 32]| {
        let rest = entry.params.iter().skip(1).flat_map(|_| word(arg));
        selector.iter().copied().chain(first).chain(rest).collect::<Vec<u8>>()
    };
    let good = if entry.params.is_empty() { selector.to_vec() } else { with_first(word(arg)) };
    let case =
        |what: &str, data: Vec<u8>, value: u64| Malformed { what: format!("{}: {what}", entry.name), data, value };
    let mut out = vec![];
    if let Some(first) = entry.params.first() {
        if let Some(past) = first.max_unsigned().checked_add(1) {
            out.push(case("argument word one past the type's maximum", with_first(word(past)), 0));
        }
        let mut high = word(1);
        high[0] = 1;
        out.push(case("argument word with a nonzero high byte", with_first(high), 0));
        out.push(case("the selector alone", selector.to_vec(), 0));
    }
    out.push(case("calldata one byte short", good[..good.len() - 1].to_vec(), 0));
    out.push(case("calldata with a trailing byte", [&good[..], &[0u8]].concat(), 0));
    out.push(case("a call carrying one wei", good, 1));
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::ir::IntTy;

    #[test]
    fn expected_needs_every_model_to_agree() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/real-counter.txt");
        let export = export::parse(&fs::read_to_string(path).unwrap()).unwrap();
        let f = &export.functions[0];
        let max = IntTy::U8.max_unsigned();
        let add = |k: u32| Oracle::parse(&format!("increment add {k}")).unwrap();
        let host: Vec<u128> = (1..=255).collect();
        assert_eq!(expected(f, &add(1), max, None, 41), Ok(Some(42)));
        assert_eq!(expected(f, &add(1), max, Some(&host), 41), Ok(Some(42)));
        assert_eq!(expected(f, &add(1), max, Some(&host), 255), Ok(None), "past the host run, all revert");
        let err = expected(f, &add(2), max, None, 41).unwrap_err();
        assert!(err.contains("interpreter Some(42), oracle Some(43)"), "{err}");
        let mut wrong = host.clone();
        wrong[41] = 7;
        let err = expected(f, &add(1), max, Some(&wrong), 41).unwrap_err();
        assert!(err.contains("Rattle Some(Some(7))"), "{err}");
    }

    #[test]
    fn malformed_calls_follow_the_abi() {
        use crate::codegen::abi::Mutability;
        let endpoint = |params: Vec<IntTy>| AbiFunction {
            name: "f".into(),
            params,
            outputs: vec![],
            mutability: Mutability::Nonpayable,
            source: None,
        };
        let step = endpoint(vec![IntTy::U8]);
        let s = step.selector();
        let call = |w: [u8; 32]| [&s[..], &w[..]].concat();
        let mut high = word(1);
        high[0] = 1;
        let got: Vec<(String, Vec<u8>, u64)> =
            malformed(&step, 41).into_iter().map(|m| (m.what, m.data, m.value)).collect();
        let good = call(word(41));
        let want = [
            ("f: argument word one past the type's maximum", call(word(256)), 0),
            ("f: argument word with a nonzero high byte", call(high), 0),
            ("f: the selector alone", s.to_vec(), 0),
            ("f: calldata one byte short", good[..35].to_vec(), 0),
            ("f: calldata with a trailing byte", [&good[..], &[0]].concat(), 0),
            ("f: a call carrying one wei", good.clone(), 1),
        ]
        .map(|(w, d, v)| (w.to_owned(), d, v));
        assert_eq!(got, want);
        let get = endpoint(vec![]);
        let s = get.selector();
        let got: Vec<(Vec<u8>, u64)> = malformed(&get, 0).into_iter().map(|m| (m.data, m.value)).collect();
        assert_eq!(got, [(s[..3].to_vec(), 0), ([&s[..], &[0]].concat(), 0), (s.to_vec(), 1)]);
    }
}
