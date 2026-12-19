//! Runs a published artifact directory on a disposable Anvil node: the pure call matrix (RFC 0001) for every
//! exported function, or a wrapper's matrix (`storage`, RFC 0002).

mod storage;

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use anyhow::{Context, Result, bail};
use serde_json::Value;

use crate::artifacts;
use crate::codegen;
use crate::codegen::abi::{Abi, AbiFunction, word};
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
    let config = dir.join(wrapper::FILE);
    let wrapper = if manifest["schema"] == artifacts::SCHEMA_WRAPPED {
        verify_wrapped(dir, &manifest, &export)?
    } else {
        if config.exists() || manifest["outputs"].get(wrapper::FILE).is_some() {
            bail!("{} has {} but schema {}", dir.display(), wrapper::FILE, manifest["schema"]);
        }
        None
    };
    let (abi, _) = codegen::contract(&export, wrapper.as_ref())?;
    Ok(Published {
        export,
        wrapper,
        abi,
        creation: read_hex(&dir.join("creation.hex"))?,
        runtime: read_hex(&dir.join("runtime.hex"))?,
    })
}

fn verify_wrapped(dir: &Path, manifest: &Value, export: &Export) -> Result<Option<Wrapper>> {
    let at = |what: &str| format!("{}: {what}", dir.join("build.json").display());
    let wrapper = match manifest["wrapper"] {
        Value::Null => None,
        _ => {
            let bytes = fs::read(dir.join(wrapper::FILE)).with_context(|| at("the wrapper has no EVM.json"))?;
            let w = Wrapper::parse(&bytes).with_context(|| at("the saved EVM.json is invalid"))?;
            if manifest["wrapper"] != w.json() {
                bail!("{}", at("`wrapper` does not match the saved EVM.json"));
            }
            if manifest["inputs"][wrapper::FILE]["sha256"] != artifacts::sha256_hex(&bytes) {
                bail!("{}", at("the EVM.json input digest does not match the saved file"));
            }
            Some(w)
        }
    };
    let yul_name = format!("{}.yul", export.crate_name);
    let mut expected: BTreeSet<String> =
        [yul_name.as_str(), "abi.json", "creation.hex", "runtime.hex", "mir.txt"].map(str::to_owned).into();
    if wrapper.is_some() {
        expected.insert(wrapper::FILE.to_owned());
    }
    let listed: BTreeSet<String> =
        manifest["outputs"].as_object().into_iter().flatten().map(|(k, _)| k.clone()).collect();
    let mut present = BTreeSet::new();
    for e in fs::read_dir(dir).with_context(|| format!("could not read {}", dir.display()))? {
        let name = e?.file_name().to_string_lossy().into_owned();
        if name != "build.json" {
            present.insert(name);
        }
    }
    if listed != expected || present != expected {
        bail!(
            "{}",
            at(&format!(
                "expected exactly the outputs {expected:?}; build.json lists {listed:?} and the directory holds {present:?}"
            ))
        );
    }
    let (abi, source) = codegen::contract(export, wrapper.as_ref())?;
    if manifest["endpoints"] != artifacts::endpoints(export, &abi) {
        bail!("{}", at("`endpoints` differ from those the wrapper and MIR define"));
    }
    if manifest["mir"]["schema"] != crate::mir::export::SCHEMA {
        bail!("{}", at("`mir.schema` does not match mir.txt"));
    }
    let items: Vec<Value> = manifest["mir"]["items"].as_array().cloned().unwrap_or_default();
    let ids: Vec<(String, String)> =
        export.functions.iter().map(|f| (f.qualified_name(), f.item_id.to_string())).collect();
    let recorded: Vec<(String, String)> = items
        .iter()
        .map(|i| {
            (i["item"].as_str().unwrap_or_default().to_owned(), i["item_id"].as_str().unwrap_or_default().to_owned())
        })
        .collect();
    if recorded != ids {
        bail!("{}", at("`mir.items` differ from mir.txt"));
    }
    if fs::read_to_string(dir.join(&yul_name))? != source {
        bail!("{}", at(&format!("{yul_name} is not what the translator generates from mir.txt and the wrapper")));
    }
    if fs::read(dir.join("abi.json"))? != [serde_json::to_string_pretty(&abi.json())?.as_bytes(), b"\n"].concat() {
        bail!("{}", at("abi.json differs from the endpoints"));
    }
    Ok(wrapper)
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
            for (i, (f, entry)) in export.functions.iter().zip(&p.abi.functions).enumerate() {
                let host = host.map(|h| h[i].as_slice());
                function_matrix(&node, &address, f, entry, oracle, host, &mut report)?;
            }
        }
        Some(Wrapper::StoredCounter(c)) => {
            let host = host.map(|h| h[0].as_slice());
            storage::run(&node, &address, &p, c, oracle, host, &mut report)?;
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
pub(crate) fn deploy(node: &Node, p: &Published, report: &mut Report) -> Result<Option<String>> {
    let (address, installed) = node.deploy(&p.creation)?;
    let ok = installed == p.runtime;
    report
        .check("deployment installs the expected runtime".into(), ok, || format!("got 0x{}", hex::encode(&installed)));
    Ok(ok.then_some(address))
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
    let ([param], [ret]) = (entry.params.as_slice(), entry.outputs.as_slice()) else {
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
        let model = interpret(f, &[x]);
        let independent = oracle.eval(name, result_max, x);
        let rattle = host.map(|h| usize::try_from(x).ok().and_then(|i| h.get(i)).copied());
        if model != independent || rattle.is_some_and(|r| r != model) {
            report.check(format!("models agree on {name}({x})"), false, || {
                format!("translator's interpreter {model:?}, oracle {independent:?}, Rattle {rattle:?}")
            });
            continue;
        }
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
    let mut high = word(1);
    high[0] = 1;
    let good = calldata(word(0));
    let mut malformed: Vec<(&str, Vec<u8>, u64)> = vec![
        ("argument word with a nonzero high byte", calldata(high), 0),
        ("the selector alone", selector.to_vec(), 0),
        ("calldata one byte short", good[..good.len() - 1].to_vec(), 0),
        ("calldata with a trailing byte", [&good[..], &[0u8]].concat(), 0),
        ("a call carrying one wei", good.clone(), 1),
    ];
    if let Some(past) = max.checked_add(1) {
        malformed.insert(0, ("argument word one past the type's maximum", calldata(word(past)), 0));
    }
    for (what, data, value) in malformed {
        let got = node.call(address, &data, value)?;
        report.check(format!("{name}: {what} reverts with empty data"), got == Outcome::Reverted(vec![]), || {
            format!("got {got:?}")
        });
    }
    Ok(())
}
