//! Runs the call matrix (RFC 0001) against a published artifact directory, for every exported function.

use std::fs;
use std::path::Path;

use anyhow::{Context, Result, bail};

use crate::artifacts;
use crate::codegen::abi::{Abi, AbiFunction, word};
use crate::mir::export::{self, Export};
use crate::mir::interp::interpret;
use crate::mir::ir::Function;
use crate::mir::validate::validate;
use crate::oracle::Oracle;
use crate::tools::anvil::{Node, Outcome};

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

/// `oracle` must list exactly the exported functions. `host`, if given, holds what Rattle's interpreter
/// returned for each function (in export order) on the inputs `0..host[i].len()`, its guard's domain; inputs
/// past it were never given to the Rattle function, and must revert on the chain.
pub fn run(dir: &Path, anvil: &Path, oracle: &Oracle, host: Option<&[Vec<u128>]>) -> Result<Report> {
    artifacts::read_verified(dir)?;
    let export = published_export(dir)?;
    let abi = Abi::of(&export)?;
    for f in &export.functions {
        if !oracle.lists(f.name()) {
            bail!("the oracle does not list {}", f.qualified_name());
        }
    }
    if let Some(extra) = oracle.names().find(|n| abi.function(n).is_none()) {
        bail!("the oracle lists `{extra}`, which the contract does not export");
    }
    if host.is_some_and(|h| h.len() != export.functions.len()) {
        bail!("the host run covers a different number of functions than the export");
    }
    let creation = read_hex(&dir.join("creation.hex"))?;
    let runtime = read_hex(&dir.join("runtime.hex"))?;

    let node = Node::start(anvil)?;
    let (address, installed) = node.deploy(&creation)?;
    let mut report = Report { passed: vec![], failed: vec![] };
    report.check("deployment installs the expected runtime".into(), installed == runtime, || {
        format!("got 0x{}", hex::encode(&installed))
    });
    if installed != runtime {
        return Ok(report);
    }

    for (i, (f, entry)) in export.functions.iter().zip(&abi.functions).enumerate() {
        let host = host.map(|h| h[i].as_slice());
        function_matrix(&node, &address, f, entry, oracle, host, &mut report)?;
    }

    // Calls that match no entry.
    let selectors: Vec<[u8; 4]> = abi.functions.iter().map(AbiFunction::selector).collect();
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
