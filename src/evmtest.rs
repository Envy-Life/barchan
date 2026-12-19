//! Runs the RFC 0001 call matrix against a published artifact directory.

use crate::abi::Abi;
use crate::anvil::{Node, Outcome, word};
use crate::ir::interpret;
use crate::{export, validate};
use anyhow::{Context, Result, bail};
use std::fs;
use std::path::Path;

pub struct Report {
    pub passed: Vec<String>,
    pub failed: Vec<String>,
}

fn read_hex(path: &Path) -> Result<Vec<u8>> {
    let text = fs::read_to_string(path).with_context(|| format!("could not read {}", path.display()))?;
    Ok(hex::decode(text.trim().trim_start_matches("0x"))?)
}

/// `oracle` is an independent model of the function, e.g. `|x| (x < 255).then(|| x + 1)`.
/// `host`, if given, is what Rattle's interpreter returned for the inputs `0..host.len()`, the guard's
/// domain; inputs past it were never given to the Rattle function, and must revert on the chain.
pub fn run(dir: &Path, anvil: &Path, oracle: &dyn Fn(u128) -> Option<u128>, host: Option<&[u128]>) -> Result<Report> {
    let export = export::parse(&fs::read_to_string(dir.join("mir.txt"))?)?;
    let f = &export.function;
    validate::validate(f)?;
    let abi = Abi::of(f);
    if abi.params.len() != 1 {
        bail!("the call matrix needs exactly one parameter");
    }
    let creation = read_hex(&dir.join("creation.hex"))?;
    let runtime = read_hex(&dir.join("runtime.hex"))?;

    let node = Node::start(anvil)?;
    let (address, installed) = node.deploy(&creation)?;
    let mut report = Report { passed: vec![], failed: vec![] };
    let mut check = |name: String, ok: bool, detail: String| {
        if ok { report.passed.push(name) } else { report.failed.push(format!("{name}: {detail}")) }
    };
    check("deployment installs the expected runtime".into(), installed == runtime, format!("got 0x{}", hex::encode(&installed)));
    if installed != runtime {
        return Ok(report);
    }

    let selector = abi.selector();
    let calldata = |arg: [u8; 32]| [&selector[..], &arg[..]].concat();
    let max = abi.params[0].1.max_unsigned();

    // Every valid argument: our MIR interpreter, Rattle's interpreter and the independent oracle must agree
    // with each other and with the chain.
    let (mut ok_returns, mut ok_reverts) = (0, 0);
    for x in 0..=max {
        let model = interpret(f, &[x]);
        let independent = oracle(x);
        let rattle = host.map(|h| h.get(x as usize).copied());
        if model != independent || rattle.is_some_and(|r| r != model) {
            check(
                format!("models agree on {x}"),
                false,
                format!("translator's interpreter {model:?}, oracle {independent:?}, Rattle {rattle:?}"),
            );
            continue;
        }
        let got = node.call(&address, &calldata(word(x)), 0)?;
        let want = match model {
            Some(y) => Outcome::Returned(word(y).to_vec()),
            None => Outcome::Reverted(vec![]),
        };
        if got == want {
            if model.is_some() { ok_returns += 1 } else { ok_reverts += 1 }
        } else {
            check(format!("{}({x})", abi.name), false, format!("expected {want:?}, got {got:?}"));
        }
    }
    let agree = if host.is_some() { "Rattle's interpreter and the oracle" } else { "the oracle (no Rattle run)" };
    check(format!("{ok_returns} in-domain inputs return the value of {agree}"), true, String::new());
    check(format!("{ok_reverts} valid but out-of-domain inputs revert with empty data"), true, String::new());

    // A repeated call sees no state from the first.
    if let Some(y) = oracle(41.min(max)) {
        let a = node.call(&address, &calldata(word(41.min(max))), 0)?;
        let b = node.call(&address, &calldata(word(41.min(max))), 0)?;
        let want = Outcome::Returned(word(y).to_vec());
        check("a repeated call returns the same value".into(), a == want && b == want, format!("{a:?} then {b:?}"));
    }

    // Calls outside the calling convention.
    let mut high = word(1);
    high[0] = 1;
    let good = calldata(word(0));
    let mut wrong_selector = good.clone();
    wrong_selector[0] ^= 0xff;
    let malformed: Vec<(&str, Vec<u8>, u64)> = vec![
        ("argument word one past the type's maximum", calldata(word(max + 1)), 0),
        ("argument word with a nonzero high byte", calldata(high), 0),
        ("wrong selector", wrong_selector, 0),
        ("empty calldata", vec![], 0),
        ("calldata one byte short", good[..good.len() - 1].to_vec(), 0),
        ("calldata with a trailing byte", [&good[..], &[0u8]].concat(), 0),
        ("a call carrying one wei", good.clone(), 1),
    ];
    for (name, data, value) in malformed {
        let got = node.call(&address, &data, value)?;
        check(format!("{name} reverts with empty data"), got == Outcome::Reverted(vec![]), format!("got {got:?}"));
    }
    Ok(report)
}
