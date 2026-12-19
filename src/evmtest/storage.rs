//! RFC 0002's matrix for a stored counter, on mined transactions.
//!
//! An independent integer model, driven by the example's `ORACLE`, predicts every getter result, receipt
//! status and stored word. Each mined transaction is checked against the model three ways: its receipt, its
//! opcode trace (which SSTOREs ran, even if reverted) and the raw slot. `eth_call` at the same pre-state
//! checks return and revert data. Only successful steps are compared with the Rattle host table.

use anyhow::Result;

use super::{Published, Report, deploy};
use crate::codegen::abi::{AbiFunction, Mutability, word};
use crate::mir::ir::IntTy;
use crate::oracle::Oracle;
use crate::tools::anvil::{Node, Outcome, Store};
use crate::wrapper::StoredCounter;

/// The largest valid stored value.
const MAX: u128 = u8::MAX as u128;

/// One deployment of the contract and the model of its slot.
struct Counter<'a> {
    node: &'a Node,
    address: String,
    config: &'a StoredCounter,
    oracle: &'a Oracle,
    host: Option<&'a [u128]>,
    get: Vec<u8>,
    increment: Vec<u8>,
    /// What the slot must hold.
    model: [u8; 32],
}

/// The stored value of a word, if it is in range.
fn value(w: &[u8; 32]) -> Option<u128> {
    w[..16]
        .iter()
        .all(|b| *b == 0)
        .then(|| u128::from_be_bytes(w[16..].try_into().expect("16 bytes")))
        .filter(|v| *v <= MAX)
}

fn show(w: &[u8; 32]) -> String {
    match value(w) {
        Some(v) => v.to_string(),
        None => format!("0x{}", hex::encode(w)),
    }
}

fn show_stores(stores: &[Store]) -> String {
    let each: Vec<String> = stores.iter().map(|s| format!("slot {} := {}", show(&s.slot), show(&s.value))).collect();
    format!("[{}]", each.join(", "))
}

impl Counter<'_> {
    /// The model's next value from `w`, or `None` where `increment()` must revert.
    fn next(&self, w: &[u8; 32]) -> Option<u128> {
        self.oracle.eval(&self.config.step, MAX, value(w)?)
    }

    fn fail(&self, report: &mut Report, what: String) {
        report.failed.push(format!("{} at {}: {what}", self.address, show(&self.model)));
    }

    /// The raw slot and the getter agree with the model.
    fn observe(&self, report: &mut Report) -> Result<()> {
        let raw = self.node.storage_at(&self.address, self.config.slot)?;
        if raw != self.model {
            self.fail(report, format!("the slot holds {}", show(&raw)));
        }
        let got = self.node.call(&self.address, &self.get, 0)?;
        let want = match value(&self.model) {
            Some(v) => Outcome::Returned(word(v).to_vec()),
            None => Outcome::Reverted(vec![]),
        };
        if got != want {
            self.fail(report, format!("get() returned {got:?}, expected {want:?}"));
        }
        Ok(())
    }

    /// Mines `data`; it must succeed exactly when `ok`, and run exactly the SSTOREs in `stores`.
    fn mine(
        &self,
        what: &str,
        data: &[u8],
        value_wei: u64,
        ok: bool,
        stores: &[Store],
        report: &mut Report,
    ) -> Result<()> {
        let mined = self.node.transact(&self.address, data, value_wei)?;
        if mined.success != ok {
            self.fail(report, format!("mined {what} has status {}, expected {}", mined.success, ok));
        }
        let trace = self.node.trace(&mined.hash)?;
        if trace.stores != stores {
            let (got, want) = (show_stores(&trace.stores), show_stores(stores));
            self.fail(report, format!("mined {what} ran SSTOREs {got}, expected {want}"));
        }
        Ok(())
    }

    /// Mines `get()`, which must write nothing.
    fn mine_get(&self, report: &mut Report) -> Result<()> {
        self.mine("get()", &self.get.clone(), 0, value(&self.model).is_some(), &[], report)?;
        self.observe(report)
    }

    /// Simulates, then mines `increment()`. Returns whether it succeeded in the model.
    fn increment(&mut self, report: &mut Report) -> Result<bool> {
        let next = self.next(&self.model);
        let simulated = self.node.call(&self.address, &self.increment, 0)?;
        let want = if next.is_some() { Outcome::Returned(vec![]) } else { Outcome::Reverted(vec![]) };
        if simulated != want {
            self.fail(report, format!("simulated increment() gave {simulated:?}, expected {want:?}"));
        }
        // A simulated call alone changes nothing.
        self.observe(report)?;
        let stores =
            next.map(|y| vec![Store { slot: word(self.config.slot.into()), value: word(y) }]).unwrap_or_default();
        self.mine("increment()", &self.increment.clone(), 0, next.is_some(), &stores, report)?;
        if let (Some(y), Some(x), Some(host)) = (next, value(&self.model), self.host) {
            let rattle = usize::try_from(x).ok().and_then(|i| host.get(i)).copied();
            if rattle != Some(y) {
                self.fail(
                    report,
                    format!("Rattle's interpreter gives {rattle:?} for {}({x}), the model {y}", self.config.step),
                );
            }
        }
        if let Some(y) = next {
            self.model = word(y);
        }
        self.observe(report)?;
        Ok(next.is_some())
    }

    /// Calls outside the interface: each reverts with empty data, simulated and mined, and writes nothing.
    fn malformed(&self, report: &mut Report) -> Result<()> {
        let legacy = AbiFunction {
            name: "increment".into(),
            params: vec![IntTy { signed: false, bits: 8 }],
            outputs: vec![],
            mutability: Mutability::Nonpayable,
            source: None,
        };
        let cases: [(&str, Vec<u8>, u64); 9] = [
            ("empty calldata", vec![], 0),
            ("a three-byte selector", self.increment[..3].to_vec(), 0),
            ("an unknown selector", vec![0, 0, 0, 0], 0),
            ("the legacy increment(uint8)", [&legacy.selector()[..], &word(1)[..]].concat(), 0),
            ("increment() with a trailing byte", [&self.increment[..], &[0]].concat(), 0),
            ("get() with a trailing byte", [&self.get[..], &[0]].concat(), 0),
            ("increment() carrying one wei", self.increment.clone(), 1),
            ("get() carrying one wei", self.get.clone(), 1),
            ("increment() with a zero argument word", [&self.increment[..], &[0; 32]].concat(), 0),
        ];
        for (what, data, value_wei) in cases {
            let got = self.node.call(&self.address, &data, value_wei)?;
            if got != Outcome::Reverted(vec![]) {
                self.fail(report, format!("{what} gave {got:?}, expected an empty revert"));
            }
            self.mine(what, &data, value_wei, false, &[], report)?;
            self.observe(report)?;
        }
        Ok(())
    }
}

pub(super) fn run(
    node: &Node,
    address: &str,
    p: &Published,
    config: &StoredCounter,
    oracle: &Oracle,
    host: Option<&[u128]>,
    report: &mut Report,
) -> Result<()> {
    let calldata =
        |name: &str| p.abi.function(name).expect("a stored counter has get and increment").selector().to_vec();
    let counter = |address: String| Counter {
        node,
        address,
        config,
        oracle,
        host,
        get: calldata("get"),
        increment: calldata("increment"),
        model: [0; 32],
    };
    let step = &config.step;
    // The independent model's final value: the last one reached from zero.
    let mut last = 0;
    while let Some(y) = oracle.eval(step, MAX, last) {
        last = y;
    }

    // The persistence run: from deployment to the last value, then two rejected steps.
    let failed = report.failed.len();
    let mut first = counter(address.to_owned());
    first.observe(report)?;
    first.mine_get(report)?;
    let (mut steps, mut observed_twice, mut malformed) = (0, false, false);
    while first.increment(report)? {
        steps += 1;
        let v = value(&first.model).unwrap_or(0);
        if !observed_twice && v >= 2 {
            first.mine_get(report)?;
            first.mine_get(report)?;
            observed_twice = true;
        }
        if !malformed && v >= 41 {
            first.malformed(report)?;
            malformed = true;
        }
        if steps > MAX {
            break;
        }
    }
    let rejected = !first.increment(report)?;
    first.mine_get(report)?;
    let end = value(&first.model);
    report.check(
        format!("{step}: {steps} mined steps reach {last}, then two increments revert and preserve it"),
        report.failed.len() == failed && end == Some(last) && rejected && observed_twice,
        || format!("ended at {end:?} after {steps} steps"),
    );
    report.check(
        "malformed, legacy and value-bearing calls revert with empty data, simulated and mined, and write nothing"
            .into(),
        report.failed.len() == failed && malformed,
        || "see the failures above".to_owned(),
    );

    // A second deployment starts from zero and leaves the first alone.
    let failed = report.failed.len();
    if let Some(second) = deploy(node, p, report)? {
        let mut second = counter(second);
        second.observe(report)?;
        second.increment(report)?;
        first.observe(report)?;
        report.check(
            "a second deployment starts at zero and is independent of the first".into(),
            report.failed.len() == failed && value(&second.model) == oracle.eval(step, MAX, 0),
            || "see the failures above".to_owned(),
        );
    }

    // Seeded states, each on its own deployment: the domain's edge, the first rejected value, the last valid
    // value and two invalid words.
    let domain_max = (0..=MAX).rev().find(|x| oracle.eval(step, MAX, *x).is_some()).unwrap_or(0);
    let mut huge = [0u8; 32];
    huge[0] = 0x80;
    let mut seeds = vec![word(domain_max), word(domain_max + 1), word(MAX), word(MAX + 1), huge];
    seeds.dedup();
    let failed = report.failed.len();
    for &seed in &seeds {
        let Some(address) = deploy(node, p, report)? else { continue };
        let mut c = counter(address);
        node.set_storage_at(&c.address, config.slot, seed)?;
        c.model = seed;
        c.observe(report)?;
        c.mine_get(report)?;
        c.increment(report)?;
        c.increment(report)?;
    }
    report.check(
        format!(
            "seeded slots {} → model; 256 and 2^255 make both endpoints revert and stay stored",
            seeds.iter().map(show).collect::<Vec<_>>().join(", ")
        ),
        report.failed.len() == failed,
        || "see the failures above".to_owned(),
    );
    Ok(())
}
