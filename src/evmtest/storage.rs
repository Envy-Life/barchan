//! RFC 0002's matrix for a stored counter, on mined transactions.
//!
//! An independent integer model, driven by the example's `ORACLE`, predicts every getter result, receipt
//! status and stored word. Each mined transaction is checked against the model three ways: its receipt, its
//! opcode trace (which SSTOREs ran, even if reverted) and the raw slot. `eth_call` at the same pre-state
//! checks return and revert data. Every step from a valid stored value is also compared with the translator's
//! interpreter and, if given, the Rattle host table (`evmtest::expected`).

use anyhow::{Context, Result};

use super::{Malformed, Report, deploy, expected};
use crate::artifacts::Published;
use crate::codegen::abi::{AbiFunction, Mutability, word};
use crate::mir::ir::{Function, IntTy};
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
    /// The function `increment()` runs.
    step: &'a Function,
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
    /// The model's next value from `w`, or `None` where `increment()` must revert. When the models disagree, the
    /// failure is recorded and the oracle's value is used.
    fn next(&self, w: &[u8; 32], report: &mut Report) -> Option<u128> {
        let x = value(w)?;
        expected(self.step, self.oracle, MAX, self.host, x).unwrap_or_else(|detail| {
            self.fail(report, format!("models disagree on {}({x}): {detail}", self.config.step));
            self.oracle.eval(&self.config.step, MAX, x)
        })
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

    /// Mines `data`. It must succeed exactly when `want` is `Some`, return those bytes (a revert returns
    /// none), and run exactly the SSTOREs in `stores`.
    fn mine(
        &self,
        what: &str,
        data: &[u8],
        value_wei: u64,
        want: Option<&[u8]>,
        stores: &[Store],
        report: &mut Report,
    ) -> Result<()> {
        let mined = self.node.transact(&self.address, data, value_wei)?;
        let trace = self.node.trace(&mined.hash)?;
        if mined.success != want.is_some() || trace.failed == mined.success {
            let (status, failed) = (mined.success, trace.failed);
            let want = if want.is_some() { "success" } else { "a revert" };
            self.fail(report, format!("mined {what}: status {status}, trace failed {failed}, expected {want}"));
        }
        let want = want.unwrap_or_default();
        if trace.output != want {
            let (got, want) = (hex::encode(&trace.output), hex::encode(want));
            self.fail(report, format!("mined {what} returned 0x{got}, expected 0x{want}"));
        }
        if trace.stores != stores {
            let (got, want) = (show_stores(&trace.stores), show_stores(stores));
            self.fail(report, format!("mined {what} ran SSTOREs {got}, expected {want}"));
        }
        Ok(())
    }

    /// Mines `get()`, which must return the model's value and write nothing, then observes the state.
    fn mine_get(&self, report: &mut Report) -> Result<()> {
        let want = value(&self.model).map(word);
        self.mine("get()", &self.get, 0, want.as_ref().map(|w| &w[..]), &[], report)?;
        self.observe(report)
    }

    /// Simulates, then mines `increment()`. Returns whether it succeeded in the model.
    fn increment(&mut self, report: &mut Report) -> Result<bool> {
        let next = self.next(&self.model, report);
        let simulated = self.node.call(&self.address, &self.increment, 0)?;
        let want = if next.is_some() { Outcome::Returned(vec![]) } else { Outcome::Reverted(vec![]) };
        if simulated != want {
            self.fail(report, format!("simulated increment() gave {simulated:?}, expected {want:?}"));
        }
        // A simulated call alone changes nothing.
        self.observe(report)?;
        let stores =
            next.map(|y| vec![Store { slot: word(self.config.slot.into()), value: word(y) }]).unwrap_or_default();
        self.mine("increment()", &self.increment, 0, next.map(|_| &[][..]), &stores, report)?;
        if let Some(y) = next {
            self.model = word(y);
        }
        // Mining the getter after every step shows that it writes nothing at any reachable value.
        self.mine_get(report)?;
        Ok(next.is_some())
    }

    /// Calls outside the interface: the shared cases (`evmtest::malformed`) for both endpoints, then empty
    /// calldata, an unknown selector, the legacy `increment(uint8)` and an argument word after `increment()`. Each
    /// reverts with empty data, simulated and mined, and writes nothing.
    fn malformed(&self, endpoints: [&AbiFunction; 2], report: &mut Report) -> Result<()> {
        let legacy = AbiFunction {
            name: "increment".into(),
            params: vec![IntTy::U8.into()],
            outputs: vec![],
            mutability: Mutability::Nonpayable,
            source: None,
        };
        let case = |what: &str, data: Vec<u8>| Malformed { what: what.to_owned(), data, value: 0 };
        let mut cases: Vec<Malformed> = endpoints.into_iter().flat_map(|e| super::malformed(e, 0)).collect();
        cases.extend([
            case("empty calldata", vec![]),
            case("an unknown selector", vec![0, 0, 0, 0]),
            case("the legacy increment(uint8)", [&legacy.selector()[..], &word(1)[..]].concat()),
            case("increment() with a zero argument word", [&self.increment[..], &[0; 32]].concat()),
        ]);
        for m in cases {
            let got = self.node.call(&self.address, &m.data, m.value)?;
            if got != Outcome::Reverted(vec![]) {
                self.fail(report, format!("{} gave {got:?}, expected an empty revert", m.what));
            }
            self.mine(&m.what, &m.data, m.value, None, &[], report)?;
            self.observe(report)?;
        }
        Ok(())
    }
}

/// What every deployment of one published contract shares.
struct Matrix<'a> {
    node: &'a Node,
    published: &'a Published,
    config: &'a StoredCounter,
    step: &'a Function,
    oracle: &'a Oracle,
    host: Option<&'a [u128]>,
}

impl<'a> Matrix<'a> {
    fn endpoint(&self, name: &str) -> &'a AbiFunction {
        self.published.abi.function(name).expect("a stored counter has get and increment")
    }

    /// A fresh deployment's model: the slot starts at zero.
    fn counter(&self, address: String) -> Counter<'a> {
        let calldata = |name: &str| self.endpoint(name).selector().to_vec();
        Counter {
            node: self.node,
            address,
            config: self.config,
            step: self.step,
            oracle: self.oracle,
            host: self.host,
            get: calldata("get"),
            increment: calldata("increment"),
            model: [0; 32],
        }
    }

    fn eval(&self, x: u128) -> Option<u128> {
        self.oracle.eval(&self.config.step, MAX, x)
    }

    /// From deployment to the model's last value, then two rejected steps. Mines `get()` twice once the value
    /// reaches 2 and runs the malformed calls once it reaches 41.
    fn persistence(&self, address: &str, report: &mut Report) -> Result<Counter<'a>> {
        let start = report.failed.len();
        // Bounded, so a step that never advances (`add 0`) ends in a diagnostic instead of a hang.
        let mut last = 0;
        for _ in 0..=MAX {
            match self.eval(last) {
                Some(y) => last = y,
                None => break,
            }
        }
        let mut c = self.counter(address.to_owned());
        c.observe(report)?;
        c.mine_get(report)?;
        let (mut steps, mut observed_twice, mut malformed) = (0, false, false);
        while steps <= MAX && c.increment(report)? {
            steps += 1;
            let v = value(&c.model).unwrap_or(0);
            if !observed_twice && v >= 2 {
                c.mine_get(report)?;
                c.mine_get(report)?;
                observed_twice = true;
            }
            if !malformed && v >= 41 {
                c.malformed([self.endpoint("get"), self.endpoint("increment")], report)?;
                malformed = true;
            }
        }
        let rejected = !c.increment(report)?;
        let end = value(&c.model);
        let step = &self.config.step;
        let clean = report.failed.len() == start;
        report.check(
            format!("{step}: {steps} mined steps reach {last}, then two increments revert and preserve it"),
            clean && end == Some(last) && rejected && observed_twice,
            || format!("ended at {end:?} after {steps} steps; see any failures above"),
        );
        report.since(
            start,
            "malformed, legacy and value-bearing calls revert with empty data, simulated and mined, and write nothing"
                .into(),
            malformed,
        );
        Ok(c)
    }

    /// A second deployment starts from zero and leaves `first` alone.
    fn second_deployment(&self, first: &Counter, report: &mut Report) -> Result<()> {
        let start = report.failed.len();
        let Some(address) = deploy(self.node, self.published, report)? else { return Ok(()) };
        let mut second = self.counter(address);
        second.observe(report)?;
        second.increment(report)?;
        first.observe(report)?;
        let independent = value(&second.model) == self.eval(0);
        report.since(start, "a second deployment starts at zero and is independent of the first".into(), independent);
        Ok(())
    }

    /// Seeded states, each on its own deployment: the domain's edge, the first rejected value, the last valid
    /// value and two invalid words.
    fn seeded(&self, report: &mut Report) -> Result<()> {
        let start = report.failed.len();
        let domain_max = (0..=MAX).rev().find(|x| self.eval(*x).is_some()).unwrap_or(0);
        let mut huge = [0u8; 32];
        huge[0] = 0x80;
        let mut seeds = vec![word(domain_max), word(domain_max + 1), word(MAX), word(MAX + 1), huge];
        seeds.dedup();
        for &seed in &seeds {
            let Some(address) = deploy(self.node, self.published, report)? else { continue };
            let mut c = self.counter(address);
            self.node.set_storage_at(&c.address, self.config.slot, seed)?;
            c.model = seed;
            c.observe(report)?;
            c.mine_get(report)?;
            c.increment(report)?;
            c.increment(report)?;
        }
        let seeds: Vec<String> = seeds.iter().map(show).collect();
        let name = format!("seeded slots {} follow the model; invalid words revert and stay stored", seeds.join(", "));
        report.since(start, name, true);
        Ok(())
    }
}

pub(super) fn run(
    node: &Node,
    address: &str,
    published: &Published,
    config: &StoredCounter,
    oracle: &Oracle,
    host: Option<&[u128]>,
    report: &mut Report,
) -> Result<()> {
    let increment = published.abi.function("increment").context("a stored counter has increment()")?;
    let step = increment.backing(&published.export).context("increment() has no backing function")?;
    let m = Matrix { node, published, config, step, oracle, host };
    let first = m.persistence(address, report)?;
    m.second_deployment(&first, report)?;
    m.seeded(report)
}
