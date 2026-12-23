//! RFC 0032: cold and repeated warm accesses within one transaction.
//!
//! `AccessHarness.sol` makes one call twice in a transaction and reports the gas of each. Every case starts from
//! its own fresh deployment in the same state, where each slot the call writes is nonzero and stays nonzero, so
//! neither measurement creates or clears a slot. `oracle::world::World` runs the same two calls with the harness
//! as the caller. A case is measured only if its status, words, logs, written positions and storage all agree.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context, Result, bail, ensure};
use num_bigint::BigUint;

use super::{ACCOUNTS, GasPair, SET_POOL, SET_TOKEN, SET_TOKEN_ALT};
use crate::address::Address;
use crate::evmtest::ArtifactSet;
use crate::evmtest::deployments::written;
use crate::oracle::world::{Outcome, World};
use crate::oracle::{selector, word};
use crate::scenarios::Action;
use crate::tools::anvil::{Gas, Log, Mined, Node, ReadAnswer, ReadQuery, Trace};
use crate::tools::solc::Compiled;
use crate::word::to_word;

const TWICE: &str = "twice(address,bytes)";
const RELAY: &str = "relay(address,bytes)";

/// One call that the harness makes twice.
struct Case {
    id: &'static str,
    label: &'static str,
    call: fn(&Deployed) -> (Address, Action),
}

const CASES: [Case; 8] = [
    Case { id: "token_x_transfer", label: "X.transfer(b, 250)", call: |d| (d.x, transfer(d.b)) },
    Case { id: "token_x_approve", label: "X.approve(c, 500)", call: |d| (d.x, approve(d.c)) },
    Case { id: "token_x_transfer_from", label: "X.transferFrom(b, a, 250)", call: |d| (d.x, transfer_from(d)) },
    Case { id: "token_y_transfer", label: "Y.transfer(b, 250)", call: |d| (d.y, transfer(d.b)) },
    Case { id: "token_y_approve", label: "Y.approve(c, 500)", call: |d| (d.y, approve(d.c)) },
    Case { id: "token_y_transfer_from", label: "Y.transferFrom(b, a, 250)", call: |d| (d.y, transfer_from(d)) },
    Case { id: "swap_x_for_y", label: "swapXForY(100, 700)", call: |d| (d.p, swap(true, 100, 700)) },
    Case { id: "swap_y_for_x", label: "swapYForX(1000, 70)", call: |d| (d.p, swap(false, 1000, 70)) },
];

fn transfer(to: Address) -> Action {
    Action::Transfer { to, amount: 250u32.into() }
}

fn approve(spender: Address) -> Action {
    Action::Approve { spender, amount: 500u32.into() }
}

fn transfer_from(d: &Deployed) -> Action {
    Action::TransferFrom { from: d.b, to: d.a, amount: 250u32.into() }
}

fn swap(x_for_y: bool, amount_in: u32, min_out: u32) -> Action {
    Action::Swap { x_for_y, amount_in: amount_in.into(), min_out: min_out.into() }
}

/// The accounts and fresh contracts of one case.
struct Deployed {
    a: Address,
    b: Address,
    c: Address,
    x: Address,
    y: Address,
    p: Address,
    harness: Address,
}

impl Deployed {
    fn parties(&self) -> Vec<(String, Address)> {
        [("a", self.a), ("b", self.b), ("c", self.c), ("X", self.x), ("Y", self.y), ("P", self.p), ("H", self.harness)]
            .map(|(name, at)| (name.to_owned(), at))
            .into()
    }
}

/// One side's measurement of one case, after every check against the model passed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccessRun {
    pub id: &'static str,
    pub label: &'static str,
    /// The harness, which is the caller of `target`.
    pub harness: Address,
    pub target: Address,
    /// The calldata of the repeated call.
    pub calldata: Vec<u8>,
    /// The word each call returned.
    pub words: [BigUint; 2],
    pub logs: Vec<Log>,
    /// Every modelled storage word afterwards, by contract and meaning.
    pub storage: BTreeMap<String, [u8; 32]>,
    /// Gas of the first, cold call, before refunds.
    pub cold: u64,
    /// Gas of the repeated, warm call, before refunds.
    pub warm: u64,
    /// Receipt gas of the measured transaction, and the same before its refund.
    pub receipt: u64,
    pub gas: Gas,
    /// Receipt gas of every transaction that prepared the case.
    pub setup: u64,
}

/// The gas of one repeated call on both sides.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccessComparison {
    pub id: String,
    pub label: String,
    /// The harness and the contract it calls, at the same addresses on both sides.
    pub harness: String,
    pub address: String,
    /// The word that each call returned on both sides, first then repeated.
    pub words: [BigUint; 2],
    /// The first call, which finds every account and slot cold, before refunds.
    pub cold: GasPair,
    /// The same call again in the same transaction, which finds them warm, before refunds.
    pub warm: GasPair,
    /// Receipt gas of the whole transaction, the same before its refund, the refund, and the setup before it.
    pub receipt: GasPair,
    pub gross: GasPair,
    pub refund: GasPair,
    pub setup: GasPair,
}

/// Measures every case on a fresh node with `sets` deployed. Fails on any disagreement with the model.
pub(super) fn measure(
    label: &str,
    sets: &BTreeMap<String, ArtifactSet>,
    harness: &Compiled,
    anvil: &Path,
) -> Result<Vec<AccessRun>> {
    let node = Node::start(anvil)?;
    CASES
        .iter()
        .map(|case| {
            let mut side = Side { node: &node, sets, harness, world: World::default(), setup: 0 };
            side.measure(case).with_context(|| {
                format!("repeated-access check failed for {label}, case `{}`; refusing to publish comparison", case.id)
            })
        })
        .collect()
}

/// Checks that two sides ran the same repeated calls to the same effect, and pairs their gas.
pub fn compare_accesses(name: &str, barchan: &[AccessRun], solidity: &[AccessRun]) -> Result<Vec<AccessComparison>> {
    ensure!(!barchan.is_empty() && barchan.len() == solidity.len(), "{name}: repeated-access case count mismatch");
    let pairs = barchan.iter().zip(solidity);
    pairs
        .map(|(r, s)| {
            for (what, same) in [
                ("case", r.id == s.id),
                ("harness address", r.harness == s.harness),
                ("target address", r.target == s.target),
                ("calldata", r.calldata == s.calldata),
                ("output", r.words == s.words),
                ("logs", r.logs == s.logs),
                ("storage", r.storage == s.storage),
            ] {
                ensure!(same, "{name}: repeated access `{}` {what} differs", r.id);
            }
            let pair = |of: fn(&AccessRun) -> u64| GasPair { barchan: of(r), solidity: of(s) };
            Ok(AccessComparison {
                id: r.id.to_owned(),
                label: r.label.to_owned(),
                harness: r.harness.to_string(),
                address: r.target.to_string(),
                words: r.words.clone(),
                cold: pair(|run| run.cold),
                warm: pair(|run| run.warm),
                receipt: pair(|run| run.receipt),
                gross: pair(|run| run.gas.gross),
                refund: pair(|run| run.gas.refund),
                setup: pair(|run| run.setup),
            })
        })
        .collect()
}

/// One case in progress: the node, the model and the gas its setup has used.
struct Side<'a> {
    node: &'a Node,
    sets: &'a BTreeMap<String, ArtifactSet>,
    harness: &'a Compiled,
    world: World,
    setup: u64,
}

impl Side<'_> {
    fn measure(&mut self, case: &Case) -> Result<AccessRun> {
        let d = self.prepare()?;
        let (target, action) = (case.call)(&d);
        let expected = [self.expect(target, d.harness, &action)?, self.expect(target, d.harness, &action)?];
        let calldata = action.calldata().expect("a call, not a deployment");
        let sent = encode(TWICE, target, &calldata);
        let mined = self.node.transact_from(&d.a, &d.harness.to_string(), &sent, 0)?;
        let trace = check(&mined, self.node, d.harness, &expected)?;

        let [cold, first, warm, repeat] = trace.output.as_chunks::<32>().0 else {
            bail!("the harness returned {} bytes, not four words", trace.output.len())
        };
        for (which, got, want) in [("first", first, &expected[0]), ("repeated", repeat, &expected[1])] {
            ensure!(got[..] == want.output, "the {which} call returned 0x{}, not the model's word", hex::encode(got));
        }
        let gas = |w: &[u8; 32]| u64::try_from(BigUint::from_bytes_be(w)).context("a gas measurement exceeds u64");
        Ok(AccessRun {
            id: case.id,
            label: case.label,
            harness: d.harness,
            target,
            calldata,
            words: [first, repeat].map(|w| BigUint::from_bytes_be(w)),
            storage: self.storage(&d)?,
            cold: gas(cold)?,
            warm: gas(warm)?,
            receipt: mined.gas_used,
            gas: trace.gas(&mined, 0)?,
            logs: mined.logs,
            setup: self.setup,
        })
    }

    /// Deploys the tokens, the pool and the harness, seeds the pool with (1000, 10000) and gives every party the
    /// balances and allowances that keep each written slot nonzero in every case.
    fn prepare(&mut self) -> Result<Deployed> {
        let [a, b, c] = ACCOUNTS.map(|(_, at)| Address::parse(at).expect("a built-in account"));
        let supply = to_word(&(BigUint::from(1u8) << 113));
        let x = self.deploy(SET_TOKEN, a, &[a.word(), supply].concat())?;
        let y = self.deploy(SET_TOKEN_ALT, a, &[a.word(), supply].concat())?;
        let p = self.deploy(SET_POOL, a, &[x.word(), y.word()].concat())?;
        let created = self.node.create_from(&a, &self.harness.creation, 0)?;
        ensure!(created.code == self.harness.runtime, "the harness did not install its runtime");
        self.setup += created.mined.gas_used;
        let harness = Address::parse(&created.address.context("the harness was not created")?)?;

        for (token, reserve) in [(x, 1_000u32), (y, 10_000)] {
            self.send(a, token, &Action::Transfer { to: harness, amount: 10_000u32.into() })?;
            self.send(a, token, &Action::Transfer { to: b, amount: 1_000u32.into() })?;
            self.send(b, token, &Action::Approve { spender: harness, amount: 1_000u32.into() })?;
            self.send(a, token, &Action::Approve { spender: p, amount: reserve.into() })?;
            self.relay(harness, token, &Action::Approve { spender: p, amount: 10_000u32.into() })?;
            self.relay(harness, token, &Action::Approve { spender: c, amount: 400u32.into() })?;
        }
        self.send(a, p, &Action::Seed { amount_x: 1_000u32.into(), amount_y: 10_000u32.into() })?;
        Ok(Deployed { a, b, c, x, y, p, harness })
    }

    fn deploy(&mut self, set: &str, from: Address, args: &[u8]) -> Result<Address> {
        let artifacts = &self.sets[set];
        let created = self.node.create_from(&from, &[artifacts.creation.as_slice(), args].concat(), 0)?;
        let at = Address::parse(&created.address.with_context(|| format!("{set} was not created"))?)?;
        ensure!(created.code == artifacts.runtime, "{set} did not install its runtime");
        let deployed = self.world.deploy(artifacts.kind, at, args, 0);
        let (next, out) = deployed.with_context(|| format!("the model rejects creating {set}"))?;
        check(&created.mined, self.node, at, &[out])?;
        self.world = next;
        self.setup += created.mined.gas_used;
        Ok(at)
    }

    /// Advances the model by one successful call.
    fn expect(&mut self, to: Address, caller: Address, action: &Action) -> Result<Outcome> {
        let call = self.world.call(to, caller, action, 0)?;
        let (next, out) = call.with_context(|| format!("the model rejects {action:?}"))?;
        self.world = next;
        Ok(out)
    }

    fn send(&mut self, from: Address, to: Address, action: &Action) -> Result<()> {
        let data = action.calldata().expect("a call, not a deployment");
        self.setup_call(from, to, &data, to, from, action)
    }

    fn relay(&mut self, harness: Address, to: Address, action: &Action) -> Result<()> {
        let data = encode(RELAY, to, &action.calldata().expect("a call, not a deployment"));
        let from = Address::parse(ACCOUNTS[0].1).expect("a built-in account");
        self.setup_call(from, harness, &data, to, harness, action)
    }

    /// Mines `data` from `from` to `top`, which must have the model's effect of `caller` sending `action` to `to`.
    fn setup_call(
        &mut self,
        from: Address,
        top: Address,
        data: &[u8],
        to: Address,
        caller: Address,
        action: &Action,
    ) -> Result<()> {
        let out = self.expect(to, caller, action)?;
        let mined = self.node.transact_from(&from, &top.to_string(), data, 0)?;
        check(&mined, self.node, top, &[out]).with_context(|| format!("setup {action:?}"))?;
        self.setup += mined.gas_used;
        Ok(())
    }

    /// Every modelled storage word of the three contracts, each checked against the model.
    fn storage(&self, d: &Deployed) -> Result<BTreeMap<String, [u8; 32]>> {
        let parties = d.parties();
        let mut out = BTreeMap::new();
        for (name, at) in [("X", d.x), ("Y", d.y), ("P", d.p)] {
            let address = at.to_string();
            let positions = self.world.positions(&at, &parties);
            let queries: Vec<_> =
                positions.iter().map(|(_, slot, _)| ReadQuery::Storage { address: &address, slot: *slot }).collect();
            for ((what, _, want), got) in positions.iter().zip(self.node.read_batch(&queries)?) {
                let ReadAnswer::Storage(got) = got else { unreachable!("a storage query returns a storage answer") };
                let want = word(want).expect("a word");
                ensure!(
                    got == want,
                    "{name}.{what} holds 0x{}, not the model's 0x{}",
                    hex::encode(got),
                    hex::encode(want)
                );
                out.insert(format!("{name}.{what}"), got);
            }
        }
        Ok(out)
    }
}

/// The calldata that makes the harness send `data` to `target` through `signature`.
fn encode(signature: &str, target: Address, data: &[u8]) -> Vec<u8> {
    let number = |n: usize| to_word(&BigUint::from(n));
    let padding = vec![0; data.len().next_multiple_of(32) - data.len()];
    [&selector(signature)[..], &target.word(), &number(64), &number(data.len()), data, &padding].concat()
}

/// Checks that a transaction to `top` succeeded with exactly the logs and written positions of `expected`, in
/// order, and returns its trace.
fn check(mined: &Mined, node: &Node, top: Address, expected: &[Outcome]) -> Result<Trace> {
    ensure!(mined.success, "the transaction reverted, but the model succeeds");
    let logs = expected.iter().flat_map(|out| &out.logs);
    let logs: Vec<Log> =
        logs.map(|(at, l)| Log { address: *at, topics: l.topics.clone(), data: l.data.clone() }).collect();
    ensure!(mined.logs == logs, "logs differ from the model: got {:?}, want {logs:?}", mined.logs);
    let mut writes: BTreeMap<Address, Vec<[u8; 32]>> = BTreeMap::new();
    for (at, slots) in expected.iter().flat_map(|out| &out.writes) {
        writes.entry(*at).or_default().extend(slots);
    }
    writes.values_mut().for_each(|slots| slots.sort());
    let trace = node.trace(&mined.hash)?;
    ensure!(written(&trace, top) == writes, "written positions differ from the model");
    Ok(trace)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tools::anvil::Spent;

    #[test]
    fn harness_calldata_is_abi_encoded() {
        let got = encode(TWICE, Address([0xab; 20]), &[1, 2, 3, 4]);
        let want = [
            &selector(TWICE)[..],
            &hex::decode(format!("{}{}", "00".repeat(12), "ab".repeat(20))).unwrap(),
            &hex::decode(format!("{}40", "00".repeat(31))).unwrap(),
            &hex::decode(format!("{}04", "00".repeat(31))).unwrap(),
            &hex::decode(format!("01020304{}", "00".repeat(28))).unwrap(),
        ];
        assert_eq!(got, want.concat());
    }

    #[test]
    fn compare_accesses_rejects_unequal_work() {
        let run = AccessRun {
            id: "case",
            label: "case",
            harness: Address([1; 20]),
            target: Address([2; 20]),
            calldata: vec![1],
            words: [1u8.into(), 1u8.into()],
            logs: vec![Log { address: Address([2; 20]), topics: vec![], data: vec![] }],
            storage: BTreeMap::from([("X.supply slot".to_owned(), [1; 32])]),
            cold: 200,
            warm: 100,
            receipt: 21_300,
            gas: Gas { gross: 21_300, refund: 0, spent: Spent::default() },
            setup: 5,
        };
        let cheaper = AccessRun { cold: 150, warm: 101, ..run.clone() };
        let reference = [run.clone()];
        let compared = compare_accesses("test", std::slice::from_ref(&cheaper), &reference).unwrap();
        let [c] = &compared[..] else { panic!() };
        assert_eq!((c.cold.delta(), c.warm.delta()), (-50, 1));
        assert!(c.cold.at_most_reference() && !c.warm.at_most_reference());

        type Mutate = fn(&mut AccessRun);
        let cases: [(&str, Mutate); 5] = [
            ("calldata", |r| r.calldata.push(0)),
            ("output", |r| r.words[1] = 2u8.into()),
            ("logs", |r| r.logs.clear()),
            ("storage", |r| r.storage.values_mut().for_each(|w| w[0] = 9)),
            ("target address", |r| r.target = Address([3; 20])),
        ];
        for (what, mutate) in cases {
            let mut bad = cheaper.clone();
            mutate(&mut bad);
            let err = compare_accesses("test", &[bad], &reference).unwrap_err().to_string();
            assert!(err.contains(&format!("{what} differs")), "{err}");
        }
        assert!(compare_accesses("test", &[run], &[]).is_err());
    }
}
