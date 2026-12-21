//! RFC 0006, RFC 0007 and RFC 0017: runs a stateful contract's `SCENARIOS` on mined transactions against its
//! model, the ledger, the token or the managed token.
//!
//! Each step is mined from its sender and compared with the model four ways: the receipt status and logs, the
//! opcode trace (which positions were written and the return data), the getters through `eth_call`, and the raw
//! words at the model's positions. A reverted step must leave every getter and slot unchanged and log nothing.
//! After every step the model's state must also satisfy the model's invariant, such as a supply equal to the
//! sum of the balances, and where the model's supply is the sum of its balances the runtime's own `balanceOf`
//! over the named accounts and every address a transfer event has named must sum to its `totalSupply`. Every
//! `deploy` line's words must read as the kinds the model's constructor takes. The model states the contract's
//! ABI itself, and `Action::calldata` encodes each call, rather than either reading it from the artifacts. A
//! malformed call to each endpoint of the latest deployment must revert with empty data.
//!
//! Every step is also recorded as it was observed, for the deployment record (D9): sender, value, data,
//! status, contract address and installed digest, return data, logs, written positions and the words at the
//! model's positions afterwards.

use std::collections::{BTreeSet, HashMap};

use anyhow::{Context, Result, bail};
use num_bigint::BigUint;
use serde_json::{Map, Value, json};

use super::{Report, malformed, unknown_calls};
use crate::address::Address;
use crate::artifacts::{Published, sha256_hex};
use crate::codegen::abi::keccak256;
use crate::oracle::{Effect, Stateful, selector, word};
use crate::scenarios::{Action, Scenarios, Step};
use crate::tools::anvil::{Log, Mined, Node, Outcome, ReadAnswer, ReadQuery, Trace};

/// Events whose two indexed addresses hold balances: the token's and the ledger's. Spelled here, not taken from
/// the models, so the supply check reads the runtime alone.
const MOVES: [&str; 2] = ["Transfer(address,address,uint256)", "Moved(address,address,uint256)"];

/// The current deployment and the model of its state.
struct Current<S> {
    address: String,
    state: S,
    /// Every address a successful step's transfer event named, as a word.
    holders: BTreeSet<[u8; 32]>,
}

impl<S> Current<S> {
    /// Adds the parties of every transfer event in `logs`.
    fn note_holders(&mut self, logs: &[Log], moves: &[[u8; 32]]) {
        for log in logs {
            if log.topics.len() == 3 && moves.contains(&log.topics[0]) {
                self.holders.extend(&log.topics[1..]);
            }
        }
    }
}

/// What one scenario step needs besides its own line.
struct Run<'a, M> {
    node: &'a Node,
    p: &'a Published,
    model: &'a M,
    accounts: &'a [(String, Address)],
    moves: [[u8; 32]; 2],
    total_supply_sel: Vec<u8>,
    balance_of_sel: Vec<u8>,
}

pub(super) fn run<M: Stateful>(
    node: &Node,
    p: &Published,
    model: &M,
    scenarios: &Scenarios,
    keep_record: bool,
    report: &mut Report,
) -> Result<Vec<Value>> {
    for signature in model.signatures() {
        if !p.abi.functions.iter().any(|f| f.signature() == *signature) {
            bail!("the contract has no `{signature}`, which its model needs");
        }
    }
    scenarios.check_constructor(model.constructor())?;
    let r = Run {
        node,
        p,
        model,
        accounts: &scenarios.accounts,
        moves: [keccak256(MOVES[0].as_bytes()), keccak256(MOVES[1].as_bytes())],
        total_supply_sel: selector("totalSupply()"),
        balance_of_sel: selector("balanceOf(address)"),
    };
    let mut current: Option<Current<M::State>> = None;
    let mut record = if keep_record { Vec::with_capacity(scenarios.steps.len()) } else { vec![] };
    for step in &scenarios.steps {
        let name = label(step);
        let start = report.failed.len();
        let mut entry = keep_record.then(
            || json!({ "line": step.line, "text": step.text, "from": step.sender.to_string(), "value": step.value }),
        );
        match &step.action {
            Action::Deploy(creation) => {
                let args = scenarios.creation_args(creation, model.constructor()).with_context(|| name.clone())?;
                if let Some(deployed) = r.deploy(step, &args, entry.as_mut(), report)? {
                    current = Some(deployed);
                }
            }
            call => {
                let Some(c) = current.as_mut() else { bail!("{name}: no contract is deployed yet") };
                r.call(c, step, call, entry.as_mut(), report)?;
            }
        }
        if let Some(c) = &current {
            if let Err(violation) = model.invariant(&c.state, r.accounts) {
                report.check(format!("{name}: the model's invariant holds"), false, || violation);
            }
            let words = r.state(c, &name, keep_record, report)?;
            if let (Some(entry), Some(words)) = (entry.as_mut(), words) {
                let words: Map<String, Value> = words.iter().map(|(at, w)| (hex_of(at), hex_of(w).into())).collect();
                entry["storage_after"] = json!({ "address": c.address, "words": words });
            }
        }
        report.since(start, format!("{name}: agrees with the model"), true);
        if let Some(entry) = entry {
            record.push(entry);
        }
    }
    let Some(c) = current else { bail!("SCENARIOS never deploys the contract") };
    let cases: Vec<_> = p.abi.functions.iter().flat_map(|entry| malformed(entry, 1)).collect();
    let calls: Vec<(&[u8], u64)> = cases.iter().map(|m| (m.data.as_slice(), m.value)).collect();
    let outcomes = node.call_batch(&c.address, &calls)?;
    for (m, got) in cases.iter().zip(outcomes) {
        report.check(format!("{}: reverts with empty data", m.what), got == Outcome::Reverted(vec![]), || {
            format!("{got:?}")
        });
    }
    unknown_calls(node, &c.address, &p.abi.functions, report)?;
    Ok(record)
}

/// Raw `(slot, word)` pairs read back from a contract's storage after a step.
type StorageWords = Vec<([u8; 32], [u8; 32])>;

impl<M: Stateful> Run<'_, M> {
    /// Mines one creation and checks it against the model. Returns the new deployment if it succeeded as
    /// expected; a failed creation leaves the previous one current.
    fn deploy(
        &self,
        step: &Step,
        args: &[u8],
        entry: Option<&mut Value>,
        report: &mut Report,
    ) -> Result<Option<Current<M::State>>> {
        let name = &label(step);
        let expected = self.model.deploy(args, step.value);
        let code = [self.p.creation.as_slice(), args].concat();
        let created = self.node.create_from(&step.sender, &code, step.value)?;
        let trace = self.node.trace(&created.mined.hash)?;
        if let Some(entry) = entry {
            entry["kind"] = "deploy".into();
            entry["args"] = hex_of(args).into();
            entry["address"] = created.address.clone().map_or(Value::Null, Value::from);
            entry["installed_sha256"] =
                created.address.as_ref().map_or(Value::Null, |_| sha256_hex(&created.code).into());
            record_tx(&created.mined, &trace, entry);
        }
        Ok(match (expected, &created.address) {
            (Some((state, effect)), Some(address)) => {
                report.check(format!("{name}: installs the expected runtime"), created.code == self.p.runtime, || {
                    format!("installed {} bytes", created.code.len())
                });
                check_effect(address, &created.mined, &trace, &effect, None, name, report)?;
                let mut current = Current { address: address.clone(), state, holders: BTreeSet::new() };
                current.note_holders(&created.mined.logs, &self.moves);
                Some(current)
            }
            (None, None) => {
                report.check(format!("{name}: creation fails and logs nothing"), created.mined.logs.is_empty(), || {
                    format!("logs {:?}", created.mined.logs)
                });
                None
            }
            (expected, _) => {
                report.check(format!("{name}: creation status"), false, || {
                    format!("model expects success {}, receipt success {}", expected.is_some(), created.mined.success)
                });
                None
            }
        })
    }

    /// Mines one call on the current deployment and checks it against the model, which it advances only if
    /// the call succeeds.
    fn call(
        &self,
        c: &mut Current<M::State>,
        step: &Step,
        action: &Action,
        entry: Option<&mut Value>,
        report: &mut Report,
    ) -> Result<()> {
        let name = &label(step);
        let mut after = c.state.clone();
        let effect = self.model.apply(&mut after, &step.sender, action, step.value)?;
        let data = action.calldata().expect("a call, not a deployment");
        let mined = self.node.transact_from(&step.sender, &c.address, &data, step.value)?;
        let trace = self.node.trace(&mined.hash)?;
        if let Some(entry) = entry {
            entry["kind"] = "call".into();
            entry["to"] = c.address.clone().into();
            entry["data"] = hex_of(&data).into();
            record_tx(&mined, &trace, entry);
        }
        match effect {
            Some(effect) => {
                check_effect(&c.address, &mined, &trace, &effect, Some(&effect.output), name, report)?;
                c.state = after;
                c.note_holders(&mined.logs, &self.moves);
            }
            None => {
                let ok = !mined.success && mined.logs.is_empty() && trace.output.is_empty();
                report.check(format!("{name}: reverts with empty data and no logs"), ok, || {
                    format!("success {}, logs {:?}, output {}", mined.success, mined.logs, hex_of(&trace.output))
                });
            }
        }
        Ok(())
    }

    /// Checks every getter and raw position against the model after a step in one JSON-RPC batch, and returns
    /// the words at those positions when `keep_record` is set.
    fn state(
        &self,
        c: &Current<M::State>,
        name: &str,
        keep_record: bool,
        report: &mut Report,
    ) -> Result<Option<StorageWords>> {
        let getters = self.model.getters(&c.state, self.accounts);
        let check_supply = self.model.supply_is_sum_of_balances();
        let mut supply_calls = vec![];
        if check_supply {
            let mut seen: BTreeSet<&[u8]> = getters.iter().map(|(_, data, _)| data.as_slice()).collect();
            if seen.insert(self.total_supply_sel.as_slice()) {
                supply_calls.push(self.total_supply_sel.clone());
            }
            let mut holders = c.holders.clone();
            holders.extend(self.accounts.iter().map(|(_, a)| a.word()));
            for holder in holders {
                let call_data = [self.balance_of_sel.as_slice(), &holder].concat();
                if !seen.contains(call_data.as_slice()) {
                    supply_calls.push(call_data);
                }
            }
        }
        let positions = self.model.positions(&c.state, self.accounts);

        let mut queries = Vec::with_capacity(getters.len() + supply_calls.len() + positions.len());
        for (_, data, _) in &getters {
            queries.push(ReadQuery::Call { to: &c.address, data, value_wei: 0 });
        }
        for data in &supply_calls {
            queries.push(ReadQuery::Call { to: &c.address, data, value_wei: 0 });
        }
        for (_, position, _) in &positions {
            queries.push(ReadQuery::Storage { address: &c.address, slot: *position });
        }
        let mut answers = self.node.read_batch(&queries)?.into_iter();

        let mut observed: HashMap<&[u8], Option<BigUint>> = HashMap::new();
        for (what, data, want) in &getters {
            let ReadAnswer::Call(got) = answers.next().expect("answer per query") else {
                unreachable!("getter query returns call answer");
            };
            if check_supply {
                let val = match &got {
                    Outcome::Returned(w) if w.len() == 32 => Some(BigUint::from_bytes_be(w)),
                    _ => None,
                };
                observed.insert(data.as_slice(), val);
            }
            let want = Outcome::Returned(word(want).expect("a word").to_vec());
            report.check(format!("{name}: {what}"), got == want, || format!("got {got:?}, want {want:?}"));
        }
        for data in &supply_calls {
            let ReadAnswer::Call(got) = answers.next().expect("answer per query") else {
                unreachable!("supply query returns call answer");
            };
            let val = match &got {
                Outcome::Returned(w) if w.len() == 32 => Some(BigUint::from_bytes_be(w)),
                _ => None,
            };
            observed.insert(data.as_slice(), val);
        }
        if check_supply {
            let supply = observed.get(self.total_supply_sel.as_slice()).cloned().flatten();
            let mut holders = c.holders.clone();
            holders.extend(self.accounts.iter().map(|(_, a)| a.word()));
            let mut sum = Some(BigUint::ZERO);
            for holder in &holders {
                let call_data = [self.balance_of_sel.as_slice(), holder].concat();
                let balance = observed.get(call_data.as_slice()).cloned().flatten();
                sum = sum.zip(balance).map(|(s, b)| s + b);
            }
            report.check(
                format!(
                    "{name}: the runtime's balances of the named accounts and transfer parties sum to its totalSupply"
                ),
                supply.is_some() && supply == sum,
                || format!("balanceOf sums to {sum:?}, totalSupply is {supply:?}"),
            );
        }
        let mut words = keep_record.then(|| Vec::with_capacity(positions.len()));
        for (what, position, want) in &positions {
            let ReadAnswer::Storage(got) = answers.next().expect("answer per query") else {
                unreachable!("position query returns storage answer");
            };
            let want = word(want).expect("a word");
            report.check(format!("{name}: {what}"), got == want, || hex_of(&got));
            if let Some(words) = words.as_mut() {
                words.push((*position, got));
            }
        }
        Ok(words)
    }
}

/// How a report names a step: its line and text.
fn label(step: &Step) -> String {
    format!("SCENARIOS line {} `{}`", step.line, step.text)
}

/// Records what a mined transaction did: its hash, status, return data, logs and written positions.
fn record_tx(mined: &Mined, trace: &Trace, entry: &mut Value) {
    entry["hash"] = mined.hash.clone().into();
    entry["status"] = u8::from(mined.success).into();
    entry["output"] = hex_of(&trace.output).into();
    entry["logs"] = mined
        .logs
        .iter()
        .map(|l| {
            let topics: Vec<String> = l.topics.iter().map(|t| hex_of(t)).collect();
            json!({ "address": l.address.to_string(), "topics": topics, "data": hex_of(&l.data) })
        })
        .collect();
    entry["writes"] =
        trace.stores.iter().map(|s| json!({ "slot": hex_of(&s.slot), "value": hex_of(&s.value) })).collect();
}

/// Checks a successful transaction's receipt, logs and written positions against `effect`, and its return
/// data against `output` if given. Creation returns the runtime, which the caller checks separately.
fn check_effect(
    address: &str,
    mined: &Mined,
    trace: &Trace,
    effect: &Effect,
    output: Option<&[u8]>,
    name: &str,
    report: &mut Report,
) -> Result<()> {
    report.check(format!("{name}: succeeds"), mined.success, || "the receipt has status 0".into());
    let emitter = Address::parse(address)?;
    let want: Vec<Log> =
        effect.logs.iter().map(|l| Log { address: emitter, topics: l.topics.clone(), data: l.data.clone() }).collect();
    report.check(format!("{name}: emits exactly the model's logs"), mined.logs == want, || {
        format!("got {:?}, want {want:?}", mined.logs)
    });
    let mut written: Vec<[u8; 32]> = trace.stores.iter().map(|s| s.slot).collect();
    written.sort();
    report.check(format!("{name}: writes exactly the model's positions"), written == effect.writes, || {
        let show = |v: &[[u8; 32]]| v.iter().map(hex::encode).collect::<Vec<_>>().join(", ");
        format!("wrote [{}], want [{}]", show(&written), show(&effect.writes))
    });
    if let Some(output) = output {
        report.check(format!("{name}: returns the model's data"), trace.output == output, || hex_of(&trace.output));
    }
    Ok(())
}

/// Bytes as a `0x`-prefixed hex string.
fn hex_of(b: &[u8]) -> String {
    format!("0x{}", hex::encode(b))
}
