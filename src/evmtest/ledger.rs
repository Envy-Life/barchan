//! RFC 0006: runs a stateful contract's `SCENARIOS` on mined transactions against the ledger model.
//!
//! Each step is mined from its sender and compared with the model four ways: the receipt status and logs, the
//! opcode trace (which positions were written and the return data), the getters through `eth_call`, and the raw
//! words at the model's positions. A reverted step must leave every getter and slot unchanged and log nothing.
//! The runner states the ledger's ABI itself rather than reading it from the artifacts. A malformed call to
//! each endpoint of the latest deployment must revert with empty data.
//!
//! Every step is also recorded as it was observed, for the deployment record (D9): sender, value, data,
//! status, contract address and installed digest, return data, logs, written positions and the words at the
//! model's positions afterwards.

use anyhow::{Result, bail};
use num_bigint::BigUint;
use serde_json::{Map, Value, json};

use super::{Report, malformed, unknown_calls};
use crate::address::Address;
use crate::artifacts::{Published, sha256_hex};
use crate::codegen::abi::keccak256;
use crate::oracle::ledger::{Effect, Ledger, LedgerModel, word};
use crate::scenarios::{Action, Scenarios, Step};
use crate::tools::anvil::{Log, Mined, Node, Outcome, Trace};

/// The ledger's ABI as the RFC fixes it (D2, D5).
const MOVE: &str = "move(address,uint256)";
const TOTAL_SUPPLY: &str = "totalSupply()";
const BALANCE_OF: &str = "balanceOf(address)";

fn selector(signature: &str) -> Vec<u8> {
    keccak256(signature.as_bytes())[..4].to_vec()
}

/// The current deployment and the model of its state.
struct Current {
    address: String,
    ledger: Ledger,
}

/// What one scenario step needs besides its own line.
struct Run<'a> {
    node: &'a Node,
    p: &'a Published,
    model: &'a LedgerModel,
    accounts: &'a [(String, Address)],
}

pub(super) fn run(
    node: &Node,
    p: &Published,
    model: &LedgerModel,
    scenarios: &Scenarios,
    report: &mut Report,
) -> Result<Vec<Value>> {
    for signature in [MOVE, TOTAL_SUPPLY, BALANCE_OF] {
        if !p.abi.functions.iter().any(|f| f.signature() == signature) {
            bail!("the contract has no `{signature}`, which the ledger model needs");
        }
    }
    let r = Run { node, p, model, accounts: &scenarios.accounts };
    let mut current: Option<Current> = None;
    let mut record = vec![];
    for step in &scenarios.steps {
        let name = label(step);
        let start = report.failed.len();
        let mut entry =
            json!({ "line": step.line, "text": step.text, "from": step.sender.to_string(), "value": step.value });
        match &step.action {
            Action::Deploy { args } => {
                if let Some(deployed) = r.deploy(step, args, &mut entry, report)? {
                    current = Some(deployed);
                }
            }
            Action::Move { to, amount } => {
                let Some(c) = current.as_mut() else { bail!("{name}: no contract is deployed yet") };
                r.transfer(c, step, to, amount, &mut entry, report)?;
            }
        }
        if let Some(c) = &current {
            let words = r.state(c, &name, report)?;
            let words: Map<String, Value> = words.iter().map(|(at, w)| (hex_of(at), hex_of(w).into())).collect();
            entry["storage_after"] = json!({ "address": c.address, "words": words });
        }
        report.since(start, format!("{name}: agrees with the ledger model"), true);
        record.push(entry);
    }
    let Some(c) = current else { bail!("SCENARIOS never deploys the contract") };
    for entry in &p.abi.functions {
        for m in malformed(entry, 1) {
            let got = node.call(&c.address, &m.data, m.value)?;
            report.check(format!("{}: reverts with empty data", m.what), got == Outcome::Reverted(vec![]), || {
                format!("{got:?}")
            });
        }
    }
    unknown_calls(node, &c.address, p, report)?;
    Ok(record)
}

impl Run<'_> {
    /// Mines one creation and checks it against the model. Returns the new deployment if it succeeded as
    /// expected; a failed creation leaves the previous one current.
    fn deploy(&self, step: &Step, args: &[u8], entry: &mut Value, report: &mut Report) -> Result<Option<Current>> {
        let name = &label(step);
        let expected = self.model.deploy(args, step.value);
        let code = [self.p.creation.as_slice(), args].concat();
        let created = self.node.create_from(&step.sender, &code, step.value)?;
        entry["kind"] = "deploy".into();
        entry["args"] = hex_of(args).into();
        entry["address"] = created.address.clone().map_or(Value::Null, Value::from);
        entry["installed_sha256"] = created.address.as_ref().map_or(Value::Null, |_| sha256_hex(&created.code).into());
        let trace = self.node.trace(&created.mined.hash)?;
        record_tx(&created.mined, &trace, entry);
        Ok(match (expected, &created.address) {
            (Some((ledger, effect)), Some(address)) => {
                report.check(format!("{name}: installs the expected runtime"), created.code == self.p.runtime, || {
                    format!("installed {} bytes", created.code.len())
                });
                check_effect(address, &created.mined, &trace, &effect, None, name, report)?;
                Some(Current { address: address.clone(), ledger })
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

    /// Mines one `move(to, amount)` on the current deployment and checks it against the model, which it
    /// advances only if the move succeeds.
    fn transfer(
        &self,
        c: &mut Current,
        step: &Step,
        to: &Address,
        amount: &BigUint,
        entry: &mut Value,
        report: &mut Report,
    ) -> Result<()> {
        let name = &label(step);
        let mut after = c.ledger.clone();
        let effect = self.model.transfer(&mut after, &step.sender, to, amount, step.value);
        let data = [selector(MOVE), to.word().to_vec(), word(amount).expect("a word").to_vec()].concat();
        let mined = self.node.transact_from(&step.sender, &c.address, &data, step.value)?;
        let trace = self.node.trace(&mined.hash)?;
        entry["kind"] = "call".into();
        entry["to"] = c.address.clone().into();
        entry["data"] = hex_of(&data).into();
        record_tx(&mined, &trace, entry);
        match effect {
            Some(effect) => {
                check_effect(&c.address, &mined, &trace, &effect, Some(&effect.output), name, report)?;
                c.ledger = after;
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

    /// Checks every getter and raw position against the model after a step, and returns the words at those
    /// positions for the record.
    fn state(&self, c: &Current, name: &str, report: &mut Report) -> Result<Vec<([u8; 32], [u8; 32])>> {
        let (node, model) = (self.node, self.model);
        let mut expect = |what: String, got: Outcome, want: &BigUint| {
            let want = Outcome::Returned(word(want).expect("a word").to_vec());
            report.check(format!("{name}: {what}"), got == want, || format!("got {got:?}, want {want:?}"));
        };
        expect("totalSupply()".into(), node.call(&c.address, &selector(TOTAL_SUPPLY), 0)?, &c.ledger.supply);
        for (n, a) in self.accounts {
            let data = [selector(BALANCE_OF), a.word().to_vec()].concat();
            expect(format!("balanceOf({n})"), node.call(&c.address, &data, 0)?, &c.ledger.balance(a));
        }
        let positions = std::iter::once(("supply".to_owned(), model.supply_slot(), c.ledger.supply.clone())).chain(
            self.accounts.iter().map(|(n, a)| (format!("balance of {n}"), model.balance_slot(a), c.ledger.balance(a))),
        );
        let mut words = vec![];
        for (what, position, want) in positions {
            let got = node.storage_word(&c.address, &position)?;
            let want = word(&want).expect("a word");
            report.check(format!("{name}: {what} slot"), got == want, || hex_of(&got));
            words.push((position, got));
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
