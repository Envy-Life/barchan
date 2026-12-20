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
use crate::oracle::ledger::{Effect, ExpectedLog, Ledger, LedgerModel, word};
use crate::scenarios::{Action, Scenarios};
use crate::tools::anvil::{Log, Mined, Node, Outcome};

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
    let mut current: Option<Current> = None;
    let mut record = vec![];
    for step in &scenarios.steps {
        let name = format!("SCENARIOS line {} `{}`", step.line, step.text);
        let start = report.failed.len();
        let mut entry =
            json!({ "line": step.line, "text": step.text, "from": step.sender.to_string(), "value": step.value });
        match &step.action {
            Action::Deploy { args } => {
                let expected = model.deploy(args, step.value);
                let created = node.create_from(&step.sender, &[p.creation.as_slice(), args].concat(), step.value)?;
                entry["kind"] = "deploy".into();
                entry["args"] = format!("0x{}", hex::encode(args)).into();
                entry["address"] = created.address.clone().map_or(Value::Null, Value::from);
                entry["installed_sha256"] =
                    created.address.as_ref().map_or(Value::Null, |_| sha256_hex(&created.code).into());
                observed(node, &created.mined, &mut entry)?;
                match (expected, &created.address) {
                    (Some((ledger, effect)), Some(address)) => {
                        report.check(
                            format!("{name}: installs the expected runtime"),
                            created.code == p.runtime,
                            || format!("installed {} bytes", created.code.len()),
                        );
                        observe(node, address, &created.mined, &effect, false, &name, report)?;
                        current = Some(Current { address: address.clone(), ledger });
                    }
                    (None, None) => {
                        report.check(
                            format!("{name}: creation fails and logs nothing"),
                            created.mined.logs.is_empty(),
                            || format!("logs {:?}", created.mined.logs),
                        );
                    }
                    (expected, _) => report.check(format!("{name}: creation status"), false, || {
                        format!(
                            "model expects success {}, receipt success {}",
                            expected.is_some(),
                            created.mined.success
                        )
                    }),
                }
            }
            Action::Move { to, amount } => {
                let Some(c) = current.as_mut() else { bail!("{name}: no contract is deployed yet") };
                let before = c.ledger.clone();
                let effect = model.transfer(&mut c.ledger, &step.sender, to, amount, step.value);
                let data = [selector(MOVE), to.word().to_vec(), word(amount).expect("a word").to_vec()].concat();
                let mined = node.transact_from(&step.sender, &c.address, &data, step.value)?;
                entry["kind"] = "call".into();
                entry["to"] = c.address.clone().into();
                entry["data"] = format!("0x{}", hex::encode(&data)).into();
                observed(node, &mined, &mut entry)?;
                match effect {
                    Some(effect) => observe(node, &c.address, &mined, &effect, true, &name, report)?,
                    None => {
                        let trace = node.trace(&mined.hash)?;
                        let ok = !mined.success && mined.logs.is_empty() && trace.output.is_empty();
                        report.check(format!("{name}: reverts with empty data and no logs"), ok, || {
                            format!(
                                "success {}, logs {:?}, output 0x{}",
                                mined.success,
                                mined.logs,
                                hex::encode(&trace.output)
                            )
                        });
                        c.ledger = before;
                    }
                }
            }
        }
        if let Some(c) = &current {
            state(node, model, c, &scenarios.accounts, &name, report)?;
            let mut storage = Map::new();
            let positions = std::iter::once(model.supply_slot())
                .chain(scenarios.accounts.iter().map(|(_, a)| model.balance_slot(a)));
            for position in positions {
                let w = node.storage_word(&c.address, &position)?;
                storage.insert(format!("0x{}", hex::encode(position)), format!("0x{}", hex::encode(w)).into());
            }
            entry["storage_after"] = json!({ "address": c.address, "words": storage });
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

/// Records what a mined transaction did: its hash, status, return data, logs and written positions.
fn observed(node: &Node, mined: &Mined, entry: &mut Value) -> Result<()> {
    let trace = node.trace(&mined.hash)?;
    let hex_of = |b: &[u8]| format!("0x{}", hex::encode(b));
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
    Ok(())
}

/// Checks a successful transaction's receipt, logs, written positions and return data against `effect`.
fn observe(
    node: &Node,
    address: &str,
    mined: &Mined,
    effect: &Effect,
    check_output: bool,
    name: &str,
    report: &mut Report,
) -> Result<()> {
    report.check(format!("{name}: succeeds"), mined.success, || "the receipt has status 0".into());
    let want: Vec<Log> = effect
        .logs
        .iter()
        .map(|l: &ExpectedLog| Log {
            address: Address::parse(address).expect("a contract address"),
            topics: l.topics.clone(),
            data: l.data.clone(),
        })
        .collect();
    report.check(format!("{name}: emits exactly the model's logs"), mined.logs == want, || {
        format!("got {:?}, want {want:?}", mined.logs)
    });
    let trace = node.trace(&mined.hash)?;
    let mut written: Vec<[u8; 32]> = trace.stores.iter().map(|s| s.slot).collect();
    written.sort();
    report.check(format!("{name}: writes exactly the model's positions"), written == effect.writes, || {
        let show = |v: &[[u8; 32]]| v.iter().map(hex::encode).collect::<Vec<_>>().join(", ");
        format!("wrote [{}], want [{}]", show(&written), show(&effect.writes))
    });
    if check_output {
        report.check(format!("{name}: returns the model's data"), trace.output == effect.output, || {
            format!("0x{}", hex::encode(&trace.output))
        });
    }
    Ok(())
}

/// Checks every getter and raw position against the model after a step.
fn state(
    node: &Node,
    model: &LedgerModel,
    c: &Current,
    accounts: &[(String, Address)],
    name: &str,
    report: &mut Report,
) -> Result<()> {
    let mut expect = |what: String, got: Outcome, want: &BigUint| {
        let want = Outcome::Returned(word(want).expect("a word").to_vec());
        report.check(format!("{name}: {what}"), got == want, || format!("got {got:?}, want {want:?}"));
    };
    expect("totalSupply()".into(), node.call(&c.address, &selector(TOTAL_SUPPLY), 0)?, &c.ledger.supply);
    for (n, a) in accounts {
        let data = [selector(BALANCE_OF), a.word().to_vec()].concat();
        expect(format!("balanceOf({n})"), node.call(&c.address, &data, 0)?, &c.ledger.balance(a));
    }
    let mut slot = |what: String, position: [u8; 32], want: &BigUint| -> Result<()> {
        let got = node.storage_word(&c.address, &position)?;
        let want = word(want).expect("a word");
        report.check(format!("{name}: {what} slot"), got == want, || format!("0x{}", hex::encode(got)));
        Ok(())
    };
    slot("supply".into(), model.supply_slot(), &c.ledger.supply)?;
    for (n, a) in accounts {
        slot(format!("balance of {n}"), model.balance_slot(a), &c.ledger.balance(a))?;
    }
    Ok(())
}
