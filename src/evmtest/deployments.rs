//! RFC 0018: runs a multi-contract `SCENARIOS` file on mined transactions against `oracle::world::World`.
//!
//! The caller maps each artifact set the file names to its creation code, runtime and `ORACLE`
//! (`ArtifactSet`), for instance the pool's published directory and those of its two tokens. Every `deploy`
//! line creates a fresh contract of its set; every call line goes to its contract's latest deployment, with
//! each contract name in its arguments standing for that deployment's address.
//!
//! Each step is mined from its sender and compared with the model: the receipt status, every log with its
//! emitter in order, the return data, and the positions written per account, from the opcode trace with the
//! stores of reverted frames dropped. A reverted step must log nothing and return no data. After every step the
//! model's accounting invariants must hold, and for each current deployment every getter and storage position
//! must agree with the model over the named accounts and contracts; for each token, the runtime's `balanceOf`
//! over those parties and every transfer party must sum to its `totalSupply`. Finally a set with a published
//! ABI gets the malformed and unknown calls of the single-contract runner. A set without one, such as a
//! hand-written Solidity reference, skips them: solc's decoder accepts trailing calldata.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;

use anyhow::{Context, Result, bail};
use num_bigint::BigUint;
use serde_json::{Map, Value, json};

use super::{Report, malformed, unknown_calls};
use crate::address::Address;
use crate::artifacts::{self, Published, published, require_profile, sha256_hex};
use crate::codegen::abi::{AbiFunction, keccak256};
use crate::contract::Runner;
use crate::oracle::world::{Kind, Outcome as Expected, World};
use crate::oracle::{Oracle, selector, word};
use crate::scenarios::{Deployments, Line, LineKind};
use crate::tools::anvil::{self, Gas, Log, Mined, Node, Outcome, ReadAnswer, ReadQuery, Trace};
use crate::tools::solc::{self, Profile};
use crate::wrapper::Wrapper;

/// The schema of the record `run_deployments` returns.
pub const DEPLOYMENTS_SCHEMA: &str = "barchan.deployments/2";

/// Stands for a creation's address in the model when the chain reports none, which only decides whether the
/// model expected the creation to succeed.
const UNCREATED: Address = Address([0xee; 20]);

/// One artifact set: what a `contract` line's set name deploys.
#[derive(Debug, Clone)]
pub struct ArtifactSet {
    pub creation: Vec<u8>,
    /// The runtime the creation must install.
    pub runtime: Vec<u8>,
    /// The published ABI, if any, for the malformed and unknown calls.
    pub functions: Option<Vec<AbiFunction>>,
    /// The model its `ORACLE` selects.
    pub kind: Kind,
    /// The solc settings the bytecode was compiled with. Every set of one run must share it (RFC 0025).
    pub profile: Profile,
}

impl ArtifactSet {
    /// Builds an artifact set from an already verified [`Published`] directory, under the model `oracle` selects.
    /// Its ABI must have every function the model needs, and its `build.json` must record `profile` (RFC 0025).
    pub fn from_published(p: Published, oracle: &Oracle, profile: Profile) -> Result<ArtifactSet> {
        let dir = &p.dir;
        require_profile(dir, p.profile, profile)?;
        let Some(Wrapper::Contract(plan)) = &p.wrapper else {
            bail!("{} has no contract plan; SCENARIOS apply only to an EVM.json version 2 contract", dir.display());
        };
        if plan.runner() != Runner::Scenarios {
            bail!("{} declares no state, events or constructor", dir.display());
        }
        let kind = Kind::of(oracle).with_context(|| dir.display().to_string())?;
        for signature in kind.signatures() {
            if !p.abi.functions.iter().any(|f| f.signature() == *signature) {
                bail!("{}: the contract has no `{signature}`, which its model needs", dir.display());
            }
        }
        let (creation, runtime, functions, profile) = (p.creation, p.runtime, Some(p.abi.functions), p.profile);
        Ok(ArtifactSet { creation, runtime, functions, kind, profile })
    }

    /// A published stateful contract plan in `dir`, under the model `oracle` selects. Its ABI must have every
    /// function the model needs, and its `build.json` must record the run's `profile` (RFC 0025).
    pub fn published(dir: &Path, oracle: &Oracle, profile: Profile) -> Result<ArtifactSet> {
        Self::from_published(published(dir)?, oracle, profile)
    }

    /// Bytecode from elsewhere, such as a hand-written Solidity reference compiled under `profile`, under the
    /// model `oracle` selects.
    pub fn bytecode(creation: Vec<u8>, runtime: Vec<u8>, oracle: &Oracle, profile: Profile) -> Result<ArtifactSet> {
        Ok(ArtifactSet { creation, runtime, functions: None, kind: Kind::of(oracle)?, profile })
    }
}

/// The state of a run: the model, each contract's current address and the transfer parties of each token.
struct Run<'a> {
    node: &'a Node,
    sets: &'a BTreeMap<String, ArtifactSet>,
    d: &'a Deployments,
    world: World,
    current: BTreeMap<String, Address>,
    holders: BTreeMap<Address, BTreeSet<[u8; 32]>>,
    transfer_topic: [u8; 32],
    total_supply_sel: Vec<u8>,
    balance_of_sel: Vec<u8>,
}

/// Runs `d` on a fresh node against the world model, with `sets` giving every set the file names. Returns
/// the report and a record of every transaction as observed, which the caller keeps only if every check passed.
pub fn run_deployments(
    sets: &BTreeMap<String, ArtifactSet>,
    anvil_path: &Path,
    d: &Deployments,
) -> Result<(Report, Value)> {
    let (report, record) = run_deployments_inner(sets, anvil_path, d, true)?;
    Ok((report, record.expect("record built when requested")))
}

/// Like [`run_deployments`], but omits constructing the JSON deployment record when the caller does not
/// request `--record`. Every on-chain transaction, trace, getter, supply and storage check still runs identically.
pub fn run_deployments_report(
    sets: &BTreeMap<String, ArtifactSet>,
    anvil_path: &Path,
    d: &Deployments,
) -> Result<Report> {
    let (report, _) = run_deployments_inner(sets, anvil_path, d, false)?;
    Ok(report)
}

fn run_deployments_inner(
    sets: &BTreeMap<String, ArtifactSet>,
    anvil_path: &Path,
    d: &Deployments,
    keep_record: bool,
) -> Result<(Report, Option<Value>)> {
    check_one_profile(sets)?;
    for (name, set) in &d.contracts {
        let Some(artifacts) = sets.get(set) else { bail!("contract `{name}` deploys set `{set}`, which is not given") };
        for line in d.steps.iter().filter(|l| l.contract == *name) {
            if let LineKind::Deploy(creation) = &line.kind {
                // A placeholder only checks arity and kinds here; the run reads the arguments again.
                d.creation_args(creation, artifacts.kind.constructor(), &|_| Some(UNCREATED))
                    .with_context(|| label(line))?;
            }
        }
    }
    let node = Node::start(anvil_path)?;
    let mut report = Report { passed: vec![], failed: vec![] };
    let mut r = Run {
        node: &node,
        sets,
        d,
        world: World::default(),
        current: BTreeMap::new(),
        holders: BTreeMap::new(),
        transfer_topic: keccak256(b"Transfer(address,address,uint256)"),
        total_supply_sel: selector("totalSupply()"),
        balance_of_sel: selector("balanceOf(address)"),
    };
    let mut steps = if keep_record { Vec::with_capacity(d.steps.len()) } else { vec![] };
    for line in &d.steps {
        let start = report.failed.len();
        let mut entry = keep_record.then(|| {
            json!({
                "line": line.line, "text": line.text, "contract": line.contract,
                "from": line.sender.to_string(), "value": line.value,
            })
        });
        match &line.kind {
            LineKind::Deploy(creation) => r.deploy(line, creation, entry.as_mut(), &mut report)?,
            LineKind::Call(words) => r.call(line, words, entry.as_mut(), &mut report)?,
        }
        if let Err(violation) = r.world.invariant() {
            report.check(format!("{}: the model's invariants hold", label(line)), false, || violation);
        }
        let storage_after = r.state(line, keep_record, &mut report)?;
        report.since(start, format!("{}: agrees with the model", label(line)), true);
        if let (Some(mut entry), Some(after)) = (entry, storage_after) {
            entry["storage_after"] = after;
            steps.push(entry);
        }
    }
    for (name, at) in &r.current {
        if let Some(functions) = &artifacts_of(sets, d, name).functions {
            let address = at.to_string();
            let cases: Vec<_> = functions.iter().flat_map(|entry| malformed(entry, 1)).collect();
            let calls: Vec<(&[u8], u64)> = cases.iter().map(|m| (m.data.as_slice(), m.value)).collect();
            let outcomes = node.call_batch(&address, &calls)?;
            for (m, got) in cases.iter().zip(outcomes) {
                report.check(
                    format!("{name}: {}: reverts with empty data", m.what),
                    got == Outcome::Reverted(vec![]),
                    || format!("{got:?}"),
                );
            }
            unknown_calls(&node, &address, functions, &mut report)?;
        }
    }
    let record = if keep_record {
        let digests: Map<String, Value> = sets
            .iter()
            .map(|(name, s)| {
                let mut digest = json!({
                    "creation_bytes": s.creation.len(),
                    "runtime_bytes": s.runtime.len(),
                    "creation_sha256": sha256_hex(&s.creation),
                    "runtime_sha256": sha256_hex(&s.runtime),
                });
                if let Some(name) = artifacts::recorded_profile(s.profile) {
                    digest["profile"] = name.into();
                }
                (name.clone(), digest)
            })
            .collect();
        Some(json!({
            "schema": DEPLOYMENTS_SCHEMA,
            "chain": { "id": node.chain_id()?, "hardfork": solc::EVM_VERSION, "anvil": anvil::VERSION },
            "sets": digests,
            "steps": steps,
        }))
    } else {
        None
    };
    Ok((report, record))
}

/// Fails if `sets` mix solc profiles: a run compares contracts built under one set of compiler settings.
fn check_one_profile(sets: &BTreeMap<String, ArtifactSet>) -> Result<()> {
    let mut by_profile = BTreeMap::<Profile, Vec<&str>>::new();
    for (name, set) in sets {
        by_profile.entry(set.profile).or_default().push(name);
    }
    if by_profile.len() > 1 {
        let groups: Vec<String> = by_profile.iter().map(|(p, names)| format!("{p}: {}", names.join(", "))).collect();
        bail!("the artifact sets mix solc profiles ({}); build every set with the same --profile", groups.join("; "));
    }
    Ok(())
}

impl Run<'_> {
    fn set(&self, line: &Line) -> &ArtifactSet {
        artifacts_of(self.sets, self.d, &line.contract)
    }

    /// Mines one creation and checks it against the model. A successful one becomes its contract's current
    /// deployment; a failed one leaves the previous one current.
    fn deploy(
        &mut self,
        line: &Line,
        creation: &crate::scenarios::Creation,
        entry: Option<&mut Value>,
        report: &mut Report,
    ) -> Result<()> {
        let name = &label(line);
        let set = self.set(line);
        let current = &self.current;
        let args = self
            .d
            .creation_args(creation, set.kind.constructor(), &|n| current.get(n).copied())
            .with_context(|| name.clone())?;
        let created = self.node.create_from(&line.sender, &[set.creation.as_slice(), &args].concat(), line.value)?;
        let trace = self.node.trace(&created.mined.hash)?;
        let address = created.address.as_deref().map(Address::parse).transpose()?;
        if let Some(entry) = entry {
            entry["kind"] = "deploy".into();
            entry["args"] = hex_of(&args).into();
            entry["address"] = created.address.clone().map_or(Value::Null, Value::from);
            let gas = trace.gas(&created.mined, created.code.len())?;
            record_tx(&created.mined, &trace, gas, address.unwrap_or(UNCREATED), entry);
        }
        let expected = self.world.deploy(set.kind, address.unwrap_or(UNCREATED), &args, line.value);
        match (expected, address) {
            (Some((next, out)), Some(at)) => {
                report.check(format!("{name}: installs the expected runtime"), created.code == set.runtime, || {
                    format!("installed {} bytes", created.code.len())
                });
                check_outcome(at, &created.mined, &trace, &out, None, name, report);
                self.world = next;
                self.current.insert(line.contract.clone(), at);
                self.note_holders(&created.mined.logs);
            }
            (None, None) => {
                report.check(format!("{name}: creation fails and logs nothing"), created.mined.logs.is_empty(), || {
                    format!("logs {:?}", created.mined.logs)
                });
            }
            (expected, _) => report.check(format!("{name}: creation status"), false, || {
                format!("model expects success {}, receipt success {}", expected.is_some(), created.mined.success)
            }),
        }
        Ok(())
    }

    /// Mines one call and checks it against the model, which advances only if the call succeeds.
    fn call(&mut self, line: &Line, words: &[String], entry: Option<&mut Value>, report: &mut Report) -> Result<()> {
        let name = &label(line);
        let Some(to) = self.current.get(&line.contract).copied() else {
            bail!("{name}: `{}` is not deployed", line.contract)
        };
        let current = &self.current;
        let action = self.d.action(words, &|n| current.get(n).copied()).with_context(|| name.clone())?;
        let expected = self.world.call(to, line.sender, &action, line.value)?;
        let data = action.calldata().expect("a call, not a deployment");
        let mined = self.node.transact_from(&line.sender, &to.to_string(), &data, line.value)?;
        let trace = self.node.trace(&mined.hash)?;
        if let Some(entry) = entry {
            entry["kind"] = "call".into();
            entry["to"] = to.to_string().into();
            entry["data"] = hex_of(&data).into();
            record_tx(&mined, &trace, trace.gas(&mined, 0)?, to, entry);
        }
        match expected {
            Some((next, out)) => {
                check_outcome(to, &mined, &trace, &out, Some(&out.output), name, report);
                self.world = next;
                self.note_holders(&mined.logs);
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

    /// Adds the parties of every `Transfer` in `logs` to its emitter's holders.
    fn note_holders(&mut self, logs: &[Log]) {
        for log in logs.iter().filter(|l| l.topics.len() == 3 && l.topics[0] == self.transfer_topic) {
            self.holders.entry(log.address).or_default().extend(&log.topics[1..]);
        }
    }

    /// The named accounts and the current deployments, by name.
    fn parties(&self) -> Vec<(String, Address)> {
        let mut parties = self.d.accounts.clone();
        parties.extend(self.current.iter().map(|(n, a)| (n.clone(), *a)));
        parties
    }

    /// Checks every current deployment's getters and positions against the model using a single batched
    /// JSON-RPC sweep, and returns the words at those positions when `keep_record` is set.
    fn state(&self, line: &Line, keep_record: bool, report: &mut Report) -> Result<Option<Value>> {
        let name = label(line);
        let parties = self.parties();
        struct ContractPlan {
            contract: String,
            address: String,
            getters: Vec<(String, Vec<u8>, Option<Vec<u8>>)>,
            is_token: bool,
            supply_calls: Vec<Vec<u8>>,
            positions: Vec<(String, [u8; 32], BigUint)>,
        }
        let mut plans = Vec::with_capacity(self.current.len());
        for (contract, at) in &self.current {
            let address = at.to_string();
            let getters = self.world.getters(at, &parties);
            let is_token = self.world.kind(at).is_some_and(|k| k.is_token());
            let mut supply_calls = vec![];
            if is_token {
                let mut seen: BTreeSet<&[u8]> = getters.iter().map(|(_, data, _)| data.as_slice()).collect();
                if seen.insert(self.total_supply_sel.as_slice()) {
                    supply_calls.push(self.total_supply_sel.clone());
                }
                let mut holders = self.holders.get(at).cloned().unwrap_or_default();
                holders.extend(parties.iter().map(|(_, a)| a.word()));
                for holder in holders {
                    let call_data = [self.balance_of_sel.as_slice(), &holder].concat();
                    if !seen.contains(call_data.as_slice()) {
                        supply_calls.push(call_data);
                    }
                }
            }
            let positions = self.world.positions(at, &parties);
            plans.push(ContractPlan {
                contract: contract.clone(),
                address,
                getters,
                is_token,
                supply_calls,
                positions,
            });
        }

        let mut queries = vec![];
        for p in &plans {
            for (_, data, _) in &p.getters {
                queries.push(ReadQuery::Call { to: &p.address, data, value_wei: 0 });
            }
            for data in &p.supply_calls {
                queries.push(ReadQuery::Call { to: &p.address, data, value_wei: 0 });
            }
            for (_, position, _) in &p.positions {
                queries.push(ReadQuery::Storage { address: &p.address, slot: *position });
            }
        }
        let mut answers = self.node.read_batch(&queries)?.into_iter();
        let mut after = keep_record.then(Map::new);

        for (p, (_, at)) in plans.iter().zip(&self.current) {
            let mut observed: HashMap<&[u8], Option<BigUint>> = HashMap::new();
            for (what, data, want) in &p.getters {
                let ReadAnswer::Call(got) = answers.next().expect("answer per query") else {
                    unreachable!("getter query returns call answer");
                };
                if p.is_token {
                    let val = match &got {
                        Outcome::Returned(w) if w.len() == 32 => Some(BigUint::from_bytes_be(w)),
                        _ => None,
                    };
                    observed.insert(data.as_slice(), val);
                }
                let want = want.clone().map_or(Outcome::Reverted(vec![]), Outcome::Returned);
                report.check(format!("{name}: {}.{}", p.contract, what), got == want, || {
                    format!("got {got:?}, want {want:?}")
                });
            }
            for data in &p.supply_calls {
                let ReadAnswer::Call(got) = answers.next().expect("answer per query") else {
                    unreachable!("supply query returns call answer");
                };
                let val = match &got {
                    Outcome::Returned(w) if w.len() == 32 => Some(BigUint::from_bytes_be(w)),
                    _ => None,
                };
                observed.insert(data.as_slice(), val);
            }
            if p.is_token {
                let supply = observed.get(self.total_supply_sel.as_slice()).cloned().flatten();
                let mut holders = self.holders.get(at).cloned().unwrap_or_default();
                holders.extend(parties.iter().map(|(_, a)| a.word()));
                let mut sum = Some(BigUint::ZERO);
                for holder in &holders {
                    let call_data = [self.balance_of_sel.as_slice(), holder].concat();
                    let balance = observed.get(call_data.as_slice()).cloned().flatten();
                    sum = sum.zip(balance).map(|(s, b)| s + b);
                }
                report.check(
                    format!("{name}: {}: the runtime's balances of the parties sum to its totalSupply", p.contract),
                    supply.is_some() && supply == sum,
                    || format!("balanceOf sums to {sum:?}, totalSupply is {supply:?}"),
                );
            }
            // `words` keys each value by position and `state` by meaning, which two storage layouts share.
            let mut words = keep_record.then(|| (Map::new(), Map::new()));
            for (what, position, want) in &p.positions {
                let ReadAnswer::Storage(got) = answers.next().expect("answer per query") else {
                    unreachable!("position query returns storage answer");
                };
                let want = word(want).expect("a word");
                report.check(format!("{name}: {}.{}", p.contract, what), got == want, || hex_of(&got));
                if let Some((words, state)) = words.as_mut() {
                    words.insert(hex_of(position), hex_of(&got).into());
                    state.insert(what.clone(), hex_of(&got).into());
                }
            }
            if let (Some(after), Some((words, state))) = (after.as_mut(), words) {
                after.insert(p.contract.clone(), json!({ "address": p.address, "words": words, "state": state }));
            }
        }
        Ok(after.map(Value::Object))
    }
}

/// The artifact set of the declared `contract`, which `run_deployments` checked is given.
fn artifacts_of<'a>(sets: &'a BTreeMap<String, ArtifactSet>, d: &Deployments, contract: &str) -> &'a ArtifactSet {
    &sets[d.set(contract).expect("a declared contract")]
}

/// How a report names a step: its line and text.
fn label(line: &Line) -> String {
    format!("SCENARIOS line {} `{}`", line.line, line.text)
}

/// The committed stores of `trace` by the account they wrote, with the transaction's own frame at `top`.
pub(crate) fn written(trace: &Trace, top: Address) -> BTreeMap<Address, Vec<[u8; 32]>> {
    let mut out: BTreeMap<Address, Vec<[u8; 32]>> = BTreeMap::new();
    for c in &trace.committed {
        out.entry(c.owner.unwrap_or(top)).or_default().push(c.store.slot);
    }
    out.values_mut().for_each(|slots| slots.sort());
    out
}

/// Records what a mined transaction did: its hash, status, receipt gas, gas before refunds, refund, return data,
/// logs and committed writes by account.
fn record_tx(mined: &Mined, trace: &Trace, gas: Gas, top: Address, entry: &mut Value) {
    entry["hash"] = mined.hash.clone().into();
    entry["status"] = u8::from(mined.success).into();
    entry["gas_used"] = mined.gas_used.into();
    entry["gas_gross"] = gas.gross.into();
    entry["gas_refund"] = gas.refund.into();
    entry["gas_by_work"] = gas.spent.json();
    entry["output"] = hex_of(&trace.output).into();
    entry["logs"] = mined
        .logs
        .iter()
        .map(|l| {
            let topics: Vec<String> = l.topics.iter().map(|t| hex_of(t)).collect();
            json!({ "address": l.address.to_string(), "topics": topics, "data": hex_of(&l.data) })
        })
        .collect();
    entry["writes"] = trace
        .committed
        .iter()
        .map(|c| {
            let owner = c.owner.unwrap_or(top).to_string();
            json!({ "address": owner, "slot": hex_of(&c.store.slot), "value": hex_of(&c.store.value) })
        })
        .collect();
}

/// Checks a successful transaction's receipt, logs with their emitters and written positions per account
/// against `out`, and its return data against `output` if given.
fn check_outcome(
    top: Address,
    mined: &Mined,
    trace: &Trace,
    out: &Expected,
    output: Option<&[u8]>,
    name: &str,
    report: &mut Report,
) {
    report.check(format!("{name}: succeeds"), mined.success, || "the receipt has status 0".into());
    let want: Vec<Log> = out
        .logs
        .iter()
        .map(|(address, l)| Log { address: *address, topics: l.topics.clone(), data: l.data.clone() })
        .collect();
    report.check(format!("{name}: emits exactly the model's logs"), mined.logs == want, || {
        format!("got {:?}, want {want:?}", mined.logs)
    });
    let got = written(trace, top);
    report.check(format!("{name}: writes exactly the model's positions"), got == out.writes, || {
        let show = |m: &BTreeMap<Address, Vec<[u8; 32]>>| {
            m.iter()
                .map(|(a, v)| format!("{a}: [{}]", v.iter().map(hex::encode).collect::<Vec<_>>().join(", ")))
                .collect::<Vec<_>>()
                .join("; ")
        };
        format!("wrote {}, want {}", show(&got), show(&out.writes))
    });
    if let Some(output) = output {
        report.check(format!("{name}: returns the model's data"), trace.output == output, || hex_of(&trace.output));
    }
}

/// Bytes as a `0x`-prefixed hex string.
fn hex_of(b: &[u8]) -> String {
    format!("0x{}", hex::encode(b))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_run_rejects_sets_that_mix_profiles() {
        let oracle = Oracle::parse("token supply 0 balances 1 allowances 2").unwrap();
        let set = |profile| ArtifactSet::bytecode(vec![0], vec![0], &oracle, profile).unwrap();
        for p in Profile::ALL {
            let same = BTreeMap::from([("a".to_owned(), set(p)), ("b".to_owned(), set(p))]);
            check_one_profile(&same).unwrap();
        }
        let mixed = BTreeMap::from([
            ("pool".to_owned(), set(Profile::Optimized)),
            ("token".to_owned(), set(Profile::Default)),
            ("token_alt".to_owned(), set(Profile::Optimized)),
        ]);
        let err = check_one_profile(&mixed).unwrap_err().to_string();
        assert!(err.contains("default: token; optimized: pool, token_alt"), "{err}");
    }
}
