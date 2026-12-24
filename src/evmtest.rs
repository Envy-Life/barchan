//! Runs a published artifact directory on a disposable Anvil node: the pure call matrix (RFC 0001) for every
//! exported function, a wrapper's matrix (`storage`, RFC 0002; `caller`, RFC 0003), a contract plan's
//! vectors (`plan`, RFC 0010), a stateful plan's scenarios (`ledger`, RFC 0006) or the scenarios of several
//! contracts that call one another (`deployments`, RFC 0018).

mod caller;
pub mod deployments;
pub mod plan;
mod stateful;
mod storage;

use std::path::Path;

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};

use crate::artifacts::{self, Published, sha256_hex};
use crate::codegen::abi::{AbiFunction, AbiType, word};
use crate::contract::Runner;
use crate::mir::interp::interpret;
use crate::mir::ir::Function;
use crate::oracle::Oracle;
use crate::scenarios::Scenarios;
use crate::tools::anvil::{self, Node, Outcome};
use crate::tools::solc;
use crate::vectors::Vectors;
use crate::wrapper::Wrapper;

pub use caller::forwarder_creation;
pub use deployments::{ArtifactSet, DEPLOYMENTS_SCHEMA, run_deployments, run_deployments_report};

/// Parameter types at most this wide are tested on every value.
const EXHAUSTIVE_BITS: u16 = 16;

/// The schema of the deployment record that `test --record` writes (RFC 0006, D9).
const DEPLOYMENT_SCHEMA: &str = "barchan.deployment/1";

pub struct Report {
    pub passed: Vec<String>,
    pub failed: Vec<String>,
}

impl Report {
    fn check(&mut self, name: String, ok: bool, detail: impl FnOnce() -> String) {
        if ok { self.passed.push(name) } else { self.failed.push(format!("{name}: {}", detail())) }
    }

    /// Passes `name` when `ok` holds and no failure was recorded since `start` (a `failed.len()`). The
    /// individual failures are already listed.
    fn since(&mut self, start: usize, name: String, ok: bool) {
        let clean = self.failed.len() == start;
        self.check(name, clean && ok, || "see the failures above".to_owned());
    }
}

/// RFC 0010: tests a contract plan's endpoints on `vectors` against the oracle's word models. `host` holds
/// Rattle's host run of the plan's items.
pub fn run_contract(
    p: &Published,
    anvil: &Path,
    oracle: &Oracle,
    vectors: &Vectors,
    host: Option<&[plan::HostRows]>,
) -> Result<Report> {
    let Some(Wrapper::Contract(contract)) = &p.wrapper else {
        bail!("{} has no contract plan; VECTORS apply only to an EVM.json version 2 contract", p.dir.display());
    };
    plan::testable(contract).with_context(|| format!("{} cannot be tested with VECTORS", p.dir.display()))?;
    let node = Node::start_without_tracing(anvil)?;
    let mut report = Report { passed: vec![], failed: vec![] };
    let Some(address) = deploy(&node, p, &mut report)? else { return Ok(report) };
    let c = plan::Context {
        node: &node,
        address: &address,
        export: &p.export,
        abi: &p.abi.functions,
        plan: contract,
        oracle,
        vectors,
    };
    plan::run(&c, host, &mut report)?;
    unknown_calls(&node, &address, &p.abi.functions, &mut report)?;
    Ok(report)
}

/// RFC 0006: runs a stateful contract plan's `SCENARIOS` against the oracle's stateful model (`ledger`,
/// RFC 0007's `token` or RFC 0017's `managed`) on mined transactions. Each `deploy` line creates a fresh
/// contract from the published creation code. Returns the report and the deployment record (D9), which the
/// caller keeps only if every check passed.
pub fn run_scenarios(p: &Published, anvil: &Path, oracle: &Oracle, scenarios: &Scenarios) -> Result<(Report, Value)> {
    let (report, record) = run_scenarios_inner(p, anvil, oracle, scenarios, true)?;
    Ok((report, record.expect("record built when requested")))
}

/// Like [`run_scenarios`], but skips building the JSON deployment record when the caller does not request
/// `--record`. Every on-chain transaction, trace, getter, supply and storage check still runs identically.
pub fn run_scenarios_report(p: &Published, anvil: &Path, oracle: &Oracle, scenarios: &Scenarios) -> Result<Report> {
    let (report, _) = run_scenarios_inner(p, anvil, oracle, scenarios, false)?;
    Ok(report)
}

fn run_scenarios_inner(
    p: &Published,
    anvil: &Path,
    oracle: &Oracle,
    scenarios: &Scenarios,
    keep_record: bool,
) -> Result<(Report, Option<Value>)> {
    let Some(Wrapper::Contract(plan)) = &p.wrapper else {
        bail!("{} has no contract plan; SCENARIOS apply only to an EVM.json version 2 contract", p.dir.display());
    };
    if plan.runner() != Runner::Scenarios {
        bail!("{} declares no state, events or constructor; test it with VECTORS", p.dir.display());
    }
    let node = Node::start(anvil)?;
    let mut report = Report { passed: vec![], failed: vec![] };
    let steps = match (oracle.ledger(), oracle.token(), oracle.managed()) {
        (Some(model), None, None) => stateful::run(&node, p, &model, scenarios, keep_record, &mut report)?,
        (None, Some(model), None) => stateful::run(&node, p, &model, scenarios, keep_record, &mut report)?,
        (None, None, Some(model)) => stateful::run(&node, p, &model, scenarios, keep_record, &mut report)?,
        (None, None, None) => {
            bail!("the oracle does not select a stateful model such as `ledger`, `token` or `managed`")
        }
        _ => bail!("the oracle selects more than one of `ledger`, `token` and `managed`; a contract has one model"),
    };
    let record = if keep_record {
        let mut artifacts = json!({
            "build_json_sha256": p.build_json_sha256(),
            "creation_sha256": sha256_hex(&p.creation),
            "runtime_sha256": sha256_hex(&p.runtime),
        });
        if let Some(name) = artifacts::recorded_profile(p.profile) {
            artifacts["profile"] = name.into();
        }
        Some(json!({
            "schema": DEPLOYMENT_SCHEMA,
            "chain": { "id": node.chain_id()?, "hardfork": solc::EVM_VERSION, "anvil": anvil::VERSION },
            "artifacts": artifacts,
            "steps": steps,
        }))
    } else {
        None
    };
    Ok((report, record))
}

/// `oracle` must list exactly the exported functions, by their source names. `host`, if given, holds what
/// Rattle's interpreter returned for each function (in export order) on the inputs `0..host[i].len()`, its
/// guard's domain; inputs past it were never given to the Rattle function, and must revert on the chain.
pub fn run(p: &Published, anvil: &Path, oracle: &Oracle, host: Option<&[Vec<u128>]>) -> Result<Report> {
    let export = &p.export;
    if let Some(Wrapper::Contract(_)) = &p.wrapper {
        bail!("{} holds a contract plan (RFC 0010); test it on a VECTORS file", p.dir.display());
    }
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

    let node = if p.wrapper.is_none() { Node::start_without_tracing(anvil)? } else { Node::start(anvil)? };
    let mut report = Report { passed: vec![], failed: vec![] };
    let Some(address) = deploy(&node, p, &mut report)? else { return Ok(report) };

    match &p.wrapper {
        None => {
            for entry in &p.abi.functions {
                let i = export.functions.iter().position(|f| Some(f.item_id) == entry.source);
                let i = i.expect("a pure endpoint has its function");
                let (f, host) = (&export.functions[i], host.map(|h| h[i].as_slice()));
                function_matrix(&node, &address, f, entry, oracle, host, &mut report)?;
            }
        }
        Some(Wrapper::StoredCounter(c)) => {
            let host = host.map(|h| h[0].as_slice());
            storage::run(&node, &address, p, c, oracle, host, &mut report)?;
        }
        Some(Wrapper::Caller(c)) => {
            let host = host.map(|h| h[0].as_slice());
            caller::run(&node, &address, p, c, oracle, host, &mut report)?;
        }
        Some(Wrapper::Contract(_)) => unreachable!("rejected above"),
    }
    unknown_calls(&node, &address, &p.abi.functions, &mut report)?;
    Ok(report)
}

/// Calls that match no entry must revert with empty data.
fn unknown_calls(node: &Node, address: &str, functions: &[AbiFunction], report: &mut Report) -> Result<()> {
    let selectors: Vec<[u8; 4]> = functions.iter().map(AbiFunction::selector).collect();
    let unknown = (0u32..).map(u32::to_be_bytes).find(|s| !selectors.contains(s)).expect("a free selector");
    let unknown_call = [&unknown[..], &[0u8; 32]].concat();
    let cases =
        [("an unknown selector", unknown_call), ("empty calldata", vec![]), ("three bytes of calldata", vec![0xff; 3])];
    let calls: Vec<(&[u8], u64)> = cases.iter().map(|(_, data)| (data.as_slice(), 0)).collect();
    let outcomes = node.call_batch(address, &calls)?;
    for ((name, _), got) in cases.iter().zip(outcomes) {
        report.check(format!("{name} reverts with empty data"), got == Outcome::Reverted(vec![]), || {
            format!("got {got:?}")
        });
    }
    Ok(())
}

/// Deploys the creation code and checks the installed runtime before any other transaction. Returns the
/// address, or `None` after recording a mismatch.
fn deploy(node: &Node, p: &Published, report: &mut Report) -> Result<Option<String>> {
    let (address, installed) = node.deploy(&p.creation)?;
    let ok = installed == p.runtime;
    report
        .check("deployment installs the expected runtime".into(), ok, || format!("got 0x{}", hex::encode(&installed)));
    Ok(ok.then_some(address))
}

/// What `f` must return for `x`, or `None` where it must revert. The translator's interpreter, the independent
/// oracle (looked up by `f`'s source name, with results up to `result_max`) and, if given, Rattle's host run must
/// all agree; otherwise the error describes each model's answer. `host` covers the inputs `0..host.len()`.
fn expected(
    f: &Function,
    oracle: &Oracle,
    result_max: u128,
    host: Option<&[u128]>,
    x: u128,
) -> Result<Option<u128>, String> {
    let model = interpret(f, &[x]);
    let independent = oracle.eval(f.name(), result_max, x);
    let rattle = host.map(|h| usize::try_from(x).ok().and_then(|i| h.get(i)).copied());
    if model != independent || rattle.is_some_and(|r| r != model) {
        let told = |answer: Option<u128>| answer.map_or("a revert".to_owned(), |v| v.to_string());
        let rattle = rattle.map(|r| format!(", Rattle's {}", told(r))).unwrap_or_default();
        return Err(format!(
            "`ORACLE` expects {}, the translator's interpreter gives {}{rattle}",
            told(independent),
            told(model)
        ));
    }
    Ok(model)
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
    let ([AbiType::Int(param)], [AbiType::Int(ret)]) = (entry.params.as_slice(), entry.outputs.as_slice()) else {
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
    let mut pending = vec![];
    for x in inputs(max, param.bits) {
        let model = match expected(f, oracle, result_max, host, x) {
            Ok(model) => model,
            Err(detail) => {
                report.check(format!("models agree on {name}({x})"), false, || detail);
                continue;
            }
        };
        pending.push((x, model, calldata(word(x))));
    }
    let calls: Vec<(&[u8], u64)> = pending.iter().map(|(_, _, data)| (data.as_slice(), 0)).collect();
    let outcomes = node.call_batch(address, &calls)?;
    for ((x, model, _), got) in pending.into_iter().zip(outcomes) {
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
    let cases = malformed(entry, 0);
    let calls: Vec<(&[u8], u64)> = cases.iter().map(|m| (m.data.as_slice(), m.value)).collect();
    let outcomes = node.call_batch(address, &calls)?;
    for (m, got) in cases.iter().zip(outcomes) {
        report.check(format!("{} reverts with empty data", m.what), got == Outcome::Reverted(vec![]), || {
            format!("got {got:?}")
        });
    }
    Ok(())
}

/// A call to one endpoint outside the calling convention. It must revert with empty data and change nothing.
pub(super) struct Malformed {
    /// The endpoint's name and what is wrong with the call.
    pub what: String,
    pub data: Vec<u8>,
    /// The call value in wei.
    pub value: u64,
}

/// The malformed calls that every matrix sends to `entry`, derived from its ABI: a call carrying one wei, one
/// byte short and one with a trailing byte, and for an entry with parameters, the selector alone and, for each
/// argument in turn, words that its type rejects: for an integer, one with a nonzero high byte and one just past
/// its maximum; for a `bool`, 2 and a nonzero high byte; for an address, a nonzero byte above its 20 bytes. Every
/// `uint256` word is valid. Every other argument word of the well-formed call they start from is `arg`. Cases for
/// the first argument keep their plain names; later ones name the argument. Each matrix sends them with its own
/// call and adds its own cases.
pub(super) fn malformed(entry: &AbiFunction, arg: u128) -> Vec<Malformed> {
    let selector = entry.selector();
    let with = |at: usize, bad: [u8; 32]| {
        let words = (0..entry.params.len()).flat_map(|i| if i == at { bad } else { word(arg) });
        selector.iter().copied().chain(words).collect::<Vec<u8>>()
    };
    let good = with(usize::MAX, word(arg));
    let case =
        |what: &str, data: Vec<u8>, value: u64| Malformed { what: format!("{}: {what}", entry.name), data, value };
    let mut out = vec![];
    for (i, param) in entry.params.iter().enumerate() {
        let name = |what: &str| if i == 0 { what.to_owned() } else { format!("{what} (argument {})", i + 1) };
        let mut high = word(1);
        high[0] = 1;
        match param {
            AbiType::Int(t) => {
                if let Some(past) = t.max_unsigned().checked_add(1) {
                    out.push(case(&name("argument word one past the type's maximum"), with(i, word(past)), 0));
                }
                out.push(case(&name("argument word with a nonzero high byte"), with(i, high), 0));
            }
            AbiType::Bool => {
                out.push(case(&name("a bool argument of 2"), with(i, word(2)), 0));
                out.push(case(&name("argument word with a nonzero high byte"), with(i, high), 0));
            }
            AbiType::Address => {
                let mut dirty = word(1);
                dirty[11] = 1;
                out.push(case(&name("an address argument with a dirty high byte"), with(i, dirty), 0));
            }
            AbiType::Uint256 => {}
        }
    }
    if !entry.params.is_empty() {
        out.push(case("the selector alone", selector.to_vec(), 0));
    }
    out.push(case("calldata one byte short", good[..good.len() - 1].to_vec(), 0));
    out.push(case("calldata with a trailing byte", [&good[..], &[0u8]].concat(), 0));
    out.push(case("a call carrying one wei", good, 1));
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::export;
    use crate::mir::ir::IntTy;

    #[test]
    fn expected_needs_every_model_to_agree() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/real-counter.txt");
        let export = export::parse(&std::fs::read_to_string(path).unwrap()).unwrap();
        let f = &export.functions[0];
        let max = IntTy::U8.max_unsigned();
        let add = |k: u32| Oracle::parse(&format!("increment add {k}")).unwrap();
        let host: Vec<u128> = (1..=255).collect();
        assert_eq!(expected(f, &add(1), max, None, 41), Ok(Some(42)));
        assert_eq!(expected(f, &add(1), max, Some(&host), 41), Ok(Some(42)));
        assert_eq!(expected(f, &add(1), max, Some(&host), 255), Ok(None), "past the host run, all revert");
        let err = expected(f, &add(2), max, None, 41).unwrap_err();
        assert!(err.contains("`ORACLE` expects 43, the translator's interpreter gives 42"), "{err}");
        let mut wrong = host.clone();
        wrong[41] = 7;
        let err = expected(f, &add(1), max, Some(&wrong), 41).unwrap_err();
        assert!(err.contains("Rattle's 7"), "{err}");
    }

    #[test]
    fn malformed_calls_follow_the_abi() {
        use crate::codegen::abi::Mutability;
        let endpoint = |params: Vec<AbiType>| AbiFunction {
            name: "f".into(),
            params,
            outputs: vec![],
            mutability: Mutability::Nonpayable,
            source: None,
        };
        let step = endpoint(vec![IntTy::U8.into()]);
        let s = step.selector();
        let call = |w: [u8; 32]| [&s[..], &w[..]].concat();
        let mut high = word(1);
        high[0] = 1;
        let got: Vec<(String, Vec<u8>, u64)> =
            malformed(&step, 41).into_iter().map(|m| (m.what, m.data, m.value)).collect();
        let good = call(word(41));
        let want = [
            ("f: argument word one past the type's maximum", call(word(256)), 0),
            ("f: argument word with a nonzero high byte", call(high), 0),
            ("f: the selector alone", s.to_vec(), 0),
            ("f: calldata one byte short", good[..35].to_vec(), 0),
            ("f: calldata with a trailing byte", [&good[..], &[0]].concat(), 0),
            ("f: a call carrying one wei", good.clone(), 1),
        ]
        .map(|(w, d, v)| (w.to_owned(), d, v));
        assert_eq!(got, want);
        // Every argument is checked, not only the first: a `uint64` after a `uint256`.
        let div = endpoint(vec![AbiType::Uint256, IntTy::U64.into()]);
        let s = div.selector();
        let got: Vec<(String, Vec<u8>)> = malformed(&div, 7).into_iter().map(|m| (m.what, m.data)).take(2).collect();
        let past = [&s[..], &word(7)[..], &word(1 << 64)[..]].concat();
        let dirty = [&s[..], &word(7)[..], &high[..]].concat();
        let want = [
            ("f: argument word one past the type's maximum (argument 2)", past),
            ("f: argument word with a nonzero high byte (argument 2)", dirty),
        ]
        .map(|(w, d)| (w.to_owned(), d));
        assert_eq!(got, want);
        let get = endpoint(vec![]);
        let s = get.selector();
        let got: Vec<(Vec<u8>, u64)> = malformed(&get, 0).into_iter().map(|m| (m.data, m.value)).collect();
        assert_eq!(got, [(s[..3].to_vec(), 0), ([&s[..], &[0]].concat(), 0), (s.to_vec(), 1)]);
    }
}
