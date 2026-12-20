//! RFC 0007: the token's independent fixtures.
//!
//! `tests/fixtures/token/` holds the ABI and event vectors, hand-derived call sequences and a Solidity
//! reference token. None of them is compiler output. The tests that need the pinned solc read it from
//! `RATTLE_EVM_SOLC` and are ignored by default.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

use num_bigint::BigUint;
use serde_json::Value;

use rattle_evm::address::Address;
use rattle_evm::codegen;
use rattle_evm::codegen::abi::keccak256;
use rattle_evm::evmtest::{self, Report};
use rattle_evm::oracle::Oracle;
use rattle_evm::oracle::token::{self, Call, Event, MAX, Step, Token};
use rattle_evm::scenarios::{Action, Scenarios};
use rattle_evm::tools::anvil::{Node, Outcome};
use rattle_evm::word::to_word;

use common::{load, publish, swap_bytecode, tools, wrapper};

/// The real export of `rattle/examples/token`, whose items both token plans call.
const EXPORT: &str = "token/real-token";

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/token").join(name)
}

fn json(name: &str) -> Value {
    serde_json::from_str(&std::fs::read_to_string(fixture(name)).unwrap()).unwrap()
}

fn hex_of(bytes: &[u8]) -> String {
    format!("0x{}", hex::encode(bytes))
}

/// `(signature, recorded hash)` for every function selector and event topic in `abi.json`.
fn recorded() -> Vec<(String, String)> {
    let abi = json("abi.json");
    let pairs = |key: &str, field: &str| -> Vec<(String, String)> {
        abi[key]
            .as_array()
            .unwrap()
            .iter()
            .map(|e| (e["signature"].as_str().unwrap().to_owned(), e[field].as_str().unwrap().to_owned()))
            .collect()
    };
    [pairs("functions", "selector"), pairs("events", "topic0")].concat()
}

#[test]
fn the_vectors_cover_the_required_interface() {
    let names: Vec<String> = recorded().into_iter().map(|(s, _)| s).collect();
    for want in [
        "totalSupply()",
        "balanceOf(address)",
        "allowance(address,address)",
        "transfer(address,uint256)",
        "approve(address,uint256)",
        "transferFrom(address,address,uint256)",
        "Transfer(address,address,uint256)",
        "Approval(address,address,uint256)",
    ] {
        assert_eq!(names.iter().filter(|n| *n == want).count(), 1, "{want} is listed once");
    }
    assert_eq!(names.len(), 8, "no extra entries");
}

/// The recorded values came from `cast`. The crate's Keccak must agree, or every derived selector is wrong.
#[test]
fn the_crate_keccak_agrees_with_the_vectors() {
    for (signature, want) in recorded() {
        let hash = keccak256(signature.as_bytes());
        let got = if signature.starts_with(char::is_uppercase) { hex_of(&hash) } else { hex_of(&hash[..4]) };
        assert_eq!(got, want, "{signature}");
    }
}

/// The sequences name only declared accounts, known calls and decimal amounts, and every step states its
/// outcome. A malformed step would otherwise be skipped silently by a runner.
#[test]
fn the_sequences_are_well_formed() {
    let s = json("sequences.json");
    assert_eq!(s["version"], 1);
    let accounts = s["accounts"].as_object().unwrap();
    let account = |v: &Value| assert!(accounts.contains_key(v.as_str().unwrap()), "unknown account {v}");
    let amount = |v: &Value| {
        let t = v.as_str().unwrap();
        assert!(!t.is_empty() && t.bytes().all(|b| b.is_ascii_digit()), "not a decimal amount: {v}");
    };
    let state = |step: &Value| {
        for (who, value) in step["balances"].as_object().unwrap() {
            account(&Value::String(who.clone()));
            amount(value);
        }
        for entry in step["allowances"].as_array().unwrap() {
            account(&entry[0]);
            account(&entry[1]);
            amount(&entry[2]);
        }
    };
    for seq in s["sequences"].as_array().unwrap() {
        account(&seq["deploy"]["holder"]);
        amount(&seq["deploy"]["supply"]);
        state(&seq["after_deploy"]);
        for step in seq["steps"].as_array().unwrap() {
            account(&step["from"]);
            let args = step["args"].as_array().unwrap();
            let arity = match step["call"].as_str().unwrap() {
                "transfer" | "approve" => 2,
                "transferFrom" => 3,
                other => panic!("unknown call {other}"),
            };
            assert_eq!(args.len(), arity, "{step}");
            args[..arity - 1].iter().for_each(account);
            amount(&args[arity - 1]);
            let reverts = step["revert"] == true;
            assert_eq!(reverts, step["logs"].is_null(), "a step either reverts or lists its logs: {step}");
            state(step);
        }
    }
}

/// solc derives the same selectors and topics from the reference token, so it implements the vectors.
#[test]
#[ignore = "needs the pinned solc in RATTLE_EVM_SOLC"]
fn the_reference_token_has_the_recorded_interface() {
    let solc = std::env::var_os("RATTLE_EVM_SOLC").expect("RATTLE_EVM_SOLC");
    let out = Command::new(solc).arg("--hashes").arg(fixture("ReferenceToken.sol")).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let listing = String::from_utf8(out.stdout).unwrap();
    let mut listed: Vec<String> = listing
        .lines()
        .filter_map(|l| l.split_once(": "))
        .map(|(hash, signature)| format!("{signature} 0x{hash}"))
        .collect();
    let mut want: Vec<String> = recorded().into_iter().map(|(s, h)| format!("{s} {h}")).collect();
    listed.sort();
    want.sort();
    assert_eq!(listed, want);
}

fn amount(v: &Value) -> BigUint {
    v.as_str().unwrap().parse().unwrap()
}

/// Parses one recorded log, `[name, address, address, amount]`.
fn event(accounts: &dyn Fn(&Value) -> Address, log: &Value) -> Event {
    let (x, y, value) = (accounts(&log[1]), accounts(&log[2]), amount(&log[3]));
    match log[0].as_str().unwrap() {
        "Transfer" => Event::Transfer { from: x, to: y, value },
        "Approval" => Event::Approval { owner: x, spender: y, value },
        other => panic!("unknown event {other}"),
    }
}

/// The model's whole state must equal the recorded nonzero balances and allowances, with the supply fixed.
fn assert_state(t: &Token, accounts: &dyn Fn(&Value) -> Address, supply: &BigUint, want: &Value, at: &str) {
    let mut balances: Vec<(Address, BigUint)> = want["balances"]
        .as_object()
        .unwrap()
        .iter()
        .map(|(who, v)| (accounts(&Value::String(who.clone())), amount(v)))
        .collect();
    let mut allowances: Vec<(Address, Address, BigUint)> = want["allowances"]
        .as_array()
        .unwrap()
        .iter()
        .map(|e| (accounts(&e[0]), accounts(&e[1]), amount(&e[2])))
        .collect();
    balances.sort_by_key(|(a, _)| a.0);
    allowances.sort_by_key(|(o, s, _)| (o.0, s.0));
    let got_balances: Vec<(Address, BigUint)> = t.balances().map(|(a, v)| (a, v.clone())).collect();
    let got_allowances: Vec<(Address, Address, BigUint)> = t.allowances().map(|(o, s, v)| (o, s, v.clone())).collect();
    assert_eq!(got_balances, balances, "{at}: balances");
    assert_eq!(got_allowances, allowances, "{at}: allowances");
    assert_eq!(&t.total_supply(), supply, "{at}: supply");
    let sum: BigUint = t.balances().map(|(_, v)| v).sum();
    assert_eq!(&sum, supply, "{at}: balances sum to the supply");
}

/// The independent model reproduces every hand-derived step: the event or the failure, and the full state.
#[test]
fn the_model_reproduces_every_sequence() {
    let s = json("sequences.json");
    let table = s["accounts"].as_object().unwrap().clone();
    let accounts = move |v: &Value| Address::parse(table[v.as_str().unwrap()].as_str().unwrap()).unwrap();
    for seq in s["sequences"].as_array().unwrap() {
        let name = seq["name"].as_str().unwrap();
        let supply = amount(&seq["deploy"]["supply"]);
        let (mut t, issued) = Token::deploy(accounts(&seq["deploy"]["holder"]), supply.clone()).unwrap();
        let logs = seq["after_deploy"]["logs"].as_array().unwrap();
        assert_eq!(vec![issued], logs.iter().map(|l| event(&accounts, l)).collect::<Vec<_>>(), "{name}: deploy");
        assert_state(&t, &accounts, &supply, &seq["after_deploy"], &format!("{name}: deploy"));
        for (i, step) in seq["steps"].as_array().unwrap().iter().enumerate() {
            let at = format!("{name} step {}", i + 1);
            let args = step["args"].as_array().unwrap();
            let call = match step["call"].as_str().unwrap() {
                "transfer" => Call::Transfer { to: accounts(&args[0]), value: amount(&args[1]) },
                "approve" => Call::Approve { spender: accounts(&args[0]), value: amount(&args[1]) },
                "transferFrom" => {
                    Call::TransferFrom { from: accounts(&args[0]), to: accounts(&args[1]), value: amount(&args[2]) }
                }
                other => panic!("{at}: unknown call {other}"),
            };
            let got = t.apply(accounts(&step["from"]), &call);
            let want = step["logs"].as_array().map(|logs| {
                assert_eq!(logs.len(), 1, "{at}: a successful call logs exactly one event");
                event(&accounts, &logs[0])
            });
            assert_eq!(got, want, "{at}: {call:?}");
            assert_state(&t, &accounts, &supply, step, &at);
        }
    }
}

/// The seeded histories of RFC 0007: two seeds, 256 calls each, over A, B, S, F and the zero address. F
/// stands for the forwarder here as an impersonated sender; `forwarded_failures` uses a deployed one.
fn histories() -> Vec<(u64, Address, BigUint, Vec<Step>)> {
    let s = json("sequences.json");
    let account = |k: &str| Address::parse(s["accounts"][k].as_str().unwrap()).unwrap();
    let f = Address([0xf0; 20]);
    let accounts = [account("A"), account("B"), account("S"), f, Address::ZERO];
    [(1, MAX.clone()), (2, BigUint::from(100u8))]
        .into_iter()
        .map(|(seed, supply)| {
            let steps = token::history(seed, accounts[0], &supply, &accounts, 256);
            (seed, accounts[0], supply, steps)
        })
        .collect()
}

/// Each history is reproducible, keeps the supply, and makes every method both succeed and fail. A history
/// that never fails a method could not catch a runtime that accepts too much, and one that never succeeds
/// could not catch a wrong update.
#[test]
fn the_histories_reach_both_outcomes_of_every_method() {
    let all = histories();
    assert_eq!(all, histories(), "the generator is deterministic");
    assert_ne!(all[0].3, all[1].3, "the seeds differ");
    for (seed, holder, supply, steps) in &all {
        let (mut t, _) = Token::deploy(*holder, supply.clone()).unwrap();
        let mut outcomes = [[0usize; 2]; 3];
        for step in steps {
            let before = t.clone();
            let ok = t.apply(step.caller, &step.call).is_some();
            if !ok {
                assert_eq!(t, before, "seed {seed}: a failure changed the ledger");
            }
            let sum: BigUint = t.balances().map(|(_, v)| v).sum();
            assert_eq!(&sum, supply, "seed {seed}: balances sum to the supply");
            let method = match step.call {
                Call::Transfer { .. } => 0,
                Call::Approve { .. } => 1,
                Call::TransferFrom { .. } => 2,
            };
            outcomes[method][usize::from(ok)] += 1;
        }
        println!("seed {seed}: [transfer, approve, transferFrom] × [failed, succeeded] = {outcomes:?}");
        for (method, [failed, succeeded]) in ["transfer", "approve", "transferFrom"].iter().zip(outcomes) {
            assert!(failed > 0 && succeeded > 0, "seed {seed}: {method} failed {failed} and succeeded {succeeded}");
        }
    }
}

/// The SCENARIOS name of each account of `sequences.json` and the histories.
fn scenario_name(key: &str) -> String {
    if key == "Z" { "zero".to_owned() } else { key.to_lowercase() }
}

/// Renders the token's `SCENARIOS`: the constructor's rejections, every hand-derived sequence, value on each
/// mutator, and the two seeded histories. The file is derived, never edited: the hand-derived sequences stay
/// in `sequences.json`, where the model is checked against them.
fn render_scenarios() -> String {
    let s = json("sequences.json");
    let mut out = vec![
        "# RFC 0007: the token's transactions, inputs only. The ORACLE model computes every expected result."
            .to_owned(),
        "# Generated by tests/token.rs from tests/fixtures/token/sequences.json and the seeded histories;".to_owned(),
        "# rerun with RATTLE_EVM_BLESS=1 to record. A and B differ only above the low 128 bits.".to_owned(),
    ];
    let mut names: Vec<(String, Address)> = vec![];
    for (key, address) in s["accounts"].as_object().unwrap() {
        names.push((scenario_name(key), Address::parse(address.as_str().unwrap()).unwrap()));
    }
    names.insert(3, ("f".to_owned(), Address([0xf0; 20])));
    out.extend(names.iter().map(|(n, a)| format!("account {n} {a}")));
    let name = |a: &Address| names.iter().find(|(_, x)| x == a).map(|(n, _)| n.clone()).expect("a named account");
    out.push(String::new());
    out.push("# The constructor rejects a zero holder, value, a short argument and a dirty holder word.".to_owned());
    out.push("deploy a zero 10".to_owned());
    out.push("deploy a a 10 value 1".to_owned());
    let holder = hex::encode(Address::parse(s["accounts"]["A"].as_str().unwrap()).unwrap().word());
    out.push(format!("deploy-args a 0x{holder}{}", "00".repeat(31)));
    out.push(format!("deploy-args a 0x01{}{}0a", &holder[2..], "00".repeat(31)));
    for seq in s["sequences"].as_array().unwrap() {
        out.push(String::new());
        out.push(format!("# {}: {}.", seq["name"].as_str().unwrap(), seq["rfc"].as_str().unwrap()));
        let d = &seq["deploy"];
        out.push(format!(
            "deploy a {} {}",
            scenario_name(d["holder"].as_str().unwrap()),
            d["supply"].as_str().unwrap()
        ));
        for step in seq["steps"].as_array().unwrap() {
            let args: Vec<String> = step["args"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| {
                    let v = v.as_str().unwrap();
                    if v.bytes().all(|b| b.is_ascii_digit()) { v.to_owned() } else { scenario_name(v) }
                })
                .collect();
            let call = match step["call"].as_str().unwrap() {
                "transferFrom" => "transfer-from",
                other => other,
            };
            out.push(format!("{call} {} {}", scenario_name(step["from"].as_str().unwrap()), args.join(" ")));
        }
    }
    out.push(String::new());
    out.push(
        "# Every mutator rejects value, and a zero-value call from the zero address fails as a transfer.".to_owned(),
    );
    out.push("deploy a a 10".to_owned());
    out.push("approve a s 5 value 1".to_owned());
    out.push("transfer a b 1 value 1".to_owned());
    out.push("transfer-from s a b 0 value 1".to_owned());
    out.push("transfer zero a 0".to_owned());
    out.push("approve zero a 0".to_owned());
    for (seed, holder, supply, steps) in histories() {
        out.push(String::new());
        out.push(format!("# Seeded history: SplitMix64 seed {seed}, {} calls (oracle::token::history).", steps.len()));
        out.push(format!("deploy a {} {supply}", name(&holder)));
        for Step { caller, call } in steps {
            out.push(match call {
                Call::Transfer { to, value } => format!("transfer {} {} {value}", name(&caller), name(&to)),
                Call::Approve { spender, value } => format!("approve {} {} {value}", name(&caller), name(&spender)),
                Call::TransferFrom { from, to, value } => {
                    format!("transfer-from {} {} {} {value}", name(&caller), name(&from), name(&to))
                }
            });
        }
    }
    out.join("\n") + "\n"
}

/// `token` and `token_alt` run the same rendered `SCENARIOS`, which parses.
#[test]
fn the_token_scenarios_are_rendered_from_their_sources() {
    let text = render_scenarios();
    let scenarios = rattle_evm::scenarios::Scenarios::parse(&text).unwrap();
    assert_eq!(scenarios.accounts.len(), 5);
    for example in ["token", "token_alt"] {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("rattle/examples").join(example).join("SCENARIOS");
        if std::env::var_os("RATTLE_EVM_BLESS").is_some() {
            std::fs::write(&path, &text).unwrap();
        }
        let file = std::fs::read_to_string(&path).unwrap_or_default();
        assert!(file == text, "{example}/SCENARIOS is stale; rerun with RATTLE_EVM_BLESS=1 to record");
    }
}

fn example(name: &str, file: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("rattle/examples").join(name).join(file);
    std::fs::read_to_string(path).unwrap()
}

/// Both plans lower over the real export to exactly the recorded interface, and differ only in their roots.
#[test]
fn the_token_plans_lower_to_the_recorded_abi() {
    let lower = |name: &str| codegen::contract(&load(EXPORT), Some(&wrapper(&example(name, "EVM.json")))).unwrap();
    let ((abi, yul), (alt_abi, alt_yul)) = (lower("token"), lower("token_alt"));
    let mut got: Vec<(String, String)> =
        abi.functions.iter().map(|f| (f.signature(), format!("0x{}", hex::encode(f.selector())))).collect();
    let json = abi.json();
    for event in json.as_array().unwrap().iter().filter(|e| e["type"] == "event") {
        let name = event["name"].as_str().unwrap();
        let signature = format!("{name}(address,address,uint256)");
        got.push((signature.clone(), hex_of(&keccak256(signature.as_bytes()))));
        assert_eq!(event["inputs"][0]["indexed"], true, "{name}");
        assert_eq!(event["inputs"][1]["indexed"], true, "{name}");
        assert_eq!(event["inputs"][2]["indexed"], false, "{name}");
    }
    let mut want = recorded();
    got.sort();
    want.sort();
    assert_eq!(got, want);
    assert_eq!(abi.json(), alt_abi.json(), "the same ABI");
    assert_ne!(yul, alt_yul, "other roots");
    assert!(yul.contains("sload(map_slot(caller(), map_slot(a_0, 2)))"), "transferFrom reads allowance(from, caller)");
}

/// The line number of the first step `text` after the comment that starts with `# {section}`.
fn line_of(section: &str, text: &str) -> String {
    let file = example("token", "SCENARIOS");
    let lines: Vec<&str> = file.lines().collect();
    let start = lines.iter().position(|l| l.starts_with(&format!("# {section}"))).expect("the section");
    let i = start + lines[start..].iter().position(|l| *l == text).expect("the step in the section");
    format!("SCENARIOS line {} `{text}`", i + 1)
}

fn run(dir: &Path, anvil: &Path, name: &str) -> Report {
    let oracle = Oracle::parse(&example(name, "ORACLE")).unwrap();
    let scenarios = Scenarios::parse(&example(name, "SCENARIOS")).unwrap();
    evmtest::run_scenarios(dir, anvil, &oracle, &scenarios).unwrap().0
}

/// Both plans over the real export pass every scenario. Not a proved run: use `rattle-evm test`.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_token_scenarios_run_on_anvil() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    for name in ["token", "token_alt"] {
        let dir = publish(&tmp.path().join(name), &solc, EXPORT, Some(&example(name, "EVM.json")));
        let report = run(&dir, &anvil, name);
        assert!(report.failed.is_empty(), "{name}: {:#?}", report.failed);
        println!("{name}: {} checks passed", report.passed.len());
    }
    let alt = publish(&tmp.path().join("cross"), &solc, EXPORT, Some(&example("token_alt", "EVM.json")));
    // Only the layout differs, so only the slot checks, the written positions and each step's roll-up may fail.
    let report = run(&alt, &anvil, "token");
    let layout = |f: &String| f.contains(" slot: ") || f.contains(": writes exactly the model's positions: ");
    let other: Vec<&String> =
        report.failed.iter().filter(|f| !layout(f) && !f.contains(": agrees with the model: ")).collect();
    assert!(report.failed.iter().any(layout), "the token model must reject token_alt's layout");
    assert!(other.is_empty(), "token_alt differs from token beyond its layout: {other:#?}");
}

/// The calldata of `call`, through the runner's own encoder.
fn calldata(call: &Call) -> Vec<u8> {
    let action = match call.clone() {
        Call::Transfer { to, value } => Action::Transfer { to, amount: value },
        Call::Approve { spender, value } => Action::Approve { spender, amount: value },
        Call::TransferFrom { from, to, value } => Action::TransferFrom { from, to, amount: value },
    };
    action.calldata().unwrap()
}

/// RFC 0007's "use the immediate caller": the published token at `dir` is called through a deployed forwarder
/// F by a sender E that holds nothing and is approved for nothing. Every call must act as F, as the model
/// predicts, and never as E, the transaction's origin. Returns the disagreements.
fn forwarded_failures(dir: &Path, anvil: &Path) -> Vec<String> {
    let p = evmtest::published(dir).unwrap();
    let node = Node::start(anvil).unwrap();
    let [h, b, s, e] = [0x11, 0x22, 0x33, 0xe0].map(|byte| Address([byte; 20]));
    let supply = BigUint::from(100u8);
    let args = [h.word(), to_word(&supply)].concat();
    let created = node.create_from(&h, &[p.creation.as_slice(), &args].concat(), 0).unwrap();
    let token = created.address.expect("the token deploys");
    let target = Address::parse(&token).unwrap();
    let (forwarder, _) = node.deploy(&evmtest::forwarder_creation(&target)).unwrap();
    let f = Address::parse(&forwarder.to_ascii_lowercase()).unwrap();
    let (mut model, _) = Token::deploy(h, supply).unwrap();
    let amount = |v: u8| BigUint::from(v);
    let steps = [
        (h, None, Call::Transfer { to: f, value: amount(10) }),
        (e, Some(f), Call::Transfer { to: b, value: amount(3) }),
        (e, Some(f), Call::Approve { spender: s, value: amount(5) }),
        (h, None, Call::Approve { spender: f, value: amount(4) }),
        (e, Some(f), Call::TransferFrom { from: h, to: b, value: amount(4) }),
        // Fails as F, whose balance is 7, and would also fail as E: the forwarder propagates the revert.
        (e, Some(f), Call::Transfer { to: b, value: amount(8) }),
    ];
    let mut failed = vec![];
    for (sender, via, call) in &steps {
        let to = if via.is_some() { &forwarder } else { &token };
        let want = model.apply(via.unwrap_or(*sender), call).is_some();
        let mined = node.transact_from(sender, to, &calldata(call), 0).unwrap();
        if mined.success != want {
            failed.push(format!("{call:?} from {sender} via {via:?}: success {}, model {want}", mined.success));
        }
    }
    let accounts = [h, b, s, e, f];
    let view = |signature: &str, words: &[[u8; 32]], want: BigUint, failed: &mut Vec<String>| {
        let data = [keccak256(signature.as_bytes())[..4].to_vec(), words.concat()].concat();
        let got = node.call(&token, &data, 0).unwrap();
        if got != Outcome::Returned(to_word(&want).to_vec()) {
            failed.push(format!("{signature} of {words:?}: {got:?}, model {want}"));
        }
    };
    for a in accounts {
        view("balanceOf(address)", &[a.word()], model.balance_of(a), &mut failed);
        for spender in accounts {
            view("allowance(address,address)", &[a.word(), spender.word()], model.allowance(a, spender), &mut failed);
        }
    }
    failed
}

/// A call through a deployed forwarder acts as the forwarder, and a runtime that reads `origin()` in place
/// of `caller()` is caught. The `SCENARIOS` senders are impersonated, so `origin()` equals `caller()` there.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_token_acts_for_its_immediate_caller() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let dir = publish(&tmp.path().join("token"), &solc, EXPORT, Some(&example("token", "EVM.json")));
    let failed = forwarded_failures(&dir, &anvil);
    assert!(failed.is_empty(), "{failed:#?}");
    let yul = std::fs::read_to_string(dir.join("token.yul")).unwrap();
    assert!(yul.contains("caller()") && !yul.contains("origin()"));
    swap_bytecode(&dir, &solc, &yul.replace("caller()", "origin()"));
    let failed = forwarded_failures(&dir, &anvil);
    assert!(!failed.is_empty(), "a runtime that reads origin() must disagree with the model");
    println!("origin() mutant: {} disagreements, first {}", failed.len(), failed[0]);
}

/// One textual edit of the published Yul: the text and its replacement.
type Edit = (String, String);

/// RFC 0007's negative controls: each mutant runtime differs from the published Yul in one place, and the
/// named scenario step must report it.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_runner_catches_token_mutants() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let transfer = hex::encode(keccak256(b"Transfer(address,address,uint256)"));
    let approval = hex::encode(keccak256(b"Approval(address,address,uint256)"));
    let spend_write = "sstore(map_slot(caller(), map_slot(a_0, 2)), or(s3_0, shl(128, s3_1)))";
    let mutants: Vec<(&str, Vec<Edit>, String)> = vec![
        (
            "allowance keys exchanged",
            vec![
                (
                    "sload(map_slot(caller(), map_slot(a_0, 2)))".into(),
                    "sload(map_slot(a_0, map_slot(caller(), 2)))".into(),
                ),
                (spend_write.into(), "sstore(map_slot(a_0, map_slot(caller(), 2)), or(s3_0, shl(128, s3_1)))".into()),
            ],
            line_of("issuance", "transfer-from s a b 7"),
        ),
        (
            "a self-transfer credits after debiting",
            vec![("switch eq(caller(), a_0)".into(), "switch 0".into())],
            line_of("shared", "transfer a a 2"),
        ),
        (
            "the delegated amount is truncated to 128 bits",
            vec![("let a_2 := calldataload(68)".into(), format!("let a_2 := and(calldataload(68), {})", u128::MAX))],
            line_of(
                "policy",
                "transfer-from s a b 115792089237316195423570985008687907853269984665640564039457584007913129639934",
            ),
        ),
        (
            "a zero transfer logs nothing",
            vec![(
                format!("log3(0, 32, 0x{transfer}, caller(), a_0)"),
                format!("if a_1 {{ log3(0, 32, 0x{transfer}, caller(), a_0) }}"),
            )],
            line_of("issuance", "transfer a b 0"),
        ),
        (
            "transferFrom emits Approval",
            vec![(format!("log3(0, 32, 0x{transfer}, a_0, a_1)"), format!("log3(0, 32, 0x{approval}, a_0, a_1)"))],
            line_of("issuance", "transfer-from s a b 7"),
        ),
        (
            "an allowance of M is never spent",
            vec![(spend_write.into(), format!("if iszero(eq(r2, not(0))) {{ {spend_write} }}"))],
            line_of("policy", "transfer-from s a s 1"),
        ),
    ];
    for (i, (what, edits, needle)) in mutants.iter().enumerate() {
        let dir = publish(&tmp.path().join(format!("m{i}")), &solc, EXPORT, Some(&example("token", "EVM.json")));
        let mut yul = std::fs::read_to_string(dir.join("token.yul")).unwrap();
        for (from, to) in edits {
            assert_eq!(yul.matches(from.as_str()).count(), 1, "{what}: `{from}` must occur once");
            yul = yul.replacen(from.as_str(), to, 1);
        }
        swap_bytecode(&dir, &solc, &yul);
        let report = run(&dir, &anvil, "token");
        assert!(
            report.failed.iter().any(|f| f.contains(needle.as_str())),
            "{what}: not caught at {needle}; failures {:#?}",
            report.failed.iter().take(5).collect::<Vec<_>>()
        );
        println!("{what}: caught at {needle}");
    }
}

/// The hand-written Solidity reference token runs the same `SCENARIOS` under the same model. Its compiler
/// output stands in for the plan's runtime, so this checks the model, the scenarios and the policy against an
/// implementation that shares nothing with rattle-evm. Solidity's ABI decoder accepts trailing calldata, so
/// the runner's trailing-byte checks are the only expected differences.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_reference_token_agrees_with_the_model() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let dir = publish(&tmp.path().join("reference"), &solc, EXPORT, Some(&example("token", "EVM.json")));
    let out = Command::new(&solc)
        .args(["--evm-version", "cancun", "--combined-json", "bin,bin-runtime"])
        .arg(fixture("ReferenceToken.sol"))
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let built: Value = serde_json::from_slice(&out.stdout).unwrap();
    let contract = built["contracts"].as_object().unwrap().values().next().unwrap();
    let mut m = common::manifest(&dir);
    for (name, key) in [("creation.hex", "bin"), ("runtime.hex", "bin-runtime")] {
        let text = format!("0x{}\n", contract[key].as_str().unwrap());
        std::fs::write(dir.join(name), &text).unwrap();
        m["outputs"][name] = serde_json::json!({ "sha256": rattle_evm::artifacts::sha256_hex(text.as_bytes()) });
    }
    common::write_manifest(&dir, &m);
    let report = run(&dir, &anvil, "token");
    let (trailing, unexpected): (Vec<&String>, Vec<&String>) =
        report.failed.iter().partition(|f| f.contains("with a trailing byte"));
    assert!(unexpected.is_empty(), "{unexpected:#?}");
    assert_eq!(trailing.len(), 4, "the recorded trailing-byte differences: {trailing:#?}");
    println!("reference: {} checks passed, {} trailing-byte differences", report.passed.len(), report.failed.len());
}
