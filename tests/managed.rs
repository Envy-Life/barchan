//! RFC 0017: the managed token's examples, model, scenarios and Anvil runs.
//!
//! The tools-free tests drive the independent model in `src/oracle/managed.rs` through the RFC's example rows
//! and compare every log and the final state with hand-derived values, render the `SCENARIOS` both layouts
//! share, and lower both declared plans over the real export in `tests/fixtures/managed/`. The ignored tests
//! need the pinned solc and Anvil: they run the scenarios on both layouts, the mutant runtimes the runner must
//! reject, and calls through a forwarder that must act as the forwarder rather than the transaction's origin.

mod common;

use std::path::Path;

use num_bigint::BigUint;

use rattle_evm::address::Address;
use rattle_evm::artifacts;
use rattle_evm::codegen;
use rattle_evm::codegen::abi::keccak256;
use rattle_evm::evmtest::{self, Report};
use rattle_evm::oracle::managed::{self, Call, Managed, ManagedModel, Step};
use rattle_evm::oracle::token::{self, MAX};
use rattle_evm::oracle::{Effect, ExpectedLog, Oracle, Stateful};
use rattle_evm::scenarios::{Action, Scenarios};
use rattle_evm::tools::anvil::{Node, Outcome};
use rattle_evm::word::to_word;

use common::{declared, load, publish, swap_bytecode, tools, wrapper};

/// The real export of `rattle/examples/managed_token`, whose items both managed plans call.
const EXPORT: &str = "managed/real-managed_token";

/// `M = 2²⁵⁶ − 1`, as `SCENARIOS` spells it.
const M: &str = "115792089237316195423570985008687907853269984665640564039457584007913129639935";

/// The `SCENARIOS` accounts. Alice is `a` and Bob `b`; they differ only above the low 128 bits, like the
/// token's. `f` stands for a forwarder as an impersonated sender.
const ACCOUNTS: [(&str, &str); 5] = [
    ("a", "0x1111111111111111111111111111111111111111"),
    ("b", "0x2222222211111111111111111111111111111111"),
    ("s", "0x3333333333333333333333333333333333333333"),
    ("f", "0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0"),
    ("zero", "0x0000000000000000000000000000000000000000"),
];

/// RFC 0017's managed token examples, one `SCENARIOS` section each: a name, the row as the RFC states it,
/// and its lines. Alice holds all 7 units and owns the contract unless the row says otherwise.
const ROWS: [(&str, &str, &[&str]); 6] = [
    (
        "row 1",
        "Alice grants Bob permission. Bob mints 2 to Alice. Alice burns 3.",
        &["deploy a a a 7", "grant a b", "mint b a 2", "burn a 3"],
    ),
    (
        "row 2",
        "Alice grants then revokes Bob's permission. Bob tries to mint 2.",
        &["deploy a a a 7", "grant a b", "revoke a b", "mint b a 2"],
    ),
    ("row 3a", "Alice burns 8.", &["deploy a a a 7", "burn a 8"]),
    ("row 3b", "An authorized Bob mints 1 to the zero address.", &["deploy a a a 7", "grant a b", "mint b zero 1"]),
    (
        "row 3c",
        "An authorized Bob mints M to his empty account.",
        &[
            "deploy a a a 7",
            "grant a b",
            concat!("mint b b ", "115792089237316195423570985008687907853269984665640564039457584007913129639935"),
        ],
    ),
    (
        "row 4",
        "Deploy with Bob as owner and Alice as holder. Alice tries to grant permission, then Bob does.",
        &["deploy b b a 7", "grant a a", "grant b a"],
    ),
];

/// Further managed calls: permissions by address, zero amounts, value on each new mutator, a supply that
/// reaches `M` exactly, and burning another's balance.
const EDGES: &[&str] = &[
    "deploy a a a 7",
    "grant a a",
    "mint a a 0",
    "burn a 0",
    "burn zero 0",
    "revoke a s",
    "grant a b value 1",
    "revoke a a value 1",
    "mint a b 1 value 1",
    "burn a 1 value 1",
    "mint a b 115792089237316195423570985008687907853269984665640564039457584007913129639928",
    "mint a s 1",
    "mint a s 0",
    "burn b 115792089237316195423570985008687907853269984665640564039457584007913129639928",
    "transfer a b 3",
    "burn b 4",
    "burn b 3",
    "revoke a a",
    "mint a a 1",
    "grant b b",
    "mint b b 1",
];

fn address(name: &str) -> Address {
    Address::parse(ACCOUNTS.iter().find(|(n, _)| *n == name).expect("a listed account").1).unwrap()
}

fn name(a: &Address) -> &'static str {
    ACCOUNTS.iter().find(|(_, x)| Address::parse(x).unwrap() == *a).expect("a listed account").0
}

fn n(v: &str) -> BigUint {
    v.parse().unwrap()
}

fn example(name: &str, file: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("rattle/examples").join(name).join(file);
    std::fs::read_to_string(path).unwrap()
}

/// The managed model at the `managed_token` roots, from its `ORACLE`.
fn model() -> ManagedModel {
    Oracle::parse(&example("managed_token", "ORACLE")).unwrap().managed().expect("the managed model")
}

fn scenarios(lines: &[&str]) -> Scenarios {
    let accounts: Vec<String> = ACCOUNTS.iter().map(|(n, a)| format!("account {n} {a}")).collect();
    Scenarios::parse(&[accounts, lines.iter().map(|l| (*l).to_owned()).collect()].concat().join("\n")).unwrap()
}

/// Runs `lines`, which start with a deployment, through the model. Returns each step's effect, `None` for a
/// revert, and the final state. Every revert must leave the state unchanged, and the balances must sum to
/// the supply after every step.
fn drive(lines: &[&str]) -> (Vec<Option<Effect>>, Managed) {
    let s = scenarios(lines);
    let m = model();
    let Action::Deploy(creation) = &s.steps[0].action else { panic!("{lines:?} starts with a deployment") };
    let args = &s.creation_args(creation, m.constructor()).unwrap();
    let (mut state, effect) = m.deploy(args, s.steps[0].value).expect("the deployment succeeds");
    let mut effects = vec![Some(effect)];
    for step in &s.steps[1..] {
        let before = state.clone();
        let effect = m.apply(&mut state, &step.sender, &step.action, step.value).unwrap();
        if effect.is_none() {
            assert_eq!(state, before, "`{}` failed but changed the state", step.text);
        }
        m.invariant(&state, &s.accounts).unwrap_or_else(|e| panic!("after `{}`: {e}", step.text));
        effects.push(effect);
    }
    (effects, state)
}

/// A `Transfer` log, encoded by hand from the ERC-20 event signature.
fn transfer(from: &str, to: &str, value: &str) -> ExpectedLog {
    let topics = vec![keccak256(b"Transfer(address,address,uint256)"), address(from).word(), address(to).word()];
    ExpectedLog { topics, data: to_word(&n(value)).to_vec() }
}

fn minter_set(account: &str, allowed: bool) -> ExpectedLog {
    let topics = vec![keccak256(b"MinterSet(address,bool)"), address(account).word()];
    ExpectedLog { topics, data: to_word(&BigUint::from(u8::from(allowed))).to_vec() }
}

fn logs(effects: &[Option<Effect>]) -> Vec<Option<Vec<ExpectedLog>>> {
    effects.iter().map(|e| e.as_ref().map(|e| e.logs.clone())).collect()
}

fn row(name: &str) -> &'static [&'static str] {
    ROWS.iter().find(|(n, _, _)| *n == name).expect("a row").2
}

/// Alice grants Bob, Bob mints 2 to her and she burns 3: she and the supply end at 6, and the transfers
/// from and to zero follow the issuance in order.
#[test]
fn row_1_mints_then_burns() {
    let (effects, state) = drive(row("row 1"));
    let want = vec![
        Some(vec![transfer("zero", "a", "7")]),
        Some(vec![minter_set("b", true)]),
        Some(vec![transfer("zero", "a", "2")]),
        Some(vec![transfer("a", "zero", "3")]),
    ];
    assert_eq!(logs(&effects), want);
    let t = state.ledger();
    assert_eq!((t.balance_of(address("a")), t.balance_of(address("b")), t.total_supply()), (n("6"), n("0"), n("6")));
    assert!(state.is_minter(address("b")) && !state.is_minter(address("a")));
    let m = model();
    let (supply, balance) = (m.token.supply_slot(), m.token.balance_slot(&address("a")));
    let mut both = vec![supply, balance];
    both.sort();
    assert_eq!(effects[2].as_ref().unwrap().writes, both, "a mint writes the supply and the balance");
    assert_eq!(effects[3].as_ref().unwrap().writes, both, "a burn writes the supply and the balance");
    assert_eq!(effects[1].as_ref().unwrap().writes, vec![m.minter_slot(&address("b"))]);
    assert!(effects.iter().skip(1).all(|e| e.as_ref().unwrap().output.is_empty()), "the new calls return nothing");
}

#[test]
fn row_2_a_revoked_minter_cannot_mint() {
    let (effects, state) = drive(row("row 2"));
    let want = vec![
        Some(vec![transfer("zero", "a", "7")]),
        Some(vec![minter_set("b", true)]),
        Some(vec![minter_set("b", false)]),
        None,
    ];
    assert_eq!(logs(&effects), want);
    assert_eq!((state.ledger().total_supply(), state.is_minter(address("b"))), (n("7"), false));
}

/// Burning more than the balance, minting to zero and minting past `M` each revert and change nothing.
#[test]
fn row_3_each_call_reverts() {
    for (name, failing) in [("row 3a", 1), ("row 3b", 2), ("row 3c", 2)] {
        let (effects, state) = drive(row(name));
        assert_eq!(effects.len(), failing + 1);
        assert!(effects[failing].is_none(), "{name}: the last call reverts");
        assert!(effects[..failing].iter().all(Option::is_some), "{name}: the setup succeeds");
        let t = state.ledger();
        assert_eq!(
            (t.balance_of(address("a")), t.balance_of(address("b")), t.total_supply()),
            (n("7"), n("0"), n("7"))
        );
    }
}

#[test]
fn row_4_only_the_deployed_owner_grants() {
    let (effects, state) = drive(row("row 4"));
    let want = vec![Some(vec![transfer("zero", "a", "7")]), None, Some(vec![minter_set("a", true)])];
    assert_eq!(logs(&effects), want);
    assert_eq!((state.owner(), state.is_minter(address("a"))), (address("b"), true));
    assert_eq!(state.ledger().balance_of(address("a")), n("7"));
}

/// The edge section's outcomes, by line: which calls revert, and the final state.
#[test]
fn the_edges_have_the_hand_derived_outcomes() {
    let (effects, state) = drive(EDGES);
    let reverted: Vec<&str> = EDGES.iter().zip(&effects).filter(|(_, e)| e.is_none()).map(|(l, _)| *l).collect();
    assert_eq!(
        reverted,
        [
            "burn zero 0",
            "grant a b value 1",
            "revoke a a value 1",
            "mint a b 1 value 1",
            "burn a 1 value 1",
            "mint a s 1",
            "burn b 4",
            "mint a a 1",
            "grant b b",
            "mint b b 1",
        ]
    );
    let t = state.ledger();
    assert_eq!((t.balance_of(address("a")), t.balance_of(address("b")), t.total_supply()), (n("4"), n("0"), n("4")));
    assert_eq!(effects[13].as_ref().unwrap().logs, vec![transfer("b", "zero", &(&*MAX - 7u8).to_string())]);
}

/// The model rejects the constructor's malformed arguments.
#[test]
fn the_constructor_rejects_zero_accounts_value_and_malformed_words() {
    let m = model();
    for line in rejected_deployments() {
        let s = scenarios(&[line.as_str()]);
        let Action::Deploy(creation) = &s.steps[0].action else { panic!() };
        let args = &s.creation_args(creation, m.constructor()).unwrap();
        assert!(m.deploy(args, s.steps[0].value).is_none(), "`{line}` must fail");
    }
}

fn rejected_deployments() -> Vec<String> {
    let a = hex::encode(address("a").word());
    let seven = hex::encode(to_word(&n("7")));
    vec![
        "deploy a zero a 7".to_owned(),
        "deploy a a zero 7".to_owned(),
        "deploy a a a 7 value 1".to_owned(),
        format!("deploy-args a 0x{a}{seven}"),
        format!("deploy-args a 0x{a}{a}{}", &seven[..62]),
        format!("deploy-args a 0x01{}{a}{seven}", &a[2..]),
    ]
}

/// The seeded histories: two seeds of 256 calls over the five accounts. Seed 1 issues 100 to Alice, who owns
/// the contract; seed 2 issues `M` to Alice under Bob.
fn histories() -> Vec<(u64, Address, Address, BigUint, Vec<Step>)> {
    let accounts = ACCOUNTS.map(|(n, _)| address(n));
    [(1, "a", "a", n("100")), (2, "b", "a", MAX.clone())]
        .into_iter()
        .map(|(seed, owner, holder, supply)| {
            let (owner, holder) = (address(owner), address(holder));
            let steps = managed::history(seed, owner, holder, &supply, &accounts, 256);
            (seed, owner, holder, supply, steps)
        })
        .collect()
}

fn method(call: &Call) -> usize {
    match call {
        Call::Erc20(token::Call::Transfer { .. }) => 0,
        Call::Erc20(token::Call::Approve { .. }) => 1,
        Call::Erc20(token::Call::TransferFrom { .. }) => 2,
        Call::Grant { .. } => 3,
        Call::Revoke { .. } => 4,
        Call::Mint { .. } => 5,
        Call::Burn { .. } => 6,
    }
}

/// Each history is reproducible, keeps the balances summing to the supply, and makes every method both
/// succeed and fail. Across the histories the supply both grows and shrinks.
#[test]
fn the_histories_reach_both_outcomes_of_every_method() {
    let all = histories();
    assert_eq!(all, histories(), "the generator is deterministic");
    for (seed, owner, holder, supply, steps) in &all {
        let (mut m, _) = Managed::deploy(*owner, *holder, supply.clone()).unwrap();
        let mut outcomes = [[0usize; 2]; 7];
        let (mut grew, mut shrank) = (false, false);
        for step in steps {
            let before = m.clone();
            let ok = m.apply(step.caller, &step.call).is_some();
            if !ok {
                assert_eq!(m, before, "seed {seed}: a failure changed the state");
            }
            m.check_supply().unwrap_or_else(|e| panic!("seed {seed}: {e}"));
            grew |= m.ledger().total_supply() > before.ledger().total_supply();
            shrank |= m.ledger().total_supply() < before.ledger().total_supply();
            outcomes[method(&step.call)][usize::from(ok)] += 1;
        }
        println!(
            "seed {seed}: [transfer, approve, transferFrom, grant, revoke, mint, burn] × [failed, succeeded] = {outcomes:?}"
        );
        for (i, [failed, succeeded]) in outcomes.iter().enumerate() {
            assert!(*failed > 0 && *succeeded > 0, "seed {seed}: method {i} failed {failed} and succeeded {succeeded}");
        }
        assert!(shrank, "seed {seed}: a burn reduced the supply");
        if *seed == 1 {
            assert!(grew, "seed {seed}: a mint increased the supply");
        }
    }
}

fn line(step: &Step) -> String {
    let caller = name(&step.caller);
    match &step.call {
        Call::Erc20(token::Call::Transfer { to, value }) => format!("transfer {caller} {} {value}", name(to)),
        Call::Erc20(token::Call::Approve { spender, value }) => format!("approve {caller} {} {value}", name(spender)),
        Call::Erc20(token::Call::TransferFrom { from, to, value }) => {
            format!("transfer-from {caller} {} {} {value}", name(from), name(to))
        }
        Call::Grant { account } => format!("grant {caller} {}", name(account)),
        Call::Revoke { account } => format!("revoke {caller} {}", name(account)),
        Call::Mint { to, value } => format!("mint {caller} {} {value}", name(to)),
        Call::Burn { value } => format!("burn {caller} {value}"),
    }
}

/// The SCENARIOS name of an account of the token's `sequences.json`.
fn token_name(key: &str) -> String {
    if key == "Z" { "zero".to_owned() } else { key.to_lowercase() }
}

/// Renders the managed token's `SCENARIOS`: the constructor's rejections, the RFC rows, the edges, the
/// token's hand-derived ERC-20 sequences deployed with Alice as owner, value on each ERC-20 mutator, and the
/// seeded histories. The file is derived, never edited.
fn render_scenarios() -> String {
    let mut out = vec![
        "# RFC 0017: the managed token's transactions, inputs only. The ORACLE model computes every expected result."
            .to_owned(),
        "# Generated by tests/managed.rs from its rows and edges, tests/fixtures/token/sequences.json and the seeded"
            .to_owned(),
        "# histories; rerun with RATTLE_EVM_BLESS=1 to record. `deploy <sender> <owner> <holder> <supply>`.".to_owned(),
        "# Alice is a and Bob is b, which differ only above the low 128 bits.".to_owned(),
    ];
    out.extend(ACCOUNTS.iter().map(|(n, a)| format!("account {n} {a}")));
    out.push(String::new());
    out.push(
        "# The constructor rejects a zero owner or holder, value, two words, a short supply and a dirty owner word."
            .to_owned(),
    );
    out.extend(rejected_deployments());
    for (name, text, lines) in ROWS {
        out.push(String::new());
        out.push(format!("# {name}: {text}"));
        out.extend(lines.iter().map(|l| (*l).to_owned()));
    }
    out.push(String::new());
    out.push(
        "# edges: permission by address, zero amounts, value, a supply of exactly M, and only one's own burn."
            .to_owned(),
    );
    out.extend(EDGES.iter().map(|l| (*l).to_owned()));
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/token/sequences.json");
    let s: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    for seq in s["sequences"].as_array().unwrap() {
        out.push(String::new());
        out.push(format!("# erc20 {}: {}.", seq["name"].as_str().unwrap(), seq["rfc"].as_str().unwrap()));
        let d = &seq["deploy"];
        out.push(format!("deploy a a {} {}", token_name(d["holder"].as_str().unwrap()), d["supply"].as_str().unwrap()));
        for step in seq["steps"].as_array().unwrap() {
            let args: Vec<String> = step["args"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| {
                    let v = v.as_str().unwrap();
                    if v.bytes().all(|b| b.is_ascii_digit()) { v.to_owned() } else { token_name(v) }
                })
                .collect();
            let call = match step["call"].as_str().unwrap() {
                "transferFrom" => "transfer-from",
                other => other,
            };
            out.push(format!("{call} {} {}", token_name(step["from"].as_str().unwrap()), args.join(" ")));
        }
    }
    out.push(String::new());
    out.push("# Every ERC-20 mutator rejects value, and the zero address can neither transfer nor approve.".to_owned());
    out.extend(
        ["deploy a a a 10", "approve a s 5 value 1", "transfer a b 1 value 1", "transfer-from s a b 0 value 1"]
            .map(str::to_owned),
    );
    out.extend(["transfer zero a 0", "approve zero a 0"].map(str::to_owned));
    for (seed, owner, holder, supply, steps) in histories() {
        out.push(String::new());
        out.push(format!(
            "# Seeded history: SplitMix64 seed {seed}, {} calls (oracle::managed::history).",
            steps.len()
        ));
        out.push(format!("deploy a {} {} {supply}", name(&owner), name(&holder)));
        out.extend(steps.iter().map(line));
    }
    out.join("\n") + "\n"
}

/// `managed_token` and `managed_token_alt` run the same rendered `SCENARIOS`, which parses and contains the
/// rows exactly.
#[test]
fn the_managed_scenarios_are_rendered_from_their_sources() {
    let text = render_scenarios();
    let parsed = Scenarios::parse(&text).unwrap();
    assert_eq!(parsed.accounts.len(), ACCOUNTS.len());
    assert!(text.contains(&format!("mint b b {M}\n")), "row 3c mints M");
    parsed.check_constructor(model().constructor()).unwrap();
    for crate_name in ["token", "token_alt", "ledger", "ledger_alt"] {
        let oracle = Oracle::parse(&example(crate_name, "ORACLE")).unwrap();
        let constructor = match (oracle.token(), oracle.ledger()) {
            (Some(t), None) => t.constructor(),
            (None, Some(l)) => l.constructor(),
            _ => panic!("{crate_name} selects one stateful model"),
        };
        let s = Scenarios::parse(&example(crate_name, "SCENARIOS")).unwrap();
        s.check_constructor(constructor).unwrap_or_else(|e| panic!("{crate_name}: {e:#}"));
    }
    for example in ["managed_token", "managed_token_alt"] {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("rattle/examples").join(example).join("SCENARIOS");
        if std::env::var_os("RATTLE_EVM_BLESS").is_some() {
            std::fs::write(&path, &text).unwrap();
        }
        let file = std::fs::read_to_string(&path).unwrap_or_default();
        assert!(file == text, "{example}/SCENARIOS is stale; rerun with RATTLE_EVM_BLESS=1 to record");
    }
}

/// Every deployment in the rendered file runs through the model with the balances summing to the supply.
#[test]
fn every_rendered_history_keeps_the_supply_equal_to_the_balances() {
    let s = Scenarios::parse(&render_scenarios()).unwrap();
    let m = model();
    let mut state: Option<Managed> = None;
    let (mut calls, mut deployments) = (0, 0);
    for step in &s.steps {
        match &step.action {
            Action::Deploy(creation) => {
                let args = s.creation_args(creation, m.constructor()).unwrap();
                if let Some((fresh, _)) = m.deploy(&args, step.value) {
                    state = Some(fresh);
                    deployments += 1;
                }
            }
            action => {
                let st = state.as_mut().expect("a deployment first");
                m.apply(st, &step.sender, action, step.value).unwrap();
                calls += 1;
            }
        }
        if let Some(st) = &state {
            m.invariant(st, &s.accounts).unwrap_or_else(|e| panic!("after `{}`: {e}", step.text));
        }
    }
    println!("{deployments} deployments, {calls} calls");
    assert!(calls > 500);
}

/// Both plans lower over the real export to the model's interface, and differ only in their roots.
#[test]
fn the_managed_plans_lower_to_the_models_interface() {
    let lower = |name: &str| codegen::contract(&load(EXPORT), Some(&wrapper(&declared(name)))).unwrap();
    let ((abi, yul), (alt_abi, alt_yul)) = (lower("managed_token"), lower("managed_token_alt"));
    let mut got: Vec<String> = abi.functions.iter().map(|f| f.signature()).collect();
    let mut want: Vec<String> = model().signatures().iter().map(|s| (*s).to_owned()).collect();
    got.sort();
    want.sort();
    assert_eq!(got, want, "exactly the model's functions");
    assert_eq!(abi.json(), alt_abi.json(), "the same ABI");
    assert_ne!(yul, alt_yul, "other roots");
    assert_eq!(
        yul.matches("if iszero(eq(caller(), r0)) { revert(0, 0) }").count(),
        2,
        "grant and revoke check the owner"
    );
    assert!(yul.contains("let r0 := sload(map_slot(caller(), 4))"), "mint reads the caller's permission");
    assert!(yul.contains("if gt(r0, 1) { revert(0, 0) }"), "a stored bool must be canonical");
}

/// The managed calls of the forwarder test, through the runner's own encoder.
fn calldata(call: &Call) -> Vec<u8> {
    let action = match call.clone() {
        Call::Grant { account } => Action::Grant { account },
        Call::Revoke { account } => Action::Revoke { account },
        Call::Mint { to, value } => Action::Mint { to, amount: value },
        Call::Burn { value } => Action::Burn { amount: value },
        Call::Erc20(token::Call::Transfer { to, value }) => Action::Transfer { to, amount: value },
        Call::Erc20(token::Call::Approve { spender, value }) => Action::Approve { spender, amount: value },
        Call::Erc20(token::Call::TransferFrom { from, to, value }) => Action::TransferFrom { from, to, amount: value },
    };
    action.calldata().unwrap()
}

fn run(dir: &Path, anvil: &Path, name: &str) -> Report {
    let oracle = Oracle::parse(&example(name, "ORACLE")).unwrap();
    let scenarios = Scenarios::parse(&example(name, "SCENARIOS")).unwrap();
    evmtest::run_scenarios(dir, anvil, &oracle, &scenarios).unwrap().0
}

/// Both plans over the real export pass every scenario. Not a proved run: use `rattle-evm test`.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_managed_scenarios_run_on_anvil() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    for name in ["managed_token", "managed_token_alt"] {
        let dir = publish(&tmp.path().join(name), &solc, EXPORT, Some(&declared(name)));
        let report = run(&dir, &anvil, name);
        assert!(report.failed.is_empty(), "{name}: {:#?}", report.failed);
        println!("{name}: {} checks passed", report.passed.len());
    }
    let alt = publish(&tmp.path().join("cross"), &solc, EXPORT, Some(&declared("managed_token_alt")));
    // Only the layout differs, so only the slot checks, the written positions and each step's roll-up may fail.
    let report = run(&alt, &anvil, "managed_token");
    let layout = |f: &String| f.contains(" slot: ") || f.contains(": writes exactly the model's positions: ");
    let other: Vec<&String> =
        report.failed.iter().filter(|f| !layout(f) && !f.contains(": agrees with the model: ")).collect();
    assert!(report.failed.iter().any(layout), "the managed model must reject managed_token_alt's layout");
    assert!(other.is_empty(), "managed_token_alt differs from managed_token beyond its layout: {other:#?}");
}

/// The line number of the first step `text` after the comment that starts with `# {section}`.
fn line_of(section: &str, text: &str) -> String {
    let file = example("managed_token", "SCENARIOS");
    let lines: Vec<&str> = file.lines().collect();
    let start = lines.iter().position(|l| l.starts_with(&format!("# {section}"))).expect("the section");
    let i = start + lines[start..].iter().position(|l| *l == text).expect("the step in the section");
    format!("SCENARIOS line {} `{text}`", i + 1)
}

/// One textual edit of the published Yul: the text and its replacement. A text that starts with
/// `function_name: ` is replaced inside that Yul function only, where it must occur once.
type Edit = (&'static str, String);

/// Applies `edit` to `yul` once, failing unless its text occurs exactly once in its scope.
fn apply(yul: &str, (from, to): &Edit, what: &str) -> String {
    let (start, end, from) = match from.split_once(": ") {
        Some((function, text)) if function.starts_with("fn_") => {
            let start = yul.find(&format!("function {function}(")).expect("the function");
            let end = yul[start + 1..].find("function fn_").map_or(yul.len(), |i| start + 1 + i);
            (start, end, text)
        }
        _ => (0, yul.len(), *from),
    };
    assert_eq!(yul[start..end].matches(from).count(), 1, "{what}: `{from}` must occur once");
    format!("{}{}{}", &yul[..start], yul[start..end].replacen(from, to, 1), &yul[end..])
}

/// Negative controls: each mutant runtime differs from the published Yul in one place, and the named
/// scenario step must report it.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_runner_catches_managed_mutants() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let transfer = hex::encode(keccak256(b"Transfer(address,address,uint256)"));
    let mint_credit = "sstore(map_slot(a_0, 1), or(s5_2, shl(128, s5_3)))";
    let mutants: Vec<(&str, Vec<Edit>, String)> = vec![
        (
            "grant skips the owner check",
            vec![(
                "if iszero(eq(caller(), r0)) { revert(0, 0) }\n                sstore(map_slot(a_0, 4), 1)",
                "sstore(map_slot(a_0, 4), 1)".to_owned(),
            )],
            line_of("row 4", "grant a a"),
        ),
        // Seed 1's Alice owns the contract, so Bob's revoke must fail.
        (
            "revoke skips the owner check",
            vec![(
                "if iszero(eq(caller(), r0)) { revert(0, 0) }\n                sstore(map_slot(a_0, 4), 0)",
                "sstore(map_slot(a_0, 4), 0)".to_owned(),
            )],
            line_of("Seeded history: SplitMix64 seed 1", "revoke b f"),
        ),
        (
            "revoke leaves the permission",
            vec![("sstore(map_slot(a_0, 4), 0)", "sstore(map_slot(a_0, 4), 1)".to_owned())],
            line_of("row 2", "mint b a 2"),
        ),
        (
            "mint checks the recipient's permission",
            vec![("let r0 := sload(map_slot(caller(), 4))", "let r0 := sload(map_slot(a_0, 4))".to_owned())],
            line_of("row 1", "mint b a 2"),
        ),
        (
            "mint skips the minter check",
            vec![("if iszero(eq(r0, 1)) { revert(0, 0) }", String::new())],
            line_of("row 2", "mint b a 2"),
        ),
        (
            "mint credits the balance twice",
            vec![(mint_credit, "sstore(map_slot(a_0, 1), add(or(s5_2, shl(128, s5_3)), a_1))".to_owned())],
            line_of("row 1", "mint b a 2"),
        ),
        (
            "mint leaves the supply",
            vec![("sstore(0, or(s5_0, shl(128, s5_1)))", String::new())],
            line_of("row 1", "mint b a 2"),
        ),
        (
            "burn drops its supply write",
            vec![("sstore(0, or(s3_0, shl(128, s3_1)))", String::new())],
            line_of("row 1", "burn a 3"),
        ),
        // Bob burns the M − 7 just minted to him; Alice, the owner, holds only 7.
        (
            "burn debits the owner, not the caller",
            vec![
                ("let r2 := sload(map_slot(caller(), 1))", "let r2 := sload(map_slot(sload(3), 1))".to_owned()),
                (
                    "sstore(map_slot(caller(), 1), or(s3_2, shl(128, s3_3)))",
                    "sstore(map_slot(sload(3), 1), or(s3_2, shl(128, s3_3)))".to_owned(),
                ),
            ],
            line_of("edges", &format!("burn b {}", &*MAX - 7u8)),
        ),
        (
            "burn logs a transfer from zero",
            vec![(
                "log3(0, 32, 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, caller(), 0)",
                format!("log3(0, 32, 0x{transfer}, 0, caller())"),
            )],
            line_of("row 1", "burn a 3"),
        ),
        (
            "mint accepts the zero address",
            vec![(
                "if iszero(iszero(eq(a_0, 0))) { revert(0, 0) }\n                let r3 := sload(0)",
                "let r3 := sload(0)".to_owned(),
            )],
            line_of("row 3b", "mint b zero 1"),
        ),
        // Row 3c's supply 7 + M carries out of the high limb; without its trap the supply wraps to 6.
        (
            "credit loses its overflow trap",
            vec![(
                "fn_credit: if gt(t_18, sub(340282366920938463463374607431768211455, 1)) { revert(0, 0) }",
                String::new(),
            )],
            line_of("row 3c", &format!("mint b b {M}")),
        ),
        // Row 3a's 7 − 8 borrows from a zero high limb; without the traps the supply and balance wrap to M.
        (
            "debit loses its borrow traps",
            vec![
                ("fn_debit: if lt(t_16, 1) { revert(0, 0) }", String::new()),
                ("fn_debit: if lt(t_20, 1) { revert(0, 0) }", String::new()),
            ],
            line_of("row 3a", "burn a 8"),
        ),
    ];
    for (i, (what, edits, needle)) in mutants.iter().enumerate() {
        let dir = publish(&tmp.path().join(format!("m{i}")), &solc, EXPORT, Some(&declared("managed_token")));
        let mut yul = std::fs::read_to_string(dir.join("managed_token.yul")).unwrap();
        for edit in edits {
            yul = apply(&yul, edit, what);
        }
        swap_bytecode(&dir, &solc, &yul);
        let report = run(&dir, &anvil, "managed_token");
        assert!(
            report.failed.iter().any(|f| f.contains(needle.as_str())),
            "{what}: not caught at {needle}; failures {:#?}",
            report.failed.iter().take(5).collect::<Vec<_>>()
        );
        println!("{what}: caught at {needle}");
    }
}

/// The published managed token at `dir` is called directly by its owner H and through a deployed forwarder
/// F by H and by a sender E that holds nothing and has no permission. Every call must act as its immediate
/// caller, as the model predicts, and never as the transaction's origin. Returns the disagreements.
fn forwarded_failures(dir: &Path, anvil: &Path) -> Vec<String> {
    let p = artifacts::published(dir).unwrap();
    let node = Node::start(anvil).unwrap();
    let [h, b, e] = [0x11, 0x22, 0xe0].map(|byte| Address([byte; 20]));
    let supply = BigUint::from(100u8);
    let args = [h.word(), h.word(), to_word(&supply)].concat();
    let created = node.create_from(&h, &[p.creation.as_slice(), &args].concat(), 0).unwrap();
    let token = created.address.expect("the managed token deploys");
    let target = Address::parse(&token).unwrap();
    let (forwarder, _) = node.deploy(&evmtest::forwarder_creation(&target)).unwrap();
    let f = Address::parse(&forwarder.to_ascii_lowercase()).unwrap();
    let (mut model, _) = Managed::deploy(h, h, supply).unwrap();
    let amount = |v: u8| BigUint::from(v);
    let steps = [
        (h, None, Call::Grant { account: f }),
        // As F, a minter; as E, not.
        (e, Some(f), Call::Mint { to: b, value: amount(3) }),
        // As F, not the owner; as H, the owner.
        (h, Some(f), Call::Grant { account: e }),
        (h, Some(f), Call::Revoke { account: f }),
        (h, None, Call::Erc20(token::Call::Transfer { to: f, value: amount(10) })),
        // F burns its own 10; E holds nothing.
        (e, Some(f), Call::Burn { value: amount(4) }),
        // H's own burn through F burns F's balance, which no longer covers 7.
        (h, Some(f), Call::Burn { value: amount(7) }),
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
    let view = |signature: &str, words: &[[u8; 32]], want: BigUint, failed: &mut Vec<String>| {
        let data = [keccak256(signature.as_bytes())[..4].to_vec(), words.concat()].concat();
        let got = node.call(&token, &data, 0).unwrap();
        if got != Outcome::Returned(to_word(&want).to_vec()) {
            failed.push(format!("{signature} of {words:?}: {got:?}, model {want}"));
        }
    };
    view("totalSupply()", &[], model.ledger().total_supply(), &mut failed);
    for a in [h, b, e, f] {
        view("balanceOf(address)", &[a.word()], model.ledger().balance_of(a), &mut failed);
        view("isMinter(address)", &[a.word()], BigUint::from(u8::from(model.is_minter(a))), &mut failed);
    }
    failed
}

/// Calls through a deployed forwarder act as the forwarder, and a runtime that reads `origin()` in place of
/// `caller()` is caught. The `SCENARIOS` senders are impersonated, so `origin()` equals `caller()` there.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_managed_token_acts_for_its_immediate_caller() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let dir = publish(&tmp.path().join("managed_token"), &solc, EXPORT, Some(&declared("managed_token")));
    let failed = forwarded_failures(&dir, &anvil);
    assert!(failed.is_empty(), "{failed:#?}");
    let yul = std::fs::read_to_string(dir.join("managed_token.yul")).unwrap();
    assert!(yul.contains("caller()") && !yul.contains("origin()"));
    swap_bytecode(&dir, &solc, &yul.replace("caller()", "origin()"));
    let failed = forwarded_failures(&dir, &anvil);
    assert!(failed.len() >= 4, "a runtime that reads origin() must disagree on each authorization: {failed:#?}");
    println!("origin() mutant: {} disagreements, first {}", failed.len(), failed[0]);
}
