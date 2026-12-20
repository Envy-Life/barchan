//! RFC 0006: the ledger plan, from lowering to mined transactions.
//!
//! The tools-free tests lower `rattle/examples/ledger/EVM.json` over the real `balance_math` export, which has the
//! same two items, and check the Yul and ABI. The `#[ignore]`d tests need the pinned solc and Anvil
//! (`RATTLE_EVM_SOLC`, `RATTLE_EVM_ANVIL`): they run the example's `SCENARIOS` against the ledger model and
//! check that the runner rejects mutant runtimes. They are not proved runs: use
//! `rattle-evm test rattle/examples/ledger`.

mod common;

use std::path::{Path, PathBuf};

use rattle_evm::codegen;
use rattle_evm::evmtest::{self, Report};
use rattle_evm::oracle::Oracle;
use rattle_evm::scenarios::Scenarios;

use common::{load, publish, swap_bytecode, tools, wrapper};

/// The real export of `balance_math`, whose items the ledger calls.
const MATH: &str = "contract/real-balance_math";

fn example(name: &str, file: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("rattle/examples").join(name).join(file);
    std::fs::read_to_string(path).unwrap()
}

/// Replaces exactly one occurrence of `from`.
fn edit(text: &str, from: &str, to: &str) -> String {
    assert_eq!(text.matches(from).count(), 1, "`{from}` must occur once in\n{text}");
    text.replacen(from, to, 1)
}

#[test]
fn the_ledger_lowers_to_the_rfc_abi() {
    let (abi, yul) = codegen::contract(&load(MATH), Some(&wrapper(&example("ledger", "EVM.json")))).unwrap();
    let got: Vec<String> = abi.functions.iter().map(|f| f.signature()).collect();
    assert_eq!(got, ["totalSupply()", "balanceOf(address)", "move(address,uint256)"]);
    let json = abi.json();
    assert_eq!(json[3]["type"], "constructor");
    assert_eq!(json[4]["name"], "Moved");
    // `move` calls two items, so its manifest names no single source item.
    assert_eq!(abi.functions[2].source, None);
    for needle in [
        "if callvalue() { revert(0, 0) }\n        if iszero(eq(codesize(), add(add(dataoffset(\"Runtime\"), datasize(\"Runtime\")), 64))) { revert(0, 0) }",
        "let a_0 := mload(0)\n        if shr(160, a_0) { revert(0, 0) }",
        "sstore(0, a_1)",
        "sstore(map_slot(a_0, 1), a_1)",
        "switch eq(caller(), a_0)",
        "let r6 := sload(map_slot(caller(), 1))",
        "let s8_0, s8_1, s8_2, s8_3 := fn_move_balance(",
        "sstore(map_slot(caller(), 1), or(s8_0, shl(128, s8_1)))",
        "function map_slot(key, parent) -> s {",
    ] {
        assert!(yul.contains(needle), "missing `{needle}` in\n{yul}");
    }
    // The topic is the event signature's hash: keccak256("Moved(address,address,uint256)").
    let topic = hex::encode(rattle_evm::codegen::abi::keccak256(b"Moved(address,address,uint256)"));
    assert!(yul.contains(&format!("log3(0, 32, 0x{topic}, caller(), a_0)")), "{yul}");
}

#[test]
fn ledger_plans_that_break_the_declarations_are_rejected() {
    let e = load(MATH);
    let plan = example("ledger", "EVM.json");
    let cases = [
        (
            edit(
                &plan,
                "\"name\": \"totalSupply\",\n      \"mutability\": \"view\"",
                "\"name\": \"totalSupply\",\n      \"mutability\": \"pure\"",
            ),
            "a pure endpoint reads",
        ),
        (
            edit(
                &plan,
                "\"name\": \"move\",\n      \"mutability\": \"nonpayable\"",
                "\"name\": \"move\",\n      \"mutability\": \"view\"",
            ),
            "a view endpoint writes",
        ),
        (edit(&plan, "\"value\": \"step.8.1\"", "\"value\": \"arg.0\""), "address is written to `balances`"),
        (
            edit(&plan, "\"step.6.0\",\n                \"step.7.0\"", "\"step.3.0\",\n                \"step.7.0\""),
            "no earlier step 3",
        ),
    ];
    for (config, needle) in cases {
        let err = match codegen::contract(&e, Some(&wrapper(&config))) {
            Ok(_) => panic!("accepted:\n{config}"),
            Err(err) => format!("{err:#}"),
        };
        assert!(err.contains(needle), "{needle}: {err}");
    }
    for (config, needle) in [
        (edit(&plan, "\"root\": 1", "\"root\": 0"), "repeats the name or root"),
        (
            edit(&plan, "\"keys\": [\n        \"address\"\n      ]", "\"keys\": [\n        \"uint256\"\n      ]"),
            "keys are unsupported",
        ),
    ] {
        let err = format!("{:#}", rattle_evm::wrapper::Wrapper::parse(config.as_bytes()).unwrap_err());
        assert!(err.contains(needle), "{needle}: {err}");
    }
}

fn published(tmp: &Path, name: &str, example_name: &str, solc: &Path) -> PathBuf {
    publish(&tmp.join(name), solc, MATH, Some(&example(example_name, "EVM.json")))
}

fn scenarios(dir: &Path, anvil: &Path, example_name: &str) -> Report {
    let oracle = Oracle::parse(&example(example_name, "ORACLE")).unwrap();
    let scenarios = Scenarios::parse(&example(example_name, "SCENARIOS")).unwrap();
    evmtest::run_scenarios(dir, anvil, &oracle, &scenarios).unwrap().0
}

#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_ledger_scenarios_run_on_anvil() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    for name in ["ledger", "ledger_alt"] {
        let dir = published(tmp.path(), name, name, &solc);
        let report = scenarios(&dir, &anvil, name);
        assert!(report.failed.is_empty(), "{name}: {:#?}", report.failed);
        assert!(report.passed.len() > 100, "{name}: only {} checks", report.passed.len());
    }
    // The deployment record (D9) has one entry per transaction and is the same on a fresh node.
    let dir = tmp.path().join("ledger").join("balance_math");
    let oracle = Oracle::parse(&example("ledger", "ORACLE")).unwrap();
    let s = Scenarios::parse(&example("ledger", "SCENARIOS")).unwrap();
    let (_, first) = evmtest::run_scenarios(&dir, &anvil, &oracle, &s).unwrap();
    let (_, second) = evmtest::run_scenarios(&dir, &anvil, &oracle, &s).unwrap();
    assert_eq!(first, second);
    assert_eq!(first["schema"], evmtest::DEPLOYMENT_SCHEMA);
    assert_eq!(first["steps"].as_array().unwrap().len(), s.steps.len());
}

/// Negative controls: each mutant runtime differs from the generated Yul in one place, and the runner must
/// report it on the named step.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_runner_catches_mutant_runtimes() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let topic = hex::encode(rattle_evm::codegen::abi::keccak256(b"Moved(address,address,uint256)"));
    let mutants = [
        (
            "the balances use another root",
            "let r6 := sload(map_slot(caller(), 1))".to_owned(),
            "let r6 := sload(map_slot(caller(), 2))".to_owned(),
            "line 16 `move alice bob 4`",
        ),
        (
            "the credit is never written",
            "sstore(map_slot(a_0, 1), or(s8_2, shl(128, s8_3)))".to_owned(),
            String::new(),
            "line 16 `move alice bob 4`",
        ),
        (
            "the event has the wrong topic",
            format!("log3(0, 32, 0x{topic}, caller(), a_0)"),
            "log3(0, 32, 0x01, caller(), a_0)".to_owned(),
            "line 16 `move alice bob 4`",
        ),
        (
            "a self-move takes the distinct branch",
            "switch eq(caller(), a_0)".to_owned(),
            "switch 0".to_owned(),
            "line 18 `move bob bob 4`",
        ),
        (
            "the self-move skips its balance check",
            "if iszero(iszero(eq(s4_0, 0))) { revert(0, 0) }".to_owned(),
            String::new(),
            "line 19 `move bob bob 5`",
        ),
        (
            "the constructor accepts a zero holder",
            "if iszero(iszero(eq(a_0, 0))) { revert(0, 0) }\n        sstore".to_owned(),
            "sstore".to_owned(),
            "line 9 `deploy alice zero 10`",
        ),
    ];
    for (i, (what, from, to, needle)) in mutants.iter().enumerate() {
        let dir = published(tmp.path(), &format!("m{i}"), "ledger", &solc);
        let yul = std::fs::read_to_string(dir.join("balance_math.yul")).unwrap();
        swap_bytecode(&dir, &solc, &edit(&yul, from, to));
        let report = scenarios(&dir, &anvil, "ledger");
        assert!(report.failed.iter().any(|f| f.contains(needle)), "{what}: not caught; failures {:#?}", report.failed);
    }
}

/// D8: test-only plans over the same export, published through the production lowering. A two-key map stores
/// each owner-spender entry at the Solidity position, so exchanging the keys moves it. A write and a log
/// followed by a failing check leave neither behind.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn nested_maps_and_late_reverts_run_on_anvil() {
    use rattle_evm::address::Address;
    use rattle_evm::codegen::abi::{keccak256, word};
    use rattle_evm::layout;
    use rattle_evm::tools::anvil::{Node, Outcome};

    let plan = serde_json::json!({
        "version": 2, "kind": "contract", "items": [],
        "state": [
            { "name": "allowances", "root": 2, "keys": ["address", "address"], "type": "uint256" },
            { "name": "last", "root": 3, "keys": [], "type": "uint256" }
        ],
        "events": [{ "name": "Poked", "fields": [{ "type": "uint256", "indexed": false }] }],
        "endpoints": [
            { "name": "approve", "mutability": "nonpayable", "inputs": ["address", "uint256"],
              "steps": [{ "write": "allowances", "keys": ["caller", "arg.0"], "value": "arg.1" }], "returns": [] },
            { "name": "allowance", "mutability": "view", "inputs": ["address", "address"],
              "steps": [{ "read": "allowances", "keys": ["arg.0", "arg.1"] }], "returns": ["step.0.0"] },
            { "name": "poke", "mutability": "nonpayable", "inputs": ["uint256"],
              "steps": [
                  { "write": "last", "keys": [], "value": "arg.0" },
                  { "emit": "Poked", "args": ["arg.0"] },
                  { "require": { "ne": ["arg.0", "const.uint256.0"] } }
              ], "returns": [] }
        ]
    })
    .to_string();
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let dir = publish(tmp.path(), &solc, MATH, Some(&plan));
    let creation = rattle_evm::artifacts::published(&dir).unwrap().creation;
    let node = Node::start(&anvil).unwrap();
    let (a, b) = (
        Address::parse("0x1111111111111111111111111111111111111111").unwrap(),
        Address::parse("0x2222222211111111111111111111111111111111").unwrap(),
    );
    let address = node.create_from(&a, &creation, 0).unwrap().address.unwrap();
    let call = |sig: &str, words: &[[u8; 32]]| [&keccak256(sig.as_bytes())[..4], &words.concat()].concat();

    // a approves b for 5, b approves a for 9.
    for (owner, spender, v) in [(a, b, 5), (b, a, 9)] {
        let mined = node
            .transact_from(&owner, &address, &call("approve(address,uint256)", &[spender.word(), word(v)]), 0)
            .unwrap();
        assert!(mined.success);
        let stores = node.trace(&mined.hash).unwrap().stores;
        assert_eq!(stores.len(), 1);
        assert_eq!(stores[0].slot, layout::nested(2, &[owner, spender]), "owner first, spender second");
        assert_eq!(node.storage_word(&address, &layout::nested(2, &[owner, spender])).unwrap(), word(v));
    }
    for (owner, spender, v) in [(a, b, 5), (b, a, 9), (a, a, 0)] {
        let got = node.call(&address, &call("allowance(address,address)", &[owner.word(), spender.word()]), 0).unwrap();
        assert_eq!(got, Outcome::Returned(word(v).to_vec()), "allowance({owner}, {spender})");
    }

    let ok = node.transact_from(&a, &address, &call("poke(uint256)", &[word(7)]), 0).unwrap();
    assert!(ok.success && ok.logs.len() == 1);
    let late = node.transact_from(&a, &address, &call("poke(uint256)", &[word(0)]), 0).unwrap();
    assert!(!late.success && late.logs.is_empty());
    let trace = node.trace(&late.hash).unwrap();
    assert_eq!(trace.stores.len(), 1, "the write ran before the failing check");
    assert_eq!(node.storage_word(&address, &layout::nested(3, &[])).unwrap(), word(7), "and was rolled back");
}
