//! RFC 0018: typed external calls in a contract plan.
//!
//! `tests/fixtures/external/CONTRACT` calls a token-like contract by address. The plan has no items, so it lowers
//! over the hand-written `counter` export, whose functions it never calls. The tests without tools check the
//! JSON round trip, the plan-level diagnostics and the order of the lowered call. The ignored test needs the
//! pinned solc and Anvil (`BARCHAN_SOLC`, `BARCHAN_ANVIL`): it runs the plan against every answer of
//! `Double.yul` and a target without code, and expects success only for canonical return data.

mod common;

use std::path::{Path, PathBuf};

use serde_json::Value;

use barchan::address::Address;
use barchan::codegen::{self, abi::Mutability, abi::keccak256, abi::word, yul::object_name};
use barchan::contract::{Plan, PlanValue, Runner, Step};
use barchan::tools::anvil::{Mined, Node, Outcome};
use barchan::tools::solc::{self, Profile};
use barchan::wrapper::Wrapper;

use common::{load, tools};

/// The export the plan lowers over; the plan calls none of its functions.
const EXPORT: &str = "counter";

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/external").join(name)
}

fn plan() -> Plan {
    let file = Wrapper::load(&fixture("")).unwrap().expect("a CONTRACT");
    let Wrapper::Contract(plan) = file.wrapper else { panic!("CONTRACT declares a plan") };
    plan
}

/// The plan's `EVM.json` with `edit` applied, lowered as `build` would.
fn lower_edited(edit: impl FnOnce(&mut Value)) -> anyhow::Result<String> {
    let mut json = plan().file_json();
    edit(&mut json);
    let wrapper = Wrapper::parse(json.to_string().as_bytes())?;
    Ok(codegen::contract(&load(EXPORT), Some(&wrapper), Profile::Default)?.1)
}

#[test]
fn the_declared_plan_round_trips() {
    let plan = plan();
    let pull = plan.endpoints.iter().find(|e| e.name == "pull").unwrap();
    assert_eq!(
        pull.steps[0],
        Step::Extern {
            name: "transferFrom".into(),
            target: PlanValue::Arg(0),
            args: vec![PlanValue::Caller, PlanValue::This, PlanValue::Arg(1)],
        }
    );
    let again = match Wrapper::parse(plan.file_json().to_string().as_bytes()).unwrap() {
        Wrapper::Contract(p) => p,
        other => panic!("{other:?}"),
    };
    assert_eq!(again, plan);
    assert_eq!(plan.runner(), Runner::Scenarios);
    let (abi, _) = codegen::contract(&load(EXPORT), Some(&Wrapper::Contract(plan)), Profile::Default).unwrap();
    let mutability: Vec<(&str, Mutability)> = abi.functions.iter().map(|f| (f.name.as_str(), f.mutability)).collect();
    assert_eq!(
        mutability,
        [
            ("pay", Mutability::Nonpayable),
            ("pull", Mutability::Nonpayable),
            ("ask", Mutability::Nonpayable),
            ("poke", Mutability::Nonpayable),
            ("self", Mutability::View)
        ]
    );
}

/// A change to a plan's JSON.
type Edit = Box<dyn FnOnce(&mut Value)>;

/// The lowering checks a hand-written plan as the declarations do, naming the endpoint and step.
#[test]
fn plan_level_mistakes_are_rejected() {
    let cases: Vec<(Edit, &str)> = vec![
        (
            Box::new(|j| j["endpoints"][1]["steps"][0]["extern"] = "transferForm".into()),
            "extern `transferForm` is not declared",
        ),
        (
            Box::new(|j| j["endpoints"][1]["steps"][0]["target"] = "arg.1".into()),
            "field `target`: uint256 is not an address",
        ),
        (
            Box::new(|j| j["endpoints"][1]["steps"][0]["args"][1] = "arg.1".into()),
            "field `args[1]`: uint256 given for a address parameter of `transferFrom`",
        ),
        (
            Box::new(|j| j["endpoints"][1]["steps"][0]["args"] = serde_json::json!(["caller"])),
            "`transferFrom` takes 3 values, given 1",
        ),
        (Box::new(|j| j["endpoints"][1]["mutability"] = "view".into()), "a view endpoint calls another contract"),
        (Box::new(|j| j["endpoints"][4]["mutability"] = "pure".into()), "a pure endpoint reads `this`"),
        (Box::new(|j| j["endpoints"][2]["returns"][1] = "step.0.2".into()), "the external call has 2 results"),
        (Box::new(|j| j["externs"][1]["results"] = serde_json::json!(["uint64"])), "uint64 is unsupported"),
        (
            Box::new(|j| {
                let first = j["externs"][0].clone();
                j["externs"].as_array_mut().unwrap().push(first);
            }),
            "extern `transfer` is declared twice",
        ),
    ];
    let mut wrong = vec![];
    for (edit, needle) in cases {
        match lower_edited(edit) {
            Ok(_) => wrong.push(format!("{needle}\n  lowered")),
            Err(e) if !format!("{e:#}").contains(needle) => wrong.push(format!("{needle}\n  got: {e:#}")),
            Err(_) => {}
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The operands are bound before the call data is written, the code check precedes the call, and the return
/// data is checked for size before it is read and for encoding before it is used.
#[test]
fn a_call_checks_code_size_and_return_data_in_order() {
    let yul = lower_edited(|_| {}).unwrap();
    let selector = hex::encode(&keccak256(b"transferFrom(address,address,uint256)")[..4]);
    let order = [
        "let x0_target := a_0".to_owned(),
        "let x0_arg2 := a_1".to_owned(),
        "if iszero(extcodesize(x0_target)) { revert(0, 0) }".to_owned(),
        format!("mstore(0, shl(224, 0x{selector}))"),
        "mstore(68, x0_arg2)".to_owned(),
        "if iszero(call(gas(), x0_target, 0, 0, 100, 0, 0)) { revert(0, 0) }".to_owned(),
        "if iszero(eq(returndatasize(), 32)) { revert(0, 0) }".to_owned(),
        "returndatacopy(0, 0, 32)".to_owned(),
        "x0_0 := mload(0)".to_owned(),
        "if gt(x0_0, 1) { revert(0, 0) }".to_owned(),
        "if iszero(eq(x0_0, 1)) { revert(0, 0) }".to_owned(),
    ];
    let pull = &yul[yul.find(&format!("case 0x{}", hex::encode(&keccak256(b"pull(address,uint256)")[..4]))).unwrap()..];
    let mut at = 0;
    for line in order {
        let found = pull[at..].find(&line).unwrap_or_else(|| panic!("`{line}` after offset {at} in\n{pull}"));
        at += found + line.len();
    }
    assert!(yul.contains("if shr(160, x0_1) { revert(0, 0) }"), "quote's address result is checked");
}

/// How the double answers, by the mode in its slot 0.
const MODES: [&str; 9] =
    ["true", "false", "nothing", "31 bytes", "two words", "dirty bool", "revert", "dirty address", "33 bytes"];

fn call_data(signature: &str, words: &[[u8; 32]]) -> Vec<u8> {
    let mut data = keccak256(signature.as_bytes())[..4].to_vec();
    words.iter().for_each(|w| data.extend_from_slice(w));
    data
}

fn address_word(a: &str) -> [u8; 32] {
    Address::parse(a).unwrap().word()
}

/// Storage of the caller's slot 0 and the double's slots 0 to 7.
fn storage(node: &Node, caller: &str, double: &str) -> Vec<[u8; 32]> {
    let mut words = vec![node.storage_at(caller, 0).unwrap()];
    words.extend((0..8).map(|s| node.storage_at(double, s).unwrap()));
    words
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn only_canonical_answers_succeed_on_anvil() {
    let (solc_path, anvil) = tools();
    let export = load(EXPORT);
    let (_, yul) = codegen::contract(&export, Some(&Wrapper::Contract(plan())), Profile::Default).unwrap();
    let object = object_name(&export.crate_name);
    let code = solc::compile(&solc_path, &format!("{EXPORT}.yul"), &object, &yul, Profile::Default).unwrap();
    let double_code = solc::compile(
        &solc_path,
        "Double.yul",
        "Double",
        &std::fs::read_to_string(fixture("Double.yul")).unwrap(),
        Profile::Default,
    )
    .unwrap();
    let node = Node::start(&anvil).unwrap();
    let (caller, _) = node.deploy(&code.creation).unwrap();
    let (double, _) = node.deploy(&double_code.creation).unwrap();
    let sender = node.default_sender();
    let recipient = address_word("0x1111111111111111111111111111111111111111");

    // `self` returns the contract's own address.
    assert_eq!(
        node.call(&caller, &call_data("self()", &[]), 0).unwrap(),
        Outcome::Returned(address_word(&caller).to_vec())
    );

    let mut value = 100u128;
    for (mode, answer) in MODES.iter().enumerate() {
        node.set_storage_at(&double, 0, word(mode as u128)).unwrap();
        let cases = [
            ("pay", call_data("pay(address,address,uint256)", &[address_word(&double), recipient, word(value)])),
            ("pull", call_data("pull(address,uint256)", &[address_word(&double), word(value + 1)])),
            ("ask", call_data("ask(address)", &[address_word(&double)])),
            ("poke", call_data("poke(address)", &[address_word(&double)])),
        ];
        for (endpoint, data) in cases {
            let what = format!("{endpoint} with the double answering {answer}");
            let before = storage(&node, &caller, &double);
            let mined: Mined = node.transact(&caller, &data, 0).unwrap();
            let succeeds = match endpoint {
                "ask" => *answer == "two words",
                "poke" => *answer == "nothing",
                _ => *answer == "true",
            };
            assert_eq!(mined.success, succeeds, "{what}");
            let after = storage(&node, &caller, &double);
            if !succeeds {
                assert!(mined.logs.is_empty(), "{what}: {:?}", mined.logs);
                assert_eq!(after, before, "{what}: storage changed");
                continue;
            }
            // The double saw one call from the caller contract, with the selector and exact argument words.
            assert_eq!(after[2], word(u128::from_be_bytes(before[2][16..].try_into().unwrap()) + 1), "{what}: count");
            assert_eq!(after[3], address_word(&caller), "{what}: the double's caller");
            let (signature, words): (&str, Vec<[u8; 32]>) = match endpoint {
                "pay" => ("transfer(address,uint256)", vec![recipient, word(value)]),
                "pull" => (
                    "transferFrom(address,address,uint256)",
                    vec![sender.word(), address_word(&caller), word(value + 1)],
                ),
                "ask" => ("quote()", vec![]),
                _ => ("ping()", vec![]),
            };
            let selector = &keccak256(signature.as_bytes())[..4];
            assert_eq!(after[4][28..], *selector, "{what}: selector");
            assert_eq!(after[5], word(4 + 32 * words.len() as u128), "{what}: calldata size");
            for (k, w) in words.iter().enumerate() {
                assert_eq!(after[6 + k], *w, "{what}: argument {k}");
            }
            // The double's log precedes the caller's, which only `pay` emits.
            assert_eq!(mined.logs.len(), if endpoint == "pay" { 2 } else { 1 }, "{what}");
            assert_eq!(mined.logs[0].address.to_string(), double, "{what}");
            assert_eq!(mined.logs[0].topics, [word(0xca11)], "{what}");
            let paid = match endpoint {
                "pay" => {
                    let [_, log] = mined.logs.as_slice() else { panic!("{what}: {:?}", mined.logs) };
                    assert_eq!(log.address.to_string(), caller);
                    let topic = keccak256(b"Paid(address,address,uint256)");
                    assert_eq!(log.topics, [topic, address_word(&double), recipient], "{what}");
                    assert_eq!(log.data, word(value), "{what}");
                    word(value)
                }
                "pull" => word(value + 1),
                "ask" => word(1),
                _ => word(7),
            };
            assert_eq!(after[0], paid, "{what}: the caller's write");
            if endpoint == "ask" {
                let mut want = word(1).to_vec();
                want.extend(address_word(&caller));
                assert_eq!(node.call(&caller, &data, 0).unwrap(), Outcome::Returned(want), "{what}");
            }
        }
        value += 10;
    }

    // A target without code, and the sending account, which has none either, revert before any call. For
    // `poke`, which expects no return data, only the code check rejects them.
    let before = storage(&node, &caller, &double);
    for target in [address_word("0x000000000000000000000000000000000000dead"), sender.word()] {
        for data in [
            call_data("pay(address,address,uint256)", &[target, recipient, word(1)]),
            call_data("poke(address)", &[target]),
        ] {
            let mined = node.transact(&caller, &data, 0).unwrap();
            assert!(!mined.success && mined.logs.is_empty());
        }
    }
    assert_eq!(storage(&node, &caller, &double), before);
}
