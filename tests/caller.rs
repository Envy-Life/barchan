//! RFC 0003: the caller wrapper, from configuration to replay.
//!
//! Most tests need no tools: they drive the real counter export through the wrapper's code generator, and use
//! a fake solc to publish a schema 3 directory for the replay checks. The tests that compile and deploy need
//! the pinned solc and Anvil (`BARCHAN_SOLC`, `BARCHAN_ANVIL`) and are ignored by default. They are not
//! proved runs: use `barchan test rattle/examples/caller_a` for that.

mod common;

use std::path::{Path, PathBuf};

use serde_json::json;

use barchan::address::Address;
use barchan::artifacts;
use barchan::codegen;
use barchan::evmtest;
use barchan::mir::export;
use barchan::oracle::Oracle;
use barchan::tools::solc::Profile;
use barchan::wrapper::{Caller, Wrapper};
use common::{example_dir, fake_solc, load, manifest, swap_bytecode, text, tools, wrapper, write_manifest};

const A: &str = "0x1111111111111111111111111111111111111111";
const B: &str = "0x2222222211111111111111111111111111111111";

fn config(allowed: &str) -> String {
    format!(r#"{{"version":1,"kind":"caller","step":"increment","allowed":"{allowed}"}}"#)
}

fn yul(allowed: &str) -> String {
    codegen::contract(&load("real-counter"), Some(&wrapper(&config(allowed))), Profile::Default).unwrap().1
}

#[test]
fn the_example_policies_parse() {
    for (dir, allowed) in [("caller_a", A), ("caller_b", B)] {
        let file = Wrapper::load(&example_dir(dir)).unwrap().expect("an EVM.json");
        let want = Caller { step: "increment".into(), allowed: Address::parse(allowed).unwrap() };
        assert_eq!(file.wrapper, Wrapper::Caller(want));
        assert_eq!(file.wrapper.json().to_string(), config(allowed));
    }
}

#[test]
fn addresses_keep_all_20_bytes() {
    let (a, b) = (Address::parse(A).unwrap(), Address::parse(B).unwrap());
    assert_ne!(a, b);
    assert_eq!(a.word()[16..], b.word()[16..], "A and B share their low 128 bits");
    assert_eq!(a.word()[..12], [0; 12]);
    assert_eq!(a.word()[12..], a.0);
    let leading = "0x0000000011111111111111111111111111111111";
    assert_eq!(Address::parse(leading).unwrap().to_string(), leading);
}

#[test]
fn malformed_policies_name_the_field() {
    let zero = format!("0x{}", "0".repeat(40));
    let cases: Vec<(String, &str)> = vec![
        (config(&A[2..]), "field `allowed`: expected `0x`"),
        (config(&A[..41]), "field `allowed`: expected 40 hex digits"),
        (config(&format!("{A}1")), "field `allowed`: expected 40 hex digits"),
        (config(&A.replace('1', "A")), "field `allowed`: expected lowercase"),
        (config("0X1111111111111111111111111111111111111111"), "field `allowed`: expected `0x`"),
        (config("0x111111111111111111111111111111111111111\u{661}"), "field `allowed`: expected lowercase"),
        (config(&zero), "field `allowed`: the zero address"),
        (config(A).replace(&format!("\"{A}\""), "1234"), "field `allowed`: expected a quoted address"),
        (config(A).replace(&format!(",\"allowed\":\"{A}\""), ""), "field `allowed`: missing"),
        (config(A).replace("\"increment\"", "7"), "field `step`: expected a function name"),
        (config(A).replace("}", ",\"owner\":1}"), "field `owner`"),
        (config(A).replace("}", &format!(",\"allowed\":\"{B}\"}}")), "field `allowed`: duplicate"),
        // An escaped spelling of a key is the same key.
        (config(A).replace("}", &format!(",\"allow\\u0065d\":\"{B}\"}}")), "field `allowed`: duplicate"),
        (config(A).replace("\"version\":1", "\"version\":2"), "field `version`"),
        (config(A).replace("\"caller\"", "\"callers\""), "field `kind`"),
    ];
    for (text, needle) in cases {
        let err = format!("{:#}", Wrapper::parse(text.as_bytes()).expect_err(&text));
        assert!(err.contains(needle), "{text}\n  expected {needle:?} in {err:?}");
    }
}

#[test]
fn endpoints_follow_the_rfc() {
    let (abi, _) = codegen::contract(&load("real-counter"), Some(&wrapper(&config(A))), Profile::Default).unwrap();
    let got: Vec<(String, String)> = abi.functions.iter().map(|f| (f.signature(), f.selector_hex())).collect();
    assert_eq!(
        got,
        [("callerAddress()".into(), "0xfaa8aab1".into()), ("restrictedStep(uint8)".into(), "0xfc64263b".into())]
    );
    assert_eq!(
        abi.json(),
        json!([
            { "type": "function", "name": "callerAddress", "stateMutability": "view", "inputs": [],
              "outputs": [{ "name": "", "type": "address", "internalType": "address" }] },
            { "type": "function", "name": "restrictedStep", "stateMutability": "view",
              "inputs": [{ "name": "", "type": "uint8", "internalType": "uint8" }],
              "outputs": [{ "name": "", "type": "uint8", "internalType": "uint8" }] },
        ])
    );
}

/// Each case body, in order. The restricted step is decoded and checked by the dispatcher, then compares the
/// whole caller before its single call; nothing reads the origin or storage, and the pure endpoint is absent.
#[test]
fn the_restricted_case_checks_the_whole_caller_before_the_step() {
    for allowed in [A, B] {
        let text = yul(allowed);
        let getter = [
            "case 0xfaa8aab1 {",
            "if iszero(eq(calldatasize(), 4)) { revert(0, 0) }",
            "mstore(0, caller())",
            "return(0, 32)",
            "}",
        ];
        let compare = format!("if iszero(eq(caller(), {allowed})) {{ revert(0, 0) }}");
        let restricted = [
            "case 0xfc64263b {",
            "if iszero(eq(calldatasize(), 36)) { revert(0, 0) }",
            "let a_0 := calldataload(4)",
            "if gt(a_0, 255) { revert(0, 0) }",
            &compare,
            "mstore(0, fn_increment(a_0))",
            "return(0, 32)",
            "}",
            "default { revert(0, 0) }",
        ];
        let lines: Vec<&str> = text.lines().map(str::trim).collect();
        for expected in [&getter[..], &restricted[..]] {
            assert!(lines.windows(expected.len()).any(|w| w == expected), "missing {expected:#?} in\n{text}");
        }
        assert!(text.contains("if callvalue() { revert(0, 0) }"), "{text}");
        assert!(text.contains("if gt(p_0, 254) { revert(0, 0) }"), "the step keeps its guard:\n{text}");
        for absent in ["origin()", "sload", "sstore", "0xd6b46330"] {
            assert!(!text.contains(absent), "{absent} in\n{text}");
        }
    }
}

#[test]
fn policies_that_do_not_fit_the_export_name_the_crate_and_field() {
    let u16_counter = export::parse(&text("counter").replace(" u8", " u16")).unwrap();
    let decrement = config(A).replace("increment", "decrement");
    let cases = [
        (load("real-counter"), decrement, "`decrement` is not exported; the crate exports `increment`"),
        (load("steps"), config(A), "exactly one exported function, found steps::step_one, steps::step_three"),
        (u16_counter, config(A), "must take one u8 and return u8"),
    ];
    for (export, config, needle) in cases {
        let err = format!("{:#}", codegen::contract(&export, Some(&wrapper(&config)), Profile::Default).unwrap_err());
        assert!(err.contains(&export.target) && err.contains("EVM.json") && err.contains("field `step`"), "{err}");
        assert!(err.contains(needle), "{err}");
    }
}

/// Builds the real counter export into `<out>/counter/`, wrapped by `config`, and returns that directory.
fn publish(out: &Path, solc: &Path, config: &str) -> PathBuf {
    common::publish(out, solc, "real-counter", Some(config))
}

#[test]
fn caller_builds_record_the_policy_and_endpoints() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = publish(&tmp.path().join("out"), &fake_solc(tmp.path()), &config(A));
    let m = manifest(&dir);
    assert_eq!(m["schema"], "barchan.build/3");
    assert_eq!(m["wrapper"], json!({ "version": 1, "kind": "caller", "step": "increment", "allowed": A }));
    let item = json!({ "item": "counter::increment", "item_id": "13497052439866936802" });
    assert_eq!(
        m["endpoints"],
        json!([
            { "name": "callerAddress", "signature": "callerAddress()", "selector": "0xfaa8aab1", "inputs": [],
              "outputs": ["address"], "mutability": "view", "source_item": null },
            { "name": "restrictedStep", "signature": "restrictedStep(uint8)", "selector": "0xfc64263b",
              "inputs": ["uint8"], "outputs": ["uint8"], "mutability": "view", "source_item": item },
        ])
    );
    assert_eq!(std::fs::read_to_string(dir.join("EVM.json")).unwrap(), config(A));
    assert_eq!(artifacts::published(&dir).unwrap().wrapper, Some(wrapper(&config(A))));
}

/// Swapping in another valid policy is caught before a node starts, even with its output digest updated.
#[test]
fn replay_rejects_a_policy_that_does_not_match_the_build() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = publish(&tmp.path().join("out"), &fake_solc(tmp.path()), &config(A));
    let mut m = manifest(&dir);
    std::fs::write(dir.join("EVM.json"), config(B)).unwrap();
    m["outputs"]["EVM.json"]["sha256"] = json!(artifacts::sha256_hex(config(B).as_bytes()));
    write_manifest(&dir, &m);
    let oracle = Oracle::parse("increment add 1").unwrap();
    let err = match artifacts::published(&dir)
        .and_then(|p| evmtest::run(&p, Path::new("/nonexistent/anvil"), &oracle, None))
    {
        Ok(_) => panic!("replay passed with another policy"),
        Err(e) => format!("{e:#}"),
    };
    assert!(err.contains("`wrapper` does not match the saved EVM.json") && !err.contains("anvil"), "{err}");
}

/// Both policies end to end on the pinned solc and Anvil, from the real export. Not a proved run.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn caller_policies_run_on_anvil() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let oracle = Oracle::parse("increment add 1").unwrap();
    let mut runtimes = vec![];
    for (name, allowed) in [("a", A), ("b", B), ("c", "0x3333333333333333333333333333333333333333")] {
        let dir = publish(&tmp.path().join(name), &solc, &config(allowed));
        let report = evmtest::run(&artifacts::published(&dir).unwrap(), &anvil, &oracle, None).unwrap();
        for p in &report.passed {
            println!("{name}: PASS {p}");
        }
        assert!(report.failed.is_empty(), "{name}: {:#?}", report.failed);
        runtimes.push(std::fs::read(dir.join("runtime.hex")).unwrap());
    }
    assert_ne!(runtimes[0], runtimes[1], "changing only the policy changes the runtime");
}

/// Negative controls: each mutant runtime is wrong only in a way the sampled senders or selectors could
/// miss, and the matrix must report it.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_matrix_catches_partial_and_hidden_policies() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let compare = format!("if iszero(eq(caller(), {A})) {{ revert(0, 0) }}");
    let mask = |m: &str| format!("if iszero(eq(and(caller(), {m}), and({A}, {m}))) {{ revert(0, 0) }}");
    let high_32 = mask("0xffffffff00000000000000000000000000000000");
    let no_last_byte = mask("0xffffffffffffffffffffffffffffffffffffff00");
    let no_middle_byte = mask("0xffffffffffffffffffff00ffffffffffffffffff");
    let mutants: Vec<(&str, &str, String, &str)> = vec![
        ("compares the top 32 bits", &compare, high_32, "from 0x1111111111111111111111111111111111111110"),
        ("ignores the last byte", &compare, no_last_byte, "from 0x1111111111111111111111111111111111111110"),
        ("ignores a middle byte", &compare, no_middle_byte, "from 0x1111111111111111111110111111111111111111"),
        (
            "admits anyone after block 1",
            &compare,
            format!("if iszero(eq(caller(), {A})) {{ if iszero(gt(number(), 1)) {{ revert(0, 0) }} }}"),
            "disallowed opcodes [43]",
        ),
        (
            "ignores the selector's lowest bit",
            "switch shr(224, calldataload(0))",
            "switch or(shr(224, calldataload(0)), 1)".into(),
            "selector with its last byte flipped",
        ),
        ("rejects everyone", &compare, "revert(0, 0)".into(), "from the configured caller returns 42"),
    ];
    let oracle = Oracle::parse("increment add 1").unwrap();
    for (i, (what, from, to, needle)) in mutants.iter().enumerate() {
        let dir = publish(&tmp.path().join(format!("m{i}")), &solc, &config(A));
        let yul = std::fs::read_to_string(dir.join("counter.yul")).unwrap();
        assert_eq!(yul.matches(from).count(), 1, "{what}: `{from}` must occur once");
        swap_bytecode(&dir, &solc, &yul.replace(from, to));
        let report = evmtest::run(&artifacts::published(&dir).unwrap(), &anvil, &oracle, None).unwrap();
        assert!(report.failed.iter().any(|f| f.contains(needle)), "{what}: not caught; failures {:#?}", report.failed);
    }
}
