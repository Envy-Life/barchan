//! RFC 0002: the stored-counter wrapper, from configuration to replay.
//!
//! Most tests need no tools: they drive the real counter export through the wrapper's code generator, and use
//! a fake solc to publish a schema 3 directory for the replay checks. `stored_fixtures_run_on_anvil` needs
//! the pinned solc and Anvil (`BARCHAN_SOLC`, `BARCHAN_ANVIL`) and is ignored by default. It is not a
//! proved run: use `barchan test rattle/examples/stored_counter` for that.

mod common;

use std::path::Path;

use serde_json::{Value, json};

use barchan::artifacts;
use barchan::codegen;
use barchan::evmtest;
use barchan::mir::export;
use barchan::oracle::Oracle;
use barchan::tools::solc::Profile;
use common::{fake_solc, load, manifest, publish, swap_bytecode, text, tools, wrapper, write_manifest};

const CONFIG: &str = r#"{"version":1,"kind":"stored-counter","step":"increment","slot":0}"#;

fn yul(name: &str) -> String {
    codegen::contract(&load(name), Some(&wrapper(CONFIG)), Profile::Default).unwrap().1
}

#[test]
fn endpoints_follow_the_rfc() {
    let (abi, _) = codegen::contract(&load("real-counter"), Some(&wrapper(CONFIG)), Profile::Default).unwrap();
    let got: Vec<(String, String)> = abi.functions.iter().map(|f| (f.signature(), f.selector_hex())).collect();
    assert_eq!(got, [("get()".into(), "0x6d4ce63c".into()), ("increment()".into(), "0xd09de08a".into())]);
    assert_eq!(
        abi.json(),
        json!([
            { "type": "function", "name": "get", "stateMutability": "view", "inputs": [],
              "outputs": [{ "name": "", "type": "uint8", "internalType": "uint8" }] },
            { "type": "function", "name": "increment", "stateMutability": "nonpayable", "inputs": [], "outputs": [] },
        ])
    );
}

/// Each case body, in order. The increment validates the stored word, calls the function once, validates
/// its result and stores once; nothing else writes storage, and the pure endpoint is not exposed.
#[test]
fn the_case_bodies_validate_before_the_single_store() {
    let text = yul("real-counter");
    let get = [
        "case 0x6d4ce63c {",
        "if iszero(eq(calldatasize(), 4)) { revert(0, 0) }",
        "let s := sload(0)",
        "if gt(s, 255) { revert(0, 0) }",
        "mstore(0, s)",
        "return(0, 32)",
        "}",
    ];
    let increment = [
        "case 0xd09de08a {",
        "if iszero(eq(calldatasize(), 4)) { revert(0, 0) }",
        "let s := sload(0)",
        "if gt(s, 255) { revert(0, 0) }",
        "let next := fn_increment(s)",
        "if gt(next, 255) { revert(0, 0) }",
        "sstore(0, next)",
        "return(0, 0)",
        "}",
        "default { revert(0, 0) }",
    ];
    let lines: Vec<&str> = text.lines().map(str::trim).collect();
    for expected in [&get[..], &increment[..]] {
        assert!(lines.windows(expected.len()).any(|w| w == expected), "missing {expected:#?} in\n{text}");
    }
    assert_eq!(text.matches("sstore(").count(), 1, "{text}");
    assert_eq!(text.matches("fn_increment(s)").count(), 1, "{text}");
    assert!(text.contains("if callvalue() { revert(0, 0) }"), "{text}");
    assert!(!text.contains("0xd6b46330"), "the pure increment(uint8) is exposed:\n{text}");
    assert!(text.contains("function fn_increment(p_0) -> r {") && text.contains("if gt(p_0, 254) { revert(0, 0) }"));
    // The add-two step keeps its own bound.
    assert!(yul("add_two").contains("if gt(p_0, 253) { revert(0, 0) }"));
}

#[test]
fn configurations_that_do_not_fit_the_export_name_the_crate_and_field() {
    let u16_counter = export::parse(&text("counter").replace(" u8", " u16")).unwrap();
    let decrement = r#"{"version":1,"kind":"stored-counter","step":"decrement","slot":0}"#;
    let qualified = r#"{"version":1,"kind":"stored-counter","step":"counter::increment","slot":0}"#;
    let cases = [
        (load("real-counter"), decrement, "`decrement` is not exported; the crate exports `increment`"),
        (load("real-counter"), qualified, "the crate exports `increment` (counter::increment)"),
        (load("steps"), CONFIG, "exactly one exported function, found steps::step_one, steps::step_three"),
        (u16_counter, CONFIG, "must take one u8 and return u8"),
    ];
    for (export, config, needle) in cases {
        let err = format!("{:#}", codegen::contract(&export, Some(&wrapper(config)), Profile::Default).unwrap_err());
        assert!(err.contains(&export.target) && err.contains("EVM.json") && err.contains("field `step`"), "{err}");
        assert!(err.contains(needle), "{err}");
    }
}

#[test]
fn wrapped_builds_record_schema_3_and_replay() {
    let tmp = tempfile::tempdir().unwrap();
    let solc = fake_solc(tmp.path());
    let config = format!("{CONFIG}\n");
    let dir = publish(&tmp.path().join("out"), &solc, "real-counter", Some(&config));

    let manifest = manifest(&dir);
    assert_eq!(manifest["schema"], "barchan.build/3");
    assert_eq!(manifest["wrapper"], wrapper(CONFIG).json());
    assert_eq!(
        manifest["mir"],
        json!({ "schema": 2, "items": [{ "item": "counter::increment", "item_id": "13497052439866936802" }] })
    );
    let endpoints = manifest["endpoints"].as_array().unwrap();
    assert_eq!(endpoints[0]["source_item"], Value::Null);
    assert_eq!(endpoints[1]["source_item"]["item"], "counter::increment");
    assert_eq!(endpoints[1]["mutability"], "nonpayable");
    let digest = artifacts::sha256_hex(config.as_bytes());
    assert_eq!(manifest["inputs"]["EVM.json"]["sha256"], digest);
    assert_eq!(manifest["outputs"]["EVM.json"]["sha256"], digest);
    assert_eq!(std::fs::read_to_string(dir.join("EVM.json")).unwrap(), config);
    let p = artifacts::published(&dir).unwrap();
    assert_eq!(p.wrapper, Some(wrapper(CONFIG)));

    // The same export without EVM.json is the unchanged pure contract under schema 2.
    let pure = publish(&tmp.path().join("pure"), &solc, "real-counter", None);
    assert_eq!(common::manifest(&pure)["schema"], "barchan.build/2");
    assert!(!pure.join("EVM.json").exists());
    assert!(artifacts::published(&pure).unwrap().wrapper.is_none());
    // A pure directory may not hold an EVM.json, not even a dangling link.
    std::os::unix::fs::symlink(tmp.path().join("nowhere"), pure.join("EVM.json")).unwrap();
    let err = format!("{:#}", artifacts::published(&pure).err().expect("a pure directory with EVM.json"));
    assert!(err.contains("has EVM.json but schema"), "{err}");
}

/// A change to a published wrapped directory.
enum Tamper {
    /// Overwrite a file, leaving its recorded digest stale.
    Write(&'static str, &'static str),
    Remove(&'static str),
    /// Overwrite a file and record its new output digest, so only the deeper checks can catch it.
    Rewrite(&'static str, &'static str),
    Manifest(fn(&mut Value)),
}

impl Tamper {
    fn apply(&self, dir: &Path) {
        let edit_manifest = |f: &dyn Fn(&mut Value)| {
            let mut m = manifest(dir);
            f(&mut m);
            write_manifest(dir, &m);
        };
        match self {
            Tamper::Write(name, text) => std::fs::write(dir.join(name), text).unwrap(),
            Tamper::Remove(name) => std::fs::remove_file(dir.join(name)).unwrap(),
            Tamper::Rewrite(name, text) => {
                std::fs::write(dir.join(name), text).unwrap();
                let sha = artifacts::sha256_hex(text.as_bytes());
                edit_manifest(&|m| m["outputs"][*name] = json!({ "sha256": sha }));
            }
            Tamper::Manifest(f) => edit_manifest(f),
        }
    }
}

/// Each tampering is caught before a node starts: the Anvil path does not exist.
#[test]
fn edited_wrapped_artifacts_fail_replay_before_deployment() {
    const SLOT_ONE: &str = r#"{"version":1,"kind":"stored-counter","step":"increment","slot":1}"#;
    const OTHER_STEP: &str = r#"{"version":1,"kind":"stored-counter","step":"other","slot":0}"#;
    const SPACED: &str = r#"{"version":1, "kind":"stored-counter","step":"increment","slot":0}"#;
    let cases = [
        ("an edited EVM.json", Tamper::Write("EVM.json", SLOT_ONE), "EVM.json does not match"),
        ("a removed EVM.json", Tamper::Remove("EVM.json"), "EVM.json"),
        ("an invalid saved EVM.json", Tamper::Rewrite("EVM.json", SLOT_ONE), "saved EVM.json is invalid"),
        ("a different saved step", Tamper::Rewrite("EVM.json", OTHER_STEP), "does not match the saved EVM.json"),
        ("respaced EVM.json", Tamper::Rewrite("EVM.json", SPACED), "EVM.json input digest does not match"),
        ("an extra file", Tamper::Write("notes.txt", "x"), "expected exactly the outputs"),
        (
            "a recorded wrapper that disagrees",
            Tamper::Manifest(|m| m["wrapper"]["step"] = json!("other")),
            "does not match the saved EVM.json",
        ),
        (
            "a recorded endpoint that disagrees",
            Tamper::Manifest(|m| m["endpoints"][0]["selector"] = json!("0x00000000")),
            "`endpoints` differ",
        ),
        (
            "a recorded MIR item that disagrees",
            Tamper::Manifest(|m| m["mir"]["items"][0]["item_id"] = json!("1")),
            "`mir` does not describe mir.txt",
        ),
        ("a dropped wrapper", Tamper::Manifest(|m| m["wrapper"] = Value::Null), "expected exactly the outputs"),
        ("edited Yul", Tamper::Rewrite("counter.yul", "object \"Counter\" {}"), "counter.yul is not what"),
        ("an edited ABI", Tamper::Rewrite("abi.json", "[]\n"), "abi.json differs"),
    ];
    let tmp = tempfile::tempdir().unwrap();
    let solc = fake_solc(tmp.path());
    let oracle = Oracle::parse("increment add 1").unwrap();
    for (i, (what, tamper, needle)) in cases.iter().enumerate() {
        let dir = publish(&tmp.path().join(format!("case{i}")), &solc, "real-counter", Some(CONFIG));
        tamper.apply(&dir);
        let err = match artifacts::published(&dir)
            .and_then(|p| evmtest::run(&p, Path::new("/nonexistent/anvil"), &oracle, None))
        {
            Ok(_) => panic!("{what}: replay passed"),
            Err(e) => format!("{e:#}"),
        };
        assert!(err.contains(needle) && !err.contains("anvil"), "{what}: {err}");
    }
}

/// End to end on the pinned solc and Anvil, from the real and hand-written exports. Not a proved run.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn stored_fixtures_run_on_anvil() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    for (fixture, k) in [("real-counter", 1), ("add_two", 2)] {
        let dir = publish(&tmp.path().join(fixture), &solc, fixture, Some(CONFIG));
        let oracle = Oracle::parse(&format!("increment add {k}")).unwrap();
        let report = evmtest::run(&artifacts::published(&dir).unwrap(), &anvil, &oracle, None).unwrap();
        for p in &report.passed {
            println!("{fixture}: PASS {p}");
        }
        assert!(report.failed.is_empty(), "{fixture}: {:#?}", report.failed);
    }
}

/// Negative controls for the mined-transaction checks: each mutant runtime differs from the published Yul
/// only where an `eth_call` cannot see it, and the matrix must report it. The mutant replaces the bytecode
/// files with their digests updated, which replay accepts because it does not recompile.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn mined_checks_catch_what_simulation_misses() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    // Under a mined transaction's 1,000,000 gas `lt(gas(), 5000000)` is 1; under `eth_call` it is 0.
    let mutants = [
        (
            "get() writes at 100",
            "mstore(0, s)",
            "if eq(s, 100) { sstore(1, 1) } mstore(0, s)",
            "get() ran SSTOREs [slot 1 := 1]",
        ),
        ("get() lies when mined", "mstore(0, s)", "mstore(0, add(s, lt(gas(), 5000000)))", "mined get() returned 0x"),
        (
            "increment() returns data when mined",
            "return(0, 0)",
            "return(0, mul(32, lt(gas(), 5000000)))",
            "mined increment() returned 0x",
        ),
    ];
    let oracle = Oracle::parse("increment add 1").unwrap();
    for (i, (what, from, to, needle)) in mutants.iter().enumerate() {
        let dir = publish(&tmp.path().join(format!("m{i}")), &solc, "real-counter", Some(CONFIG));
        let yul = std::fs::read_to_string(dir.join("counter.yul")).unwrap();
        assert_eq!(yul.matches(from).count(), 1, "{what}: `{from}` must occur once");
        swap_bytecode(&dir, &solc, &yul.replace(from, to));
        let report = evmtest::run(&artifacts::published(&dir).unwrap(), &anvil, &oracle, None).unwrap();
        assert!(report.failed.iter().any(|f| f.contains(needle)), "{what}: not caught; failures {:#?}", report.failed);
    }
}
