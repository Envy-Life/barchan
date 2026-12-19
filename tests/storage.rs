//! RFC 0002: the stored-counter wrapper, from configuration to replay.
//!
//! Most tests need no tools: they drive the real counter export through the wrapper's code generator, and use
//! a fake solc to publish a schema 3 directory for the replay checks. `stored_fixtures_run_on_anvil` needs
//! the pinned solc and Anvil (`RATTLE_EVM_SOLC`, `RATTLE_EVM_ANVIL`) and is ignored by default. It is not a
//! proved run: use `rattle-evm test rattle/examples/stored_counter` for that.

use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use rattle_evm::artifacts::{self, Options, WrapperFile};
use rattle_evm::codegen;
use rattle_evm::evmtest;
use rattle_evm::mir::export::{self, Export};
use rattle_evm::oracle::Oracle;
use rattle_evm::wrapper::Wrapper;

/// A named tampering of a published directory and a fragment of the diagnostic it must cause.
type Tamper<'a> = (&'a str, Box<dyn Fn(&Path) + 'a>, &'a str);

const CONFIG: &str = r#"{"version":1,"kind":"stored-counter","step":"increment","slot":0}"#;

fn text(name: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures").join(format!("{name}.txt"));
    std::fs::read_to_string(path).unwrap()
}

fn load(name: &str) -> Export {
    export::parse(&text(name)).unwrap()
}

fn wrapper(config: &str) -> Wrapper {
    Wrapper::parse(config.as_bytes()).unwrap()
}

fn yul(name: &str) -> String {
    codegen::contract(&load(name), Some(&wrapper(CONFIG))).unwrap().1
}

#[test]
fn endpoints_follow_the_rfc() {
    let (abi, _) = codegen::contract(&load("real-counter"), Some(&wrapper(CONFIG))).unwrap();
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
    let cases = [
        (
            load("real-counter"),
            r#"{"version":1,"kind":"stored-counter","step":"decrement","slot":0}"#,
            "`decrement` is not exported",
        ),
        (load("steps"), CONFIG, "exactly one exported function"),
        (u16_counter, CONFIG, "must take one u8 and return u8"),
    ];
    for (export, config, needle) in cases {
        let err = format!("{:#}", codegen::contract(&export, Some(&wrapper(config))).unwrap_err());
        assert!(err.contains(&export.target) && err.contains("EVM.json") && err.contains("field `step`"), "{err}");
        assert!(err.contains(needle), "{err}");
    }
}

/// A solc that prints fixed bytecode for the `Counter` object, so publication runs without the toolchain.
fn fake_solc(dir: &Path) -> PathBuf {
    let path = dir.join("solc");
    let evm = r#"{"evm":{"bytecode":{"object":"6000"},"deployedBytecode":{"object":"00"}}}"#;
    let script = format!(
        "#!/bin/sh\n[ \"$1\" = --version ] && {{ echo \"Version: 0.8.30+commit.73712a01.Linux.g++\"; exit; }}\ncat >/dev/null\necho '{{\"contracts\":{{\"counter.yul\":{{\"Counter\":{evm}}}}}}}'\n"
    );
    std::fs::write(&path, script).unwrap();
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    path
}

fn publish(out: &Path, solc: &Path, config: Option<&[u8]>) -> PathBuf {
    let bytes = text("real-counter").into_bytes();
    let export = export::parse(std::str::from_utf8(&bytes).unwrap()).unwrap();
    let parsed = config.map(|c| Wrapper::parse(c).unwrap());
    let opts = Options {
        export: &export,
        export_bytes: &bytes,
        out_root: out,
        solc,
        proof: json!({ "status": "unchecked" }),
        inputs: vec![],
    };
    let wrapper = parsed.as_ref().zip(config).map(|(wrapper, bytes)| WrapperFile { wrapper, bytes });
    artifacts::build_wrapped(&opts, wrapper).unwrap().dir
}

#[test]
fn wrapped_builds_record_schema_3_and_replay() {
    let tmp = tempfile::tempdir().unwrap();
    let solc = fake_solc(tmp.path());
    let config = format!("{CONFIG}\n");
    let dir = publish(&tmp.path().join("out"), &solc, Some(config.as_bytes()));

    let manifest: Value = serde_json::from_slice(&std::fs::read(dir.join("build.json")).unwrap()).unwrap();
    assert_eq!(manifest["schema"], "rattle-evm.build/3");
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
    let p = evmtest::published(&dir).unwrap();
    assert_eq!(p.wrapper, Some(wrapper(CONFIG)));

    // The same export without EVM.json is the unchanged pure contract under schema 2.
    let pure = publish(&tmp.path().join("pure"), &solc, None);
    let manifest: Value = serde_json::from_slice(&std::fs::read(pure.join("build.json")).unwrap()).unwrap();
    assert_eq!(manifest["schema"], "rattle-evm.build/2");
    assert!(!pure.join("EVM.json").exists());
    assert!(evmtest::published(&pure).unwrap().wrapper.is_none());
}

/// Each tampering is caught before a node starts: the Anvil path does not exist.
#[test]
fn edited_wrapped_artifacts_fail_replay_before_deployment() {
    let tmp = tempfile::tempdir().unwrap();
    let solc = fake_solc(tmp.path());
    let oracle = Oracle::parse("increment add 1").unwrap();
    let edit_manifest = |dir: &Path, f: &dyn Fn(&mut Value)| {
        let mut m: Value = serde_json::from_slice(&std::fs::read(dir.join("build.json")).unwrap()).unwrap();
        f(&mut m);
        std::fs::write(dir.join("build.json"), serde_json::to_string_pretty(&m).unwrap()).unwrap();
    };
    // Rewrites a file and its recorded output digest, so only the deeper checks can catch it.
    let rewrite = |dir: &Path, name: &str, bytes: &[u8]| {
        std::fs::write(dir.join(name), bytes).unwrap();
        let sha = artifacts::sha256_hex(bytes);
        edit_manifest(dir, &|m| m["outputs"][name] = json!({ "sha256": sha }));
    };
    let slot_one = br#"{"version":1,"kind":"stored-counter","step":"increment","slot":1}"#;
    let other_step = br#"{"version":1,"kind":"stored-counter","step":"other","slot":0}"#;
    let cases: Vec<Tamper> = vec![
        (
            "an edited EVM.json",
            Box::new(|d: &Path| std::fs::write(d.join("EVM.json"), slot_one).unwrap()),
            "EVM.json does not match",
        ),
        ("a removed EVM.json", Box::new(|d: &Path| std::fs::remove_file(d.join("EVM.json")).unwrap()), "EVM.json"),
        (
            "an invalid saved EVM.json",
            Box::new(|d: &Path| rewrite(d, "EVM.json", slot_one)),
            "saved EVM.json is invalid",
        ),
        (
            "a different saved step",
            Box::new(|d: &Path| rewrite(d, "EVM.json", other_step)),
            "does not match the saved EVM.json",
        ),
        (
            "an extra file",
            Box::new(|d: &Path| std::fs::write(d.join("notes.txt"), "x").unwrap()),
            "expected exactly the outputs",
        ),
        (
            "a recorded wrapper that disagrees",
            Box::new(|d: &Path| edit_manifest(d, &|m| m["wrapper"]["step"] = json!("other"))),
            "does not match the saved EVM.json",
        ),
        (
            "a recorded endpoint that disagrees",
            Box::new(|d: &Path| edit_manifest(d, &|m| m["endpoints"][0]["selector"] = json!("0x00000000"))),
            "`endpoints` differ",
        ),
        (
            "a dropped wrapper",
            Box::new(|d: &Path| edit_manifest(d, &|m| m["wrapper"] = Value::Null)),
            "expected exactly the outputs",
        ),
        (
            "edited Yul",
            Box::new(|d: &Path| rewrite(d, "counter.yul", b"object \"Counter\" {}")),
            "counter.yul is not what",
        ),
        ("an edited ABI", Box::new(|d: &Path| rewrite(d, "abi.json", b"[]\n")), "abi.json differs"),
    ];
    for (i, (what, tamper, needle)) in cases.iter().enumerate() {
        let out = tmp.path().join(format!("case{i}"));
        let dir = publish(&out, &solc, Some(CONFIG.as_bytes()));
        tamper(&dir);
        let err = match evmtest::run(&dir, Path::new("/nonexistent/anvil"), &oracle, None) {
            Ok(_) => panic!("{what}: replay passed"),
            Err(e) => format!("{e:#}"),
        };
        assert!(err.contains(needle) && !err.contains("anvil"), "{what}: {err}");
    }
}

/// End to end on the pinned solc and Anvil, from the real and hand-written exports. Not a proved run.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn stored_fixtures_run_on_anvil() {
    let solc = PathBuf::from(std::env::var("RATTLE_EVM_SOLC").expect("RATTLE_EVM_SOLC"));
    let anvil = PathBuf::from(std::env::var("RATTLE_EVM_ANVIL").expect("RATTLE_EVM_ANVIL"));
    let tmp = tempfile::tempdir().unwrap();
    for (fixture, k) in [("real-counter", 1), ("add_two", 2)] {
        let bytes = text(fixture).into_bytes();
        let export = export::parse(std::str::from_utf8(&bytes).unwrap()).unwrap();
        let w = wrapper(CONFIG);
        let opts = Options {
            export: &export,
            export_bytes: &bytes,
            out_root: &tmp.path().join(fixture),
            solc: &solc,
            proof: json!({ "status": "unchecked" }),
            inputs: vec![],
        };
        let built =
            artifacts::build_wrapped(&opts, Some(WrapperFile { wrapper: &w, bytes: CONFIG.as_bytes() })).unwrap();
        let oracle = Oracle::parse(&format!("increment add {k}")).unwrap();
        let report = evmtest::run(&built.dir, &anvil, &oracle, None).unwrap();
        for p in &report.passed {
            println!("{fixture}: PASS {p}");
        }
        assert!(report.failed.is_empty(), "{fixture}: {:#?}", report.failed);
    }
}
