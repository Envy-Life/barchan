//! RFC 0007: the token's independent fixtures.
//!
//! `tests/fixtures/token/` holds the ABI and event vectors, hand-derived call sequences and a Solidity
//! reference token. None of them is compiler output. The tests that need the pinned solc read it from
//! `RATTLE_EVM_SOLC` and are ignored by default.

use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

use rattle_evm::codegen::abi::keccak256;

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
