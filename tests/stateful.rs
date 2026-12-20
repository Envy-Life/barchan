//! RFC 0006: storage positions and the Anvil transaction tools that stateful contracts rely on.
//!
//! `layout_matches_the_recorded_vectors` needs no tools: it checks `layout::nested` against `layout.txt`.
//! The ignored tests need the pinned solc and Anvil (`RATTLE_EVM_SOLC`, `RATTLE_EVM_ANVIL`).
//! `layout_vectors_come_from_solc` records where solc's own layout (`Layout.sol`) stores each entry and
//! compares it with `layout.txt`; `RATTLE_EVM_BLESS=1` rewrites the file. `transactions_from_any_sender`
//! exercises impersonated senders, logs, late reverts, failed creation and 32-byte slots with `Probe.yul`.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde_json::{Value, json};

use rattle_evm::address::Address;
use rattle_evm::codegen::abi::{keccak256, word};
use rattle_evm::layout;
use rattle_evm::tools::anvil::Node;
use rattle_evm::tools::solc;

/// Keys that differ only above bit 127 (the two caller examples), only in the low byte, and the extremes.
const KEYS: [&str; 5] = [
    "0x0000000000000000000000000000000000000000",
    "0x0000000000000000000000000000000000000001",
    "0x1111111111111111111111111111111111111111",
    "0x2222222211111111111111111111111111111111",
    "0xffffffffffffffffffffffffffffffffffffffff",
];
/// Owner and spender index pairs into `KEYS` for the nested mapping. Each pair also appears swapped.
const PAIRS: [(usize, usize); 4] = [(2, 3), (3, 2), (0, 4), (4, 0)];

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/stateful").join(name)
}

fn address(s: &str) -> Address {
    Address::parse(s).unwrap()
}

fn tool(var: &str) -> PathBuf {
    PathBuf::from(std::env::var(var).unwrap_or_else(|_| panic!("{var} is not set")))
}

/// One `layout.txt` line: a root, its keys outermost first, and the slot.
fn parse_vectors(text: &str) -> Vec<(u64, Vec<Address>, [u8; 32])> {
    let lines = text.lines().filter(|l| !l.is_empty() && !l.starts_with('#'));
    lines
        .map(|l| {
            let fields: Vec<&str> = l.split_whitespace().collect();
            let (slot, rest) = fields.split_last().unwrap();
            let slot = hex::decode(slot.strip_prefix("0x").unwrap()).unwrap().try_into().unwrap();
            (rest[0].parse().unwrap(), rest[1..].iter().map(|k| address(k)).collect(), slot)
        })
        .collect()
}

#[test]
fn layout_matches_the_recorded_vectors() {
    let vectors = parse_vectors(&std::fs::read_to_string(fixture("layout.txt")).unwrap());
    assert_eq!(vectors.len(), KEYS.len() + PAIRS.len());
    for (root, keys, slot) in &vectors {
        assert_eq!(layout::nested(*root, keys), *slot, "root {root} keys {keys:?}");
    }
    // Swapping owner and spender moves the entry.
    let two: Vec<_> = vectors.iter().filter(|(r, ..)| *r == 7).collect();
    assert_ne!(two[0].2, two[1].2);
}

fn call_data(signature: &str, words: &[[u8; 32]]) -> Vec<u8> {
    let mut data = keccak256(signature.as_bytes())[..4].to_vec();
    words.iter().for_each(|w| data.extend_from_slice(w));
    data
}

/// The creation bytecode of `Layout.sol`, compiled by the pinned solc like the translator's Yul.
fn compile_layout(solc_path: &Path) -> Vec<u8> {
    solc::check_version(solc_path).unwrap();
    let source = std::fs::read_to_string(fixture("Layout.sol")).unwrap();
    let input = json!({
        "language": "Solidity",
        "sources": { "Layout.sol": { "content": source } },
        "settings": {
            "evmVersion": "cancun",
            "optimizer": { "enabled": false },
            "outputSelection": { "*": { "Layout": ["evm.bytecode.object"] } },
        },
    });
    let mut child =
        Command::new(solc_path).arg("--standard-json").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(input.to_string().as_bytes()).unwrap();
    let out: Value = serde_json::from_slice(&child.wait_with_output().unwrap().stdout).unwrap();
    let errors = out["errors"].as_array().map_or(vec![], |e| e.iter().filter(|e| e["severity"] == "error").collect());
    assert!(errors.is_empty(), "{errors:?}");
    hex::decode(out["contracts"]["Layout.sol"]["Layout"]["evm"]["bytecode"]["object"].as_str().unwrap()).unwrap()
}

#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn layout_vectors_come_from_solc() {
    let node = Node::start(&tool("RATTLE_EVM_ANVIL")).unwrap();
    let (contract, _) = node.deploy(&compile_layout(&tool("RATTLE_EVM_SOLC"))).unwrap();
    // Each setter stores exactly once; the trace says where solc put it.
    let stored_at = |data: Vec<u8>| {
        let mined = node.transact(&contract, &data, 0).unwrap();
        assert!(mined.success);
        let stores = node.trace(&mined.hash).unwrap().stores;
        assert_eq!(stores.len(), 1, "{stores:?}");
        stores[0].slot
    };
    let mut text = String::from(
        "# RFC 0006 layout vectors: <root> <keys, outermost first> <slot>, recorded by the ignored test\n\
         # `layout_vectors_come_from_solc` from where solc 0.8.30's layout of `Layout.sol` stores each entry.\n",
    );
    for (i, key) in KEYS.iter().enumerate() {
        let slot = stored_at(call_data("setOne(address,uint256)", &[address(key).word(), word(i as u128 + 1)]));
        text += &format!("0 {key} 0x{}\n", hex::encode(slot));
    }
    for (i, (o, s)) in PAIRS.iter().enumerate() {
        let words = [address(KEYS[*o]).word(), address(KEYS[*s]).word(), word(i as u128 + 100)];
        let slot = stored_at(call_data("setTwo(address,address,uint256)", &words));
        text += &format!("7 {} {} 0x{}\n", KEYS[*o], KEYS[*s], hex::encode(slot));
    }
    let path = fixture("layout.txt");
    if std::env::var_os("RATTLE_EVM_BLESS").is_some() {
        std::fs::write(&path, &text).unwrap();
    }
    assert_eq!(std::fs::read_to_string(&path).unwrap(), text, "rerun with RATTLE_EVM_BLESS=1 to record");
}

#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn transactions_from_any_sender() {
    let yul = std::fs::read_to_string(fixture("Probe.yul")).unwrap().replace("__MAP_SLOT__", layout::MAP_SLOT_YUL);
    let code = solc::compile(&tool("RATTLE_EVM_SOLC"), "Probe.yul", "Probe", &yul).unwrap();
    let node = Node::start(&tool("RATTLE_EVM_ANVIL")).unwrap();
    let (a, b) = (address(KEYS[2]), address(KEYS[3]));

    let refused = node.create_from(&a, &code.creation, 1).unwrap();
    assert!(!refused.mined.success && refused.address.is_none() && refused.mined.logs.is_empty());
    let created = node.create_from(&a, &code.creation, 0).unwrap();
    assert!(created.mined.success);
    assert_eq!(created.code, code.runtime);
    let probe = created.address.unwrap();

    let topic = word(0x50726f6265);
    for (sender, v) in [(a, 7u128), (b, 9)] {
        let mined = node.transact_from(&sender, &probe, &word(v), 0).unwrap();
        assert!(mined.success);
        let [log] = mined.logs.as_slice() else { panic!("{:?}", mined.logs) };
        assert_eq!(log.address.to_string(), probe);
        assert_eq!(log.topics, [topic, sender.word()]);
        assert_eq!(log.data, word(v));
        assert_eq!(node.storage_word(&probe, &layout::nested(7, &[sender])).unwrap(), word(v));
    }

    // A late revert: the trace shows the write, but the slot and the receipt's logs do not keep it.
    let mined = node.transact_from(&a, &probe, &word(0), 0).unwrap();
    assert!(!mined.success && mined.logs.is_empty());
    assert_eq!(node.trace(&mined.hash).unwrap().stores.len(), 1);
    assert_eq!(node.storage_word(&probe, &layout::nested(7, &[a])).unwrap(), word(7));

    let slot = layout::nested(7, &[b]);
    node.set_storage_word(&probe, &slot, word(42)).unwrap();
    assert_eq!(node.storage_word(&probe, &slot).unwrap(), word(42));
    assert_eq!(node.default_sender().to_string().len(), 42);
}
