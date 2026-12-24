//! RFC 0036: what holds for `lib/` rather than for one contract made from it.
//!
//! The test builds the example tokens from a copy of the tree, with and without an added rule in `lib/erc20.barchan`,
//! and sends the same calls to both builds. It needs solc and Anvil and is ignored by default.

mod common;
#[path = "common/lang.rs"]
mod lang_support;

use std::path::Path;

use num_bigint::BigUint;
use tempfile::TempDir;

use barchan::address::Address;
use barchan::codegen::abi::keccak256;
use barchan::tools::anvil::{Node, Outcome};
use barchan::tools::solc::Profile;
use barchan::word::to_word;

use common::{repo, tools};
use lang_support::{compile_barchan, parallel};

const ALICE: Address = Address([0x11; 20]);
const BOB: Address = Address([0x22; 20]);

/// Each contract with its constructor arguments. In all of them Alice holds the first supply of 1000.
fn tokens() -> [(&'static str, Vec<BigUint>); 3] {
    let supply = BigUint::from(1000u32);
    [
        ("cash_token", vec![word(BOB), word(ALICE), supply.clone()]),
        ("points_token", vec![word(ALICE), supply.clone()]),
        ("managed_supply", vec![word(BOB), word(ALICE), supply]),
    ]
}

fn word(address: Address) -> BigUint {
    BigUint::from_bytes_be(&address.0)
}

fn data(signature: &str, args: &[BigUint]) -> Vec<u8> {
    let selector = keccak256(signature.as_bytes())[..4].to_vec();
    [selector, args.iter().flat_map(to_word).collect()].concat()
}

/// A copy of `lib/`.
fn library() -> TempDir {
    let tree = TempDir::new().unwrap();
    std::fs::create_dir(tree.path().join("lib")).unwrap();
    for file in std::fs::read_dir(repo("lib")).unwrap() {
        let file = file.unwrap();
        std::fs::copy(file.path(), tree.path().join("lib").join(file.file_name())).unwrap();
    }
    tree
}

/// Whether Alice's transfers of 0 and of 1 to Bob succeed.
fn transfers(solc: &Path, node: &Node, tree: &Path, name: &str, args: &[BigUint], profile: Profile) -> [bool; 2] {
    let root = tree.join("rattle/examples").join(name).join("contract.barchan");
    let mut code = compile_barchan(solc, &root, None, profile).unwrap().creation;
    code.extend(args.iter().flat_map(to_word));
    let token = node.create_from(&ALICE, &code, 0).unwrap().address.expect("the token deploys");
    [0u8, 1].map(|value| {
        let data = data("transfer(address,uint256)", &[word(BOB), value.into()]);
        matches!(node.call_from(&ALICE, &token, &data, 0).unwrap(), Outcome::Returned(_))
    })
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_changed_shared_rule_reaches_every_token() {
    let (solc, anvil) = tools();
    let tree = library();
    for (name, _) in tokens() {
        let file = format!("rattle/examples/{name}/contract.barchan");
        let to = tree.path().join(&file);
        std::fs::create_dir_all(to.parent().unwrap()).unwrap();
        std::fs::copy(repo(&file), to).unwrap();
    }
    let shared = tree.path().join("lib/erc20.barchan");
    let before = std::fs::read_to_string(&shared).unwrap();
    let rule = "        require(from != address(0) && to != address(0));\n";
    assert_eq!(before.matches(rule).count(), 1);
    let after = before.replace(rule, &format!("{rule}        require(value != 0);\n"));

    for (source, zero_succeeds) in [(before, true), (after, false)] {
        std::fs::write(&shared, source).unwrap();
        parallel(2, |i| {
            let node = Node::start(&anvil).unwrap();
            for (name, args) in tokens() {
                let seen = transfers(&solc, &node, tree.path(), name, &args, Profile::ALL[i]);
                assert_eq!(seen, [zero_succeeds, true], "{name}");
            }
        });
    }
}
