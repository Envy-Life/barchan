//! RFC 0036: what holds for `lib/` rather than for one contract made from it.
//!
//! The first test builds the example tokens from a copy of the tree, with and without an added rule in
//! `lib/erc20.barchan`, and sends the same calls to both builds. The second asks a plain vault for its maximums, which
//! EIP-4626 forbids to revert, and makes the call with each. Both need solc and Anvil and are ignored by default.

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

/// An asset that can also disappear from an account, and a vault with no rule of its own.
const PLAIN: [(&str, &str); 2] = [
    (
        "asset",
        r#"import { Erc20 } from "lib/erc20.barchan";
        contract Asset is Erc20 {
            constructor(supply: uint256) { mint_to(caller, supply); }
            fn lose(from: address, value: uint256) external { burn_from(from, value); }
        }"#,
    ),
    (
        "vault",
        r#"import { Erc4626 } from "lib/erc4626.barchan";
        contract PlainVault is Erc4626 {
            constructor(asset_: address, shareCap_: uint256) Erc4626(asset_, shareCap_) {}
        }"#,
    ),
];

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_vault_accepts_its_own_maximums() {
    let (solc, anvil) = tools();
    let tree = library();
    let two = |bits: u32| BigUint::from(1u8) << bits;
    let n = |value: u32| BigUint::from(value);
    let max = two(256) - 1u8;
    // The limit on shares, Alice's first deposit, what is then sent to the vault and what it then loses. Of her shares
    // she gives Bob one, whose worth may round to nothing.
    let states = [
        [max.clone(), n(0), n(0), n(0)],
        [max.clone(), n(2), n(0), n(0)],
        [max.clone(), n(2), two(255), n(0)],
        [max.clone(), n(2), n(1), n(0)],
        [two(200), two(199), two(250), n(0)],
        [n(10), n(3), n(20), n(0)],
        // Room for one share, which costs 19 / 12, rounded up.
        [n(13), n(12), n(7), n(0)],
        [n(10), n(10), n(5), n(0)],
        [n(100), n(50), n(0), n(49)],
        [max.clone(), n(50), n(0), n(50)],
    ];
    parallel(2, |i| {
        let node = Node::start(&anvil).unwrap();
        let [asset_code, vault_code] = PLAIN.map(|(name, source)| {
            let root = tree.path().join(format!("{name}{i}.barchan"));
            std::fs::write(&root, source).unwrap();
            compile_barchan(&solc, &root, None, Profile::ALL[i]).unwrap().creation
        });
        let create = |code: &[u8], args: &[BigUint]| {
            let code = [code.to_vec(), args.iter().flat_map(to_word).collect()].concat();
            Address::parse(&node.create_from(&ALICE, &code, 0).unwrap().address.unwrap().to_ascii_lowercase()).unwrap()
        };
        for (s, [cap, deposit, sent, lost]) in states.iter().enumerate() {
            let asset = create(&asset_code, std::slice::from_ref(&max));
            let vault = create(&vault_code, &[word(asset), cap.clone()]);
            let act = |to: Address, signature: &str, args: &[BigUint]| {
                let mined = node.transact_from(&ALICE, &to.to_string(), &data(signature, args), 0).unwrap();
                assert!(mined.success, "state {s}: {signature}");
            };
            act(asset, "approve(address,uint256)", &[word(vault), max.clone()]);
            if *deposit != BigUint::ZERO {
                act(vault, "deposit(uint256,address)", &[deposit.clone(), word(ALICE)]);
                act(vault, "transfer(address,uint256)", &[word(BOB), n(1)]);
            }
            act(asset, "transfer(address,uint256)", &[word(vault), sent.clone()]);
            act(asset, "lose(address,uint256)", &[word(vault), lost.clone()]);

            for who in [ALICE, BOB] {
                let call = |signature: &str, args: &[BigUint]| {
                    node.call_from(&who, &vault.to_string(), &data(signature, args), 0).unwrap()
                };
                for (limit, action, owned) in [
                    ("maxDeposit(address)", "deposit(uint256,address)", false),
                    ("maxMint(address)", "mint(uint256,address)", false),
                    ("maxWithdraw(address)", "withdraw(uint256,address,address)", true),
                    ("maxRedeem(address)", "redeem(uint256,address,address)", true),
                ] {
                    let Outcome::Returned(limit_word) = call(limit, &[word(who)]) else {
                        panic!("state {s}: {limit} reverted")
                    };
                    let amount = BigUint::from_bytes_be(&limit_word);
                    // Only Alice has assets to pay with.
                    if amount == BigUint::ZERO || (!owned && who == BOB) {
                        continue;
                    }
                    let mut args = vec![amount.clone(), word(who)];
                    args.extend(owned.then(|| word(who)));
                    assert!(matches!(call(action, &args), Outcome::Returned(_)), "state {s}: {action} of {amount}");
                }
            }
        }
    });
}
