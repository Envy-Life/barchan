//! RFC 0036: the share vault of `lib/erc4626.barchan` beside the proved vault of RFC 0033, on one history.
//!
//! Each vault holds its own copy of the reference token. The first test pins by hand where the two agree and where they
//! must differ: the proved vault counts the assets it was given, and the share vault asks its asset for a balance. The
//! second draws a new history of the calls on which they must agree. Neither run is a proof, and the proof of one vault
//! says nothing about the other. The tests need solc and Anvil and are ignored by default.

mod common;
#[path = "common/lang.rs"]
mod lang_support;

use std::path::Path;

use num_bigint::BigUint;

use barchan::address::Address;
use barchan::codegen::abi::keccak256;
use barchan::tools::anvil::{Node, Outcome};
use barchan::tools::solc::{self, Profile};
use barchan::word::to_word;

use common::{declared, example_dir, fixture, publish_with, tools};
use lang_support::{Expect, Rng, compile_barchan, parallel, show};

const ALICE: Address = Address([0x11; 20]);
const BOB: Address = Address([0x22; 20]);

/// The length of the random history.
const STEPS: usize = 150;

fn data(signature: &str, args: &[BigUint]) -> Vec<u8> {
    let selector = keccak256(signature.as_bytes())[..4].to_vec();
    [selector, args.iter().flat_map(to_word).collect()].concat()
}

fn word(address: Address) -> BigUint {
    BigUint::from_bytes_be(&address.0)
}

fn returns(value: impl Into<BigUint>) -> String {
    show(&Expect::Returns(to_word(&value.into()).to_vec()).outcome())
}

/// `require` without a message, or a function that the contract does not have.
fn rejects() -> String {
    show(&Expect::Rejects.outcome())
}

/// One vault and the token it holds.
struct Vault {
    token: Address,
    at: Address,
    proved: bool,
}

/// What a holder does. `Donate` calls the proved vault's `donate`, which the share vault does not have: there only a
/// transfer can add yield, which is what `Send` does to both.
#[derive(Debug, Clone)]
enum Act {
    Deposit(BigUint),
    Redeem(u32),
    Donate(u32),
    Send(u32),
}

/// What one call shows: its result, and the vault's logs other than those of its shares.
#[derive(Debug, PartialEq, Eq)]
struct Seen {
    result: String,
    logs: Vec<(Vec<[u8; 32]>, Vec<u8>)>,
}

impl Vault {
    fn call(&self, node: &Node, from: Address, to: Address, data: &[u8]) -> Seen {
        let to = to.to_string();
        let result = node.call_from(&from, &to, data, 0).unwrap();
        let mined = node.transact_from(&from, &to, data, 0).unwrap();
        assert_eq!(mined.success, matches!(result, Outcome::Returned(_)));
        let transfer = keccak256(b"Transfer(address,address,uint256)");
        let own = mined.logs.iter().filter(|l| l.address == self.at && l.topics[0] != transfer);
        Seen { result: show(&result), logs: own.map(|l| (l.topics.clone(), l.data.clone())).collect() }
    }

    fn act(&self, node: &Node, from: Address, act: &Act) -> Seen {
        let me = word(from);
        let (to, data) = match act {
            Act::Deposit(n) => (self.at, data("deposit(uint256,address)", &[n.clone(), me])),
            Act::Redeem(n) => (self.at, data("redeem(uint256,address,address)", &[(*n).into(), me.clone(), me])),
            Act::Donate(n) if self.proved => (self.at, data("donate(uint256)", &[(*n).into()])),
            Act::Donate(n) | Act::Send(n) => {
                (self.token, data("transfer(address,uint256)", &[word(self.at), (*n).into()]))
            }
        };
        self.call(node, from, to, &data)
    }

    fn view(&self, node: &Node, to: Address, signature: &str, args: &[BigUint]) -> BigUint {
        match node.call(&to.to_string(), &data(signature, args), 0).unwrap() {
            Outcome::Returned(word) => BigUint::from_bytes_be(&word),
            Outcome::Reverted(_) => panic!("{signature} reverted"),
        }
    }

    /// `(totalAssets, totalSupply, the token's balance of the vault)`.
    fn totals(&self, node: &Node) -> (BigUint, BigUint, BigUint) {
        (
            self.view(node, self.at, "totalAssets()", &[]),
            self.view(node, self.at, "totalSupply()", &[]),
            self.view(node, self.token, "balanceOf(address)", &[word(self.at)]),
        )
    }
}

/// The proved vault and the share vault, each over a new token that Alice and Bob let it spend.
fn vaults(solc: &Path, anvil: &Path, profile: Profile) -> (Node, [Vault; 2]) {
    let tmp = tempfile::tempdir().unwrap();
    let token = solc::compile_solidity(solc, &fixture("token/ReferenceToken.sol"), profile).unwrap().creation;
    let dir = publish_with(tmp.path(), solc, "vault/real-vault", Some(&declared("vault")), profile);
    let proved =
        hex::decode(std::fs::read_to_string(dir.join("creation.hex")).unwrap().trim().trim_start_matches("0x"))
            .unwrap();
    let root = example_dir("share_vault").join("contract.barchan");
    let share = compile_barchan(solc, &root, None, profile).unwrap().creation;
    let node = Node::start(anvil).unwrap();
    let max = (BigUint::from(1u8) << 256u32) - 1u8;
    let create = |code: &[u8], args: &[BigUint]| {
        let code = [code.to_vec(), args.iter().flat_map(to_word).collect()].concat();
        let address = node.create_from(&ALICE, &code, 0).unwrap().address.expect("the contract deploys");
        Address::parse(&address.to_ascii_lowercase()).unwrap()
    };
    let built = [(proved, true), (share, false)].map(|(code, proved)| {
        // Each holder starts with 2^113, which is more than the proved vault accepts.
        let token = create(&token, &[word(ALICE), BigUint::from(1u8) << 114u32]);
        let at = create(&code, &if proved { vec![word(token)] } else { vec![word(token), max.clone()] });
        let vault = Vault { token, at, proved };
        let half = BigUint::from(1u8) << 113u32;
        for (from, data) in [
            (ALICE, data("transfer(address,uint256)", &[word(BOB), half])),
            (ALICE, data("approve(address,uint256)", &[word(at), max.clone()])),
            (BOB, data("approve(address,uint256)", &[word(at), max.clone()])),
        ] {
            assert_eq!(vault.call(&node, from, vault.token, &data).result, returns(1u8));
        }
        vault
    });
    (node, built)
}

/// Every expected value is the quotient that its comment gives, by hand.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_two_vaults_differ_only_where_they_must() {
    let (solc, anvil) = tools();
    let deposit = |n: u32| Act::Deposit(n.into());
    // Who does what, then for the proved vault and for the share vault: the result, or `None` for a refusal, and
    // `(totalAssets, totalSupply, balance)` after it.
    type Shown = (Option<u32>, (u32, u32, u32));
    let history: [(Address, Act, Shown, Shown); 16] = [
        (ALICE, deposit(10), (Some(10), (10, 10, 10)), (Some(10), (10, 10, 10))),
        (BOB, deposit(4), (Some(4), (14, 14, 14)), (Some(4), (14, 14, 14))),
        (BOB, Act::Redeem(4), (Some(4), (10, 10, 10)), (Some(4), (10, 10, 10))),
        // Yield: `donate` on one and a transfer to the other come to the same.
        (ALICE, Act::Donate(5), (Some(0), (15, 10, 15)), (Some(1), (15, 10, 15))),
        // floor(4 * 10 / 15), floor(1 * 12 / 19) = 0, floor(1 * 19 / 12).
        (BOB, deposit(4), (Some(2), (19, 12, 19)), (Some(2), (19, 12, 19))),
        (BOB, deposit(1), (None, (19, 12, 19)), (None, (19, 12, 19))),
        (BOB, Act::Redeem(1), (Some(1), (18, 11, 18)), (Some(1), (18, 11, 18))),
        // A redemption that pays nothing: one allows it, the other refuses.
        (BOB, Act::Redeem(0), (Some(0), (18, 11, 18)), (None, (18, 11, 18))),
        // A direct transfer: 6 assets that one does not count and that raise the price of the other's shares.
        (ALICE, Act::Send(6), (Some(1), (18, 11, 24)), (Some(1), (24, 11, 24))),
        // floor(5 * 11 / 18) and floor(5 * 11 / 24).
        (BOB, deposit(5), (Some(3), (23, 14, 29)), (Some(2), (29, 13, 29))),
        // floor(3 * 23 / 14) and floor(3 * 29 / 13), of Bob's 4 and 3 shares.
        (BOB, Act::Redeem(3), (Some(4), (19, 11, 25)), (Some(6), (23, 10, 23))),
        // floor(10 * 19 / 11). In the share vault these are the last shares, which take everything.
        (ALICE, Act::Redeem(10), (Some(17), (2, 1, 8)), (Some(23), (0, 0, 0))),
        // The proved vault's last share takes all that is counted. The 6 assets stay and belong to nobody.
        (BOB, Act::Redeem(1), (Some(2), (0, 0, 6)), (None, (0, 0, 0))),
        // Yield without a shareholder: one refuses it, the other cannot, and the next depositor owns it.
        (BOB, Act::Donate(5), (None, (0, 0, 6)), (Some(1), (5, 0, 5))),
        (ALICE, deposit(5), (Some(5), (5, 5, 11)), (Some(5), (10, 5, 10))),
        (ALICE, Act::Redeem(5), (Some(5), (0, 0, 6)), (Some(10), (0, 0, 0))),
    ];
    parallel(2, |i| {
        let (node, vaults) = vaults(&solc, &anvil, Profile::ALL[i]);
        for (n, (who, act, proved, share)) in history.iter().enumerate() {
            for (vault, (result, (assets, supply, held))) in vaults.iter().zip([proved, share]) {
                let got = vault.act(&node, *who, act).result;
                let want = match result {
                    // `donate` returns nothing.
                    Some(_) if vault.proved && matches!(act, Act::Donate(_)) => show(&Outcome::Returned(vec![])),
                    Some(value) => returns(*value),
                    None => rejects(),
                };
                assert_eq!(got, want, "step {n}, {act:?}, proved {}", vault.proved);
                let want = [assets, supply, held].map(|x| BigUint::from(*x));
                assert_eq!(<[BigUint; 3]>::from(vault.totals(&node)), want, "after step {n}, proved {}", vault.proved);
            }
        }
        let [proved, share] = &vaults;
        // The proved vault takes at most 2^112 - 1.
        let large = BigUint::from(1u8) << 112u32;
        assert_eq!(proved.act(&node, BOB, &Act::Deposit(large.clone())).result, rejects());
        assert_eq!(share.act(&node, BOB, &Act::Deposit(large.clone())).result, returns(large));
        // Only the share vault has shares that move, spenders, and the other half of EIP-4626.
        assert_eq!(proved.act(&node, BOB, &deposit(9)).result, returns(9u8));
        for (from, call, value) in [
            (BOB, data("transfer(address,uint256)", &[word(ALICE), 2u8.into()]), 1u8),
            (BOB, data("approve(address,uint256)", &[word(ALICE), 1u8.into()]), 1),
            (ALICE, data("redeem(uint256,address,address)", &[1u8.into(), word(ALICE), word(BOB)]), 1),
            (ALICE, data("mint(uint256,address)", &[3u8.into(), word(ALICE)]), 3),
            (ALICE, data("withdraw(uint256,address,address)", &[3u8.into(), word(ALICE), word(ALICE)]), 3),
        ] {
            assert_eq!(proved.call(&node, from, proved.at, &call).result, rejects());
            assert_eq!(share.call(&node, from, share.at, &call).result, returns(value));
        }
    });
}

/// Deposits, redemptions of at least one share and yield with a shareholder: the vaults must give the same results,
/// totals and `Deposit` and `Withdraw` logs. Every run draws a new history.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_two_vaults_agree_without_direct_transfers() {
    let (solc, anvil) = tools();
    let seed = Rng::fresh("the two vaults").next();
    parallel(2, |i| {
        let mut rng = Rng::seeded(seed);
        let (node, [proved, share]) = vaults(&solc, &anvil, Profile::ALL[i]);
        let (mut done, mut refused, mut uneven) = (0, 0, 0);
        for n in 0..STEPS {
            let who = *rng.pick(&[ALICE, BOB]);
            let (assets, supply, _) = proved.totals(&node);
            let empty = supply == BigUint::ZERO;
            uneven += usize::from(!empty && &assets % &supply != BigUint::ZERO);
            let act = match rng.below(8) {
                // Up to 39 shares' worth, so that deposits keep buying shares when yield has made a share expensive.
                0..=3 if empty => Act::Deposit(rng.below(40).into()),
                0..=3 => Act::Deposit((&assets + &supply - 1u8) / &supply * rng.below(40)),
                // More than there can be.
                4..=6 if rng.below(3) == 0 => Act::Redeem(10_000),
                4..=6 => Act::Redeem(1 + rng.below(30) as u32),
                _ if empty => continue,
                _ => Act::Donate(rng.below(12) as u32),
            };
            let (a, b) = (proved.act(&node, who, &act), share.act(&node, who, &act));
            if !matches!(act, Act::Donate(_)) {
                assert_eq!(a, b, "step {n}: {act:?}");
                *if a.result == rejects() { &mut refused } else { &mut done } += 1;
            }
            assert_eq!(proved.totals(&node), share.totals(&node), "after step {n}: {act:?}");
        }
        println!("{done} calls agreed, {refused} were refused by both, {uneven} steps began at an uneven rate");
        // Without enough of each, the history tests little.
        assert!(done >= 30 && refused >= 5 && uneven >= 20);
    });
}
