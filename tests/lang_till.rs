//! RFC 0030: a third project, `tests/fixtures/lang/till`, that reuses the shared ledger under a policy written after
//! it. Every run draws new batches.
//!
//! The Barchan and Solidity builds, under both profiles, and the interpreter must agree on the return or revert data,
//! the logs and every view after each call. The peer was written by hand as one flat contract, so its storage slots
//! differ and are not compared. The test needs solc and Anvil and is ignored by default.

mod common;
#[path = "common/lang.rs"]
mod lang_support;

use num_bigint::BigUint;

use barchan::address::Address;
use barchan::codegen::abi::keccak256;
use barchan::lang::{check, interp, load};
use barchan::tools::anvil::{self, Node, ReadAnswer, ReadQuery};
use barchan::tools::solc::Profile;
use barchan::word::to_word;

use common::{fixture, tools};
use lang_support::{Expect, Rng, compile_barchan, compile_solidity, copy_examples, parallel, show};

/// The recipient limit, and the supply that `PARTNER` starts with.
const QUOTA: usize = 60;
const SUPPLY: usize = 1000;
/// The length of the random history.
const STEPS: usize = 250;

const fn account(last: u8) -> Address {
    let mut bytes = [0x11; 20];
    bytes[19] = last;
    Address(bytes)
}

const OWNER: Address = account(1);
const PARTNER: Address = account(2);
const ANN: Address = account(3);
const BOB: Address = account(4);
const PEOPLE: [Address; 4] = [OWNER, PARTNER, ANN, BOB];

struct Call {
    from: Address,
    what: String,
    data: Vec<u8>,
}

fn call(from: Address, signature: &str, args: &[BigUint]) -> Call {
    let mut data = keccak256(signature.as_bytes())[..4].to_vec();
    args.iter().for_each(|a| data.extend(to_word(a)));
    Call { from, what: format!("{signature} {args:?} from {from}"), data }
}

fn word(address: Address) -> BigUint {
    BigUint::from_bytes_be(&address.0)
}

fn pay(from: Address, mode: usize, count: usize, payments: &[(Address, usize)]) -> Call {
    let mut args = vec![BigUint::from(mode), BigUint::from(count)];
    for i in 0..4 {
        let (to, amount) = payments.get(i).copied().unwrap_or((Address::ZERO, 0));
        args.extend([word(to), BigUint::from(amount)]);
    }
    call(from, "pay(uint8,uint256,address,uint256,address,uint256,address,uint256,address,uint256)", &args)
}

/// Calls that reach each rule of the policy, with the result that its documentation gives: `true` for success.
/// `this` is the deployed contract.
fn opening(this: Address) -> Vec<(Call, Expected)> {
    use Expected::{Overflows, Panics, Rejects, Returns};
    let plain = |from, name: &str| call(from, name, &[]);
    vec![
        (pay(PARTNER, 0, 4, &[(ANN, 10), (BOB, 60), (OWNER, 30), (PARTNER, 900)]), Returns),
        // Only the last payment is over its recipient's limit, so the first two must be undone.
        (pay(PARTNER, 0, 3, &[(ANN, 1), (OWNER, 1), (BOB, 61)]), Rejects),
        (pay(PARTNER, 0, 2, &[(ANN, 1), (this, 1)]), Panics),
        (pay(ANN, 0, 1, &[(BOB, 1)]), Rejects),
        (pay(OWNER, 0, 1, &[(ANN, 31)]), Rejects),
        (pay(OWNER, 1, 3, &[(ANN, 5), (BOB, 0), (ANN, 5)]), Returns),
        (pay(PARTNER, 0, 5, &[(ANN, 1); 4]), Rejects),
        (call(OWNER, "charge(address,uint16)", &[word(ANN), BigUint::from(45u8)]), Returns),
        (pay(PARTNER, 0, 1, &[(ANN, 16)]), Rejects),
        (call(OWNER, "charge(address,uint16)", &[word(ANN), BigUint::from(65535u32)]), Overflows),
        (plain(ANN, "pause()"), Rejects),
        (plain(OWNER, "pause()"), Returns),
        (pay(PARTNER, 0, 1, &[(BOB, 1)]), Rejects),
        (plain(PARTNER, "lift()"), Returns),
        (plain(PARTNER, "lift()"), Rejects),
        (pay(PARTNER, 0, 1, &[(BOB, 1)]), Rejects),
        (plain(OWNER, "lift()"), Returns),
        (pay(PARTNER, 0, 1, &[(BOB, 1)]), Returns),
        (call(OWNER, "setOwner(address)", &[word(OWNER)]), Rejects),
        (call(PARTNER, "setOwner(address)", &[word(ANN)]), Rejects),
    ]
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Expected {
    Returns,
    Rejects,
    /// A failed `assert`.
    Panics,
    Overflows,
}

/// A new history. Most batches come from someone the policy admits, or few would get past it.
fn random(rng: &mut Rng, this: Address, steps: usize) -> Vec<Call> {
    let from = |rng: &mut Rng| if rng.below(4) == 0 { *rng.pick(&PEOPLE) } else { *rng.pick(&PEOPLE[..2]) };
    let one = |rng: &mut Rng| {
        let from = from(rng);
        match rng.below(40) {
            0 => call(from, "pause()", &[]),
            1..=8 => call(from, "lift()", &[]),
            9 => {
                // ANN has some of the allowance already, so the largest charge overflows.
                let (to, by) = if rng.below(4) == 0 { (ANN, 65535) } else { (*rng.pick(&PEOPLE), rng.below(3)) };
                call(from, "charge(address,uint16)", &[word(to), BigUint::from(by)])
            }
            // One person in both places could never lift a pause, so these are rare.
            10 if rng.below(4) == 0 => {
                let name = *rng.pick(&["setOwner(address)", "setPartner(address)"]);
                call(from, name, &[word(*rng.pick(&PEOPLE))])
            }
            _ => {
                let to = |rng: &mut Rng| match rng.below(60) {
                    0 => this,
                    1 => Address::ZERO,
                    _ => *rng.pick(&PEOPLE),
                };
                let amount = |rng: &mut Rng| if rng.below(20) == 0 { rng.below(200) } else { 1 + rng.below(8) };
                let mut payments: Vec<(Address, usize)> = (0..4).map(|_| (to(rng), amount(rng))).collect();
                if rng.below(4) == 0 {
                    payments[rng.below(4)].1 = 0;
                }
                pay(from, rng.below(2), rng.below(5) + usize::from(rng.below(16) == 0), &payments)
            }
        }
    };
    (0..steps).map(|_| one(rng)).collect()
}

/// Every view of the contract.
fn views(this: Address) -> Vec<Call> {
    let plain = ["owner()", "partnerOf()", "phaseOf()", "totalSupply()"].map(|name| call(ANN, name, &[]));
    let by_account = |name: &'static str| PEOPLE.into_iter().chain([this]).map(move |a| call(ANN, name, &[word(a)]));
    plain.into_iter().chain(by_account("balanceOf(address)")).chain(by_account("usedBy(address)")).collect()
}

/// What one call shows: its result, its logs and then every view.
#[derive(Debug, PartialEq, Eq)]
struct Seen {
    result: String,
    logs: Vec<(Vec<[u8; 32]>, Vec<u8>)>,
    views: Vec<String>,
}

fn on_anvil(node: &Node, this: &str, calls: &[Call], views: &[Call]) -> Vec<Seen> {
    let mut seen = vec![];
    for c in calls {
        let result = node.call_from(&c.from, this, &c.data, 0).unwrap();
        let mined = node.transact_from(&c.from, this, &c.data, 0).unwrap();
        assert_eq!(mined.success, matches!(result, anvil::Outcome::Returned(_)), "{}", c.what);
        let reads: Vec<_> = views.iter().map(|v| ReadQuery::Call { to: this, data: &v.data, value_wei: 0 }).collect();
        let answers = node.read_batch(&reads).unwrap();
        let shown = answers.iter().map(|a| match a {
            ReadAnswer::Call(outcome) => show(outcome),
            ReadAnswer::Storage(_) => unreachable!("a call query"),
        });
        let logs = mined.logs.iter().map(|l| (l.topics.clone(), l.data.clone())).collect();
        seen.push(Seen { result: show(&result), logs, views: shown.collect() });
    }
    seen
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_project_with_a_new_policy_agrees_with_its_peer_on_unseen_batches() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let root = copy_examples(&["batch_lib"], tmp.path()).join("till/contract.barchan");
    std::fs::create_dir(root.parent().unwrap()).unwrap();
    std::fs::copy(fixture("lang/till/contract.barchan"), &root).unwrap();
    let export = common::load("lang/real-batch_lib");
    let peer = [("Till.sol".to_owned(), std::fs::read_to_string(fixture("lang/till/Till.sol")).unwrap())];
    let args = [word(OWNER), word(PARTNER), BigUint::from(SUPPLY), BigUint::from(QUOTA)];

    // The same account deploys on a new node each time, so every build has the same address.
    let seed = Rng::fresh("the till").next();
    let plan = |this: Address| -> (Vec<Call>, Vec<Expected>) {
        let (mut calls, expected): (Vec<_>, Vec<_>) = opening(this).into_iter().unzip();
        calls.extend(random(&mut Rng::seeded(seed), this, STEPS));
        (calls, expected)
    };
    let runs = parallel(4, |i| {
        let profile = Profile::ALL[i % 2];
        let (name, built) = if i < 2 {
            let built = compile_solidity(&solc, &peer, &[("Till.sol", "Till")], profile);
            (format!("Solidity {profile}"), built.map(|b| b.into_iter().next().unwrap()))
        } else {
            (format!("Barchan {profile}"), compile_barchan(&solc, &root, Some(&export), profile))
        };
        let creation = built.unwrap_or_else(|e| panic!("{e}")).creation;
        let creation = [creation, args.iter().flat_map(to_word).collect()].concat();
        let node = Node::start(&anvil).unwrap();
        let created = node.create_from(&OWNER, &creation, 0).unwrap();
        let address = created.address.expect("the till deploys");
        let this = Address::parse(&address.to_ascii_lowercase()).unwrap();
        let logs: Vec<_> = created.mined.logs.iter().map(|l| (l.topics.clone(), l.data.clone())).collect();
        (name, this, logs, on_anvil(&node, &address, &plan(this).0, &views(this)))
    });

    let this = runs[0].1;
    let (calls, expected) = plan(this);
    let program = check::check(&load::load(&root).unwrap()).unwrap();
    let mut machine = interp::Machine::new(&program, Some(&export), this).unwrap();
    let show = |outcome: interp::Outcome| match outcome {
        interp::Outcome::Returned { data, logs, .. } => {
            (format!("returned 0x{}", hex::encode(data)), logs.into_iter().map(|l| (l.topics, l.data)).collect())
        }
        interp::Outcome::Reverted { data } => (format!("reverted 0x{}", hex::encode(data)), vec![]),
    };
    let (_, created) = show(machine.construct(OWNER, &args).unwrap());
    let interpreted = calls.iter().map(|c| {
        let (result, logs) = show(machine.call(c.from, &c.data).unwrap());
        let views = views(this).iter().map(|v| show(machine.call(v.from, &v.data).unwrap()).0).collect();
        Seen { result, logs, views }
    });
    let interpreted = ("the interpreter".to_owned(), this, created, interpreted.collect());

    let (_, _, logs, reference) = &runs[0];
    // The peer itself must do what the policy's documentation says.
    for ((c, want), got) in calls.iter().zip(&expected).zip(reference) {
        let ok = match want {
            Expected::Returns => got.result.starts_with("returned"),
            Expected::Rejects => got.result == lang_support::show(&Expect::Rejects.outcome()),
            Expected::Panics => got.result == lang_support::show(&Expect::Panics(0x01).outcome()),
            Expected::Overflows => got.result == lang_support::show(&Expect::Panics(0x11).outcome()),
        };
        assert!(ok, "{}: {want:?}, not {}", c.what, got.result);
    }
    for (name, at, created, seen) in runs[1..].iter().chain([&interpreted]) {
        assert_eq!((at, created), (&this, logs), "the creation of {name}");
        assert_eq!(seen.len(), calls.len());
        for (i, (got, want)) in seen.iter().zip(reference).enumerate() {
            assert_eq!(got, want, "call {i} on {name}: {}", calls[i].what);
        }
    }
    let batches = calls.iter().zip(reference).skip(expected.len()).filter(|(c, _)| c.what.starts_with("pay("));
    let (paid, refused): (Vec<_>, Vec<_>) = batches.partition(|(_, seen)| seen.result.starts_with("returned"));
    println!("{} unseen batches paid and {} refused", paid.len(), refused.len());
    // Without enough of each, the history tests little.
    assert!(paid.len() >= 5 && refused.len() >= 20);
}
