//! The batch's scenarios. Each has a stable ID, listed in `tests/fixtures/lang/README.md`.

use num_bigint::BigUint;

use barchan::address::Address;

use crate::lang_support::Rng;
use crate::model::{Call, Kind, Setup};

pub struct Scenario {
    pub name: String,
    pub setup: Setup,
    /// Each transaction's sender and call, in order.
    pub steps: Vec<(Address, Call)>,
}

const fn account(tag: u8) -> Address {
    let mut bytes = [tag; 20];
    // A nonzero first byte also catches a recipient that is narrowed below 160 bits.
    bytes[0] = 0xf0;
    Address(bytes)
}

pub const OWNER: Address = account(0x01);
pub const AGENT: Address = account(0x02);
pub const ANN: Address = account(0x0a);
pub const BOB: Address = account(0x0b);
pub const CY: Address = account(0x0c);
pub const DEE: Address = account(0x0d);
/// Authorized by no policy, except in the test that changes it.
pub const STRANGER: Address = account(0x99);
/// Every account whose balance is compared.
pub const ACCOUNTS: [Address; 8] = [OWNER, AGENT, ANN, BOB, CY, DEE, STRANGER, Address::ZERO];

const STRICT: u8 = 0;
const STOP: u8 = 1;

pub fn n(v: u128) -> BigUint {
    v.into()
}

fn two_to(bits: u32) -> BigUint {
    n(1) << bits
}

/// A batch of exactly the given payments. The unused parameters hold a payment that would show if it were made.
pub fn pay(mode: u8, payments: &[(Address, u128)]) -> Call {
    let payments: Vec<(Address, BigUint)> = payments.iter().map(|(to, a)| (*to, n(*a))).collect();
    pay_words(mode, n(payments.len() as u128), &payments)
}

fn pay_words(mode: u8, count: BigUint, payments: &[(Address, BigUint)]) -> Call {
    let mut all: [(Address, BigUint); 4] = std::array::from_fn(|_| (DEE, n(1)));
    all[..payments.len()].clone_from_slice(payments);
    Call::Pay { mode, count, payments: all }
}

/// A deployment in which `holder(kind)` holds `supply` and no cap applies. A treasury's supply is a multiple of 100.
pub fn setup(kind: Kind, supply: BigUint) -> Setup {
    let amount = if kind == Kind::Payroll { supply } else { supply / 100u32 };
    Setup { kind, first: OWNER, agent: AGENT, amount, cap: two_to(256) - 1u32 }
}

/// Who holds the supply after construction, and may pay.
pub fn holder(kind: Kind) -> Address {
    if kind == Kind::Payroll { OWNER } else { AGENT }
}

/// The payer ends the first step with 10 units. A treasury's supply is a multiple of 100, so it sheds 90 first.
fn holding_ten(kind: Kind) -> (Setup, Vec<(Address, Call)>) {
    match kind {
        Kind::Payroll => (setup(kind, n(10)), vec![]),
        Kind::Treasury => (setup(kind, n(100)), vec![(AGENT, pay(STRICT, &[(CY, 90)]))]),
    }
}

/// The RFC's opening example: 4 and 7 from 10 undo each other, 4 and 6 pass, and nothing is left for one more.
pub fn headline(kind: Kind) -> Scenario {
    let (setup, mut steps) = holding_ten(kind);
    let from = holder(kind);
    steps.push((from, pay(STRICT, &[(ANN, 4), (BOB, 7)])));
    steps.push((from, pay(STRICT, &[(ANN, 4), (BOB, 6)])));
    steps.push((from, pay(STRICT, &[(ANN, 1)])));
    Scenario { name: format!("LANG2-B01 headline {kind:?}"), setup, steps }
}

/// Callers outside the policy, and a recipient who gains funds but no permission.
pub fn unauthorized(kind: Kind) -> Scenario {
    let from = holder(kind);
    let steps = vec![
        (STRANGER, pay(STRICT, &[])),
        (STRANGER, pay(STRICT, &[(ANN, 1)])),
        (from, pay(STRICT, &[(STRANGER, 5), (ANN, 5)])),
        (STRANGER, pay(STRICT, &[(ANN, 1)])),
        (ANN, pay(STOP, &[(STRANGER, 1), (BOB, 0)])),
        (STRANGER, Call::SetOwner(STRANGER)),
        (STRANGER, Call::SetOperator(STRANGER)),
        (from, pay(STRICT, &[(ANN, 1)])),
    ];
    Scenario { name: format!("LANG3-B07 unauthorized {kind:?}"), setup: setup(kind, n(1_000)), steps }
}

/// Every admitted length, then the first refused one and counts that a narrower type would admit.
pub fn lengths(kind: Kind) -> Scenario {
    let from = holder(kind);
    let four = [(ANN, 1), (BOB, 2), (CY, 3), (DEE, 4)];
    let mut steps: Vec<(Address, Call)> = (0..=4).map(|len| (from, pay(STRICT, &four[..len]))).collect();
    let words: Vec<(Address, BigUint)> = four.iter().map(|(to, a)| (*to, n(*a))).collect();
    // 2^128 and 2^256 - 4 have small low limbs or small complements, so a narrowed count would pass.
    for count in [n(5), n(6), n(256), two_to(64), two_to(128), two_to(128) + 4u32, two_to(256) - 4u32] {
        steps.push((from, pay_words(STRICT, count, &words)));
    }
    Scenario { name: format!("LANG2-B02 lengths {kind:?}"), setup: setup(kind, n(1_000)), steps }
}

/// Every kind of failure at every position, after payments that would otherwise pass.
fn failures(kind: Kind) -> Scenario {
    let from = holder(kind);
    let good = [(ANN, 10), (BOB, 20), (from, 30), (CY, 40)];
    let mut steps = vec![];
    for len in 1..=4 {
        for bad in [(ANN, 5_000), (Address::ZERO, 1), (from, 5_000), (BOB, 0)] {
            for at in 0..len {
                let mut batch = good;
                batch[at] = bad;
                steps.push((from, pay(STRICT, &batch[..len])));
            }
        }
    }
    // Nothing above left a trace: the full supply is still there to pay.
    steps.push((from, pay(STRICT, &[(ANN, 900), (BOB, 100)])));
    Scenario { name: format!("LANG2-B03 failure at each position {kind:?}"), setup: setup(kind, n(1_000)), steps }
}

/// A zero amount at each position ends a `StopAtZero` batch, so an impossible payment after it is never tried.
fn early_exit(kind: Kind) -> Scenario {
    let from = holder(kind);
    let steps = (0..4)
        .map(|at| {
            let mut batch = [(ANN, 1), (BOB, 2), (ANN, 3), (Address::ZERO, 5_000)];
            batch[at] = (CY, 0);
            (from, pay(STOP, &batch))
        })
        .chain([(from, pay(STOP, &[(ANN, 1), (BOB, 5_000), (CY, 0)])), (from, pay(STOP, &[(ANN, 1), (BOB, 1)]))])
        .collect();
    Scenario { name: format!("LANG2-B04 early exit {kind:?}"), setup: setup(kind, n(1_000)), steps }
}

fn repeated(kind: Kind) -> Scenario {
    let from = holder(kind);
    let steps = vec![
        (from, pay(STRICT, &[(ANN, 1), (ANN, 2), (ANN, 3), (ANN, 4)])),
        (from, pay(STRICT, &[(ANN, 5), (BOB, 6), (ANN, 7), (BOB, 8)])),
        // A self-payment needs the balance that the earlier payments leave, and moves nothing.
        (from, pay(STRICT, &[(from, 964)])),
        (from, pay(STRICT, &[(from, 965)])),
        (from, pay(STRICT, &[(ANN, 1), (from, 963), (from, 963), (BOB, 1)])),
        (from, pay(STRICT, &[(ANN, 1), (from, 962)])),
        (from, pay(STRICT, &[(ANN, 961), (from, 1)])),
    ];
    Scenario { name: format!("LANG2-B05 repeats and self {kind:?}"), setup: setup(kind, n(1_000)), steps }
}

/// Carries and borrows across the 128-bit limbs, and a sum of self-payments that overflows after they succeed.
fn wide(kind: Kind) -> Scenario {
    let from = holder(kind);
    let all = |kind| {
        let max = two_to(256) - 1u32;
        if kind == Kind::Payroll { max } else { &max - (&max % 100u32) }
    };
    let batch = |payments: &[(Address, BigUint)]| pay_words(STRICT, n(payments.len() as u128), payments);
    let half = two_to(255);
    let steps = vec![
        (from, batch(&[(from, half.clone()), (from, &half - 1u32)])),
        (from, batch(&[(ANN, n(1)), (from, half.clone()), (from, half.clone())])),
        (from, batch(&[(ANN, two_to(128) - 1u32), (ANN, n(1)), (BOB, two_to(128)), (BOB, two_to(128) + 1u32)])),
        (from, batch(&[(CY, half.clone()), (CY, half.clone())])),
        (from, batch(&[(CY, half)])),
    ];
    Scenario { name: format!("LANG2-B06 wide amounts {kind:?}"), setup: setup(kind, all(kind)), steps }
}

/// A `Mode` that no variant has is malformed calldata.
fn bad_mode(kind: Kind) -> Scenario {
    let from = holder(kind);
    let steps = [2, 3, 255].map(|mode| (from, pay(mode, &[(ANN, 1)]))).into();
    Scenario { name: format!("LANG2-B08 unknown mode {kind:?}"), setup: setup(kind, n(1_000)), steps }
}

/// Which override runs: the operator's authorization, the cap at each position, and the owner change that dismisses
/// the operator. A payroll given the same calls keeps the base behavior.
fn overrides(kind: Kind) -> Scenario {
    let mut setup = setup(kind, n(1_000));
    setup.cap = n(50);
    let from = holder(kind);
    let mut steps = vec![(from, pay(STRICT, &[(OWNER, 50), (ANN, 50), (AGENT, 50)]))];
    for at in 0..4 {
        let mut batch = [(ANN, 1), (BOB, 50), (CY, 2), (DEE, 3)];
        batch[at].1 = 51;
        steps.push((from, pay(STRICT, &batch)));
    }
    steps.extend([
        (OWNER, pay(STRICT, &[(BOB, 7)])),
        (AGENT, pay(STRICT, &[(BOB, 7)])),
        (AGENT, Call::SetOwner(AGENT)),
        (OWNER, Call::SetOwner(Address::ZERO)),
        (OWNER, Call::SetOwner(ANN)),
        // The old owner and the dismissed operator are both out. The new owner may appoint another.
        (OWNER, pay(STRICT, &[(BOB, 1)])),
        (AGENT, pay(STRICT, &[(BOB, 1)])),
        (ANN, pay(STRICT, &[(BOB, 1)])),
        (AGENT, Call::SetOperator(AGENT)),
        (ANN, Call::SetOperator(BOB)),
        (BOB, pay(STRICT, &[(CY, 1)])),
        (BOB, Call::SetOwner(BOB)),
    ]);
    Scenario { name: format!("LANG3-B09 overrides {kind:?}"), setup, steps }
}

/// Creations that must fail, and one that must not.
fn constructors(kind: Kind) -> Vec<Scenario> {
    let good = setup(kind, n(1_000));
    let mut setups = vec![
        ("zero owner", Setup { first: Address::ZERO, ..good.clone() }),
        ("empty supply", Setup { amount: n(0), ..good.clone() }),
    ];
    if kind == Kind::Treasury {
        setups.push(("zero operator", Setup { agent: Address::ZERO, ..good.clone() }));
        // The first unit count whose product with 100 passes 2^256. The panic comes before the zero owner's check.
        let over = (two_to(256) - 1u32) / 100u32 + 1u32;
        setups.push(("overflowing supply", Setup { amount: over.clone(), ..good.clone() }));
        setups.push(("overflow before checks", Setup { amount: over, first: Address::ZERO, ..good }));
    }
    setups
        .into_iter()
        .map(|(what, setup)| Scenario { name: format!("LANG3-B10 {what} {kind:?}"), setup, steps: vec![] })
        .collect()
}

/// Several transactions of random length, mode, callers, recipients and amounts, most of them near a boundary.
pub fn random(kind: Kind, rng: &mut Rng, index: usize) -> Scenario {
    let mut setup = setup(kind, n(100 * (1 + rng.below(50) as u128)));
    if rng.below(2) == 0 {
        setup.cap = n(1 + rng.below(2_000) as u128);
    }
    let supply = if kind == Kind::Payroll { setup.amount.clone() } else { &setup.amount * 100u32 };
    let supply = u128::try_from(supply).unwrap() as usize;
    let steps = (0..12)
        .map(|_| {
            let caller = match rng.below(8) {
                0 => *rng.pick(&ACCOUNTS[..7]),
                1 => OWNER,
                _ => holder(kind),
            };
            match rng.below(24) {
                0 => return (caller, Call::SetOwner(*rng.pick(&ACCOUNTS))),
                1 => return (caller, Call::SetOperator(*rng.pick(&ACCOUNTS))),
                _ => {}
            }
            let payments: Vec<(Address, BigUint)> = (0..4)
                .map(|_| {
                    let to = if rng.below(12) == 0 { *rng.pick(&ACCOUNTS) } else { *rng.pick(&ACCOUNTS[..6]) };
                    let most = if rng.below(12) == 0 { supply + 2 } else { supply / 8 + 1 };
                    let amount = if rng.below(10) == 0 { 0 } else { rng.below(most) };
                    (to, n(amount as u128))
                })
                .collect();
            let count = if rng.below(12) == 0 { 5 } else { rng.below(5) };
            (caller, pay_words(rng.below(2) as u8, n(count as u128), &payments))
        })
        .collect();
    Scenario { name: format!("LANG2-B11 random {index} {kind:?}"), setup, steps }
}

/// Every fixed scenario of `kind`.
pub fn fixed(kind: Kind) -> Vec<Scenario> {
    let mut all = vec![
        headline(kind),
        lengths(kind),
        failures(kind),
        early_exit(kind),
        repeated(kind),
        wide(kind),
        unauthorized(kind),
        bad_mode(kind),
        overrides(kind),
    ];
    all.extend(constructors(kind));
    all
}
