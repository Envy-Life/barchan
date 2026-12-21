//! RFC 0018: the constant-product pool's independent model.
//!
//! The pool of RFC 0018 D3 over unbounded naturals: two token addresses fixed at creation, two reserves, a
//! share supply and each provider's shares. Amounts are `BigUint`, and each rule is the RFC's formula applied
//! directly, so the model shares no code or strategy with the Rattle items, the plan, the generated Yul or the
//! Solidity reference pool. Every `uint256` argument above `CAP = 2¹¹² − 1` reverts before any arithmetic.
//!
//! A pool call is planned here without touching a token: `Pool::plan` checks the call, names the token calls
//! it makes in order and the state and event it commits after them. `world::World` runs those token calls
//! against its token models; any failure reverts the whole call. Tokens are assumed to move exactly the
//! amounts asked, with no callbacks and no unsolicited balance changes.
//!
//! Every `uint256` argument counts as an amount, including `minOut` and the deposit maxima and withdrawal
//! minima, so any of them above `CAP` reverts. A successful call writes each pool field it changes exactly once:
//! a swap both reserves, a seed, an addition or a removal both reserves, `totalShares` and the caller's shares,
//! and creation the two token addresses. Each of those always changes on success, so this is also the set of
//! changed fields.

use std::collections::BTreeMap;
use std::sync::LazyLock;

use num_bigint::BigUint;

use crate::address::Address;
use crate::codegen::abi::{AbiType, keccak256};
use crate::layout;
use crate::oracle::token::{self, MAX, Token, TokenModel};
use crate::oracle::world::{Kind, World};
use crate::oracle::{ExpectedLog, selector, word};
use crate::scenarios::Action;
use crate::vectors::SplitMix64;

/// `2¹¹² − 1`, the largest reserve, share supply and amount argument.
pub static CAP: LazyLock<BigUint> = LazyLock::new(|| (BigUint::from(1u8) << 112u32) - 1u8);

pub const TOKEN_X: &str = "tokenX()";
pub const TOKEN_Y: &str = "tokenY()";
pub const RESERVES: &str = "reserves()";
pub const TOTAL_SHARES: &str = "totalShares()";
pub const SHARES_OF: &str = "sharesOf(address)";
/// The pool's ABI, as RFC 0018 D3 fixes it.
pub const SIGNATURES: [&str; 10] = [
    "swapXForY(uint256,uint256)",
    "swapYForX(uint256,uint256)",
    "seed(uint256,uint256)",
    "addLiquidity(uint256,uint256,uint256)",
    "removeLiquidity(uint256,uint256,uint256)",
    TOKEN_X,
    TOKEN_Y,
    RESERVES,
    TOTAL_SHARES,
    SHARES_OF,
];
const SWAP_EVENT: &str = "Swap(address,uint256,uint256,bool)";
const DEPOSIT_EVENT: &str = "Deposit(address,uint256,uint256,uint256)";
const WITHDRAW_EVENT: &str = "Withdraw(address,uint256,uint256,uint256)";

/// A pool call, as its caller sends it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Call {
    /// `swapXForY(amountIn, minOut)` when `x_for_y`, else `swapYForX(amountIn, minOut)`.
    Swap { x_for_y: bool, amount_in: BigUint, min_out: BigUint },
    /// `seed(amountX, amountY)`: the first deposit.
    Seed { amount_x: BigUint, amount_y: BigUint },
    /// `addLiquidity(shares, maxX, maxY)`.
    Add { shares: BigUint, max_x: BigUint, max_y: BigUint },
    /// `removeLiquidity(shares, minX, minY)`.
    Remove { shares: BigUint, min_x: BigUint, min_y: BigUint },
}

impl Call {
    /// Every `uint256` argument, each of which must be at most `CAP`.
    fn amounts(&self) -> Vec<&BigUint> {
        match self {
            Call::Swap { amount_in, min_out, .. } => vec![amount_in, min_out],
            Call::Seed { amount_x, amount_y } => vec![amount_x, amount_y],
            Call::Add { shares, max_x, max_y } => vec![shares, max_x, max_y],
            Call::Remove { shares, min_x, min_y } => vec![shares, min_x, min_y],
        }
    }
}

/// An event of the pool. Each names the caller as its one indexed field.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Event {
    Swap { trader: Address, amount_in: BigUint, amount_out: BigUint, x_for_y: bool },
    Deposit { provider: Address, shares: BigUint, amount_x: BigUint, amount_y: BigUint },
    Withdraw { provider: Address, shares: BigUint, amount_x: BigUint, amount_y: BigUint },
}

impl Event {
    /// The log the pool emits for this event.
    pub fn log(&self) -> ExpectedLog {
        let (signature, who, data) = match self {
            Event::Swap { trader, amount_in, amount_out, x_for_y } => {
                (SWAP_EVENT, trader, vec![amount_in.clone(), amount_out.clone(), BigUint::from(u8::from(*x_for_y))])
            }
            Event::Deposit { provider, shares, amount_x, amount_y } => {
                (DEPOSIT_EVENT, provider, vec![shares.clone(), amount_x.clone(), amount_y.clone()])
            }
            Event::Withdraw { provider, shares, amount_x, amount_y } => {
                (WITHDRAW_EVENT, provider, vec![shares.clone(), amount_x.clone(), amount_y.clone()])
            }
        };
        let data = data.iter().flat_map(|v| word(v).expect("an amount within CAP")).collect();
        ExpectedLog { topics: vec![keccak256(signature.as_bytes()), who.word()], data }
    }
}

/// Which pool field a successful call writes, for the write set.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Field {
    ReserveX,
    ReserveY,
    TotalShares,
    /// The caller's entry in the share map.
    Shares,
}

/// What a pool call does if every token call it makes succeeds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Plan {
    /// The token calls in order: the token's address and the call, all made with the pool as the caller.
    pub calls: Vec<(Address, token::Call)>,
    /// The pool's state afterwards.
    pub next: Pool,
    /// The event the pool emits after its token calls.
    pub event: Event,
    /// The returned words.
    pub output: Vec<BigUint>,
    /// The fields the call writes.
    pub writes: Vec<Field>,
}

/// The pool's whole state. Only nonzero share balances are stored, so equal pools compare equal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pool {
    token_x: Address,
    token_y: Address,
    reserve_x: BigUint,
    reserve_y: BigUint,
    total_shares: BigUint,
    shares: BTreeMap<Address, BigUint>,
}

/// `out = ⌊997·d·y / (1000·x + 997·d)⌋`, D3's swap quote for input reserve `x`, output reserve `y` and input
/// `d`. `None` for a zero denominator.
pub fn quote(x: &BigUint, y: &BigUint, d: &BigUint) -> Option<BigUint> {
    let denominator = 1000u32 * x + 997u32 * d;
    (denominator != BigUint::ZERO).then(|| 997u32 * d * y / denominator)
}

/// `⌈a / b⌉` for a nonzero `b`.
fn ceil_div(a: &BigUint, b: &BigUint) -> BigUint {
    (a + b - 1u8) / b
}

impl Pool {
    /// A pool over `token_x` and `token_y` with nothing deposited. `None` unless both are nonzero and distinct.
    pub fn deploy(token_x: Address, token_y: Address) -> Option<Pool> {
        if token_x == Address::ZERO || token_y == Address::ZERO || token_x == token_y {
            return None;
        }
        let zero = BigUint::ZERO;
        Some(Pool {
            token_x,
            token_y,
            reserve_x: zero.clone(),
            reserve_y: zero.clone(),
            total_shares: zero,
            shares: BTreeMap::new(),
        })
    }

    pub fn token_x(&self) -> Address {
        self.token_x
    }

    pub fn token_y(&self) -> Address {
        self.token_y
    }

    /// `(reserveX, reserveY)`.
    pub fn reserves(&self) -> (BigUint, BigUint) {
        (self.reserve_x.clone(), self.reserve_y.clone())
    }

    pub fn total_shares(&self) -> BigUint {
        self.total_shares.clone()
    }

    pub fn shares_of(&self, provider: Address) -> BigUint {
        self.shares.get(&provider).cloned().unwrap_or_default()
    }

    /// Plans `call` from the immediate `caller` with the pool at `this`, or `None` where the pool itself
    /// rejects it before any token call. A planned call may still fail in a token.
    pub fn plan(&self, this: Address, caller: Address, call: &Call) -> Option<Plan> {
        if call.amounts().iter().any(|a| **a > *CAP) {
            return None;
        }
        let zero = BigUint::ZERO;
        let mut next = self.clone();
        match call {
            Call::Swap { x_for_y, amount_in: d, min_out } => {
                let (x, y, input, output) = if *x_for_y {
                    (&self.reserve_x, &self.reserve_y, self.token_x, self.token_y)
                } else {
                    (&self.reserve_y, &self.reserve_x, self.token_y, self.token_x)
                };
                if *x == zero || *y == zero || *d == zero || x + d > *CAP {
                    return None;
                }
                let out = quote(x, y, d).expect("a positive reserve");
                if out == zero || out < *min_out {
                    return None;
                }
                let (new_in, new_out) = (x + d, y - &out);
                if *x_for_y {
                    (next.reserve_x, next.reserve_y) = (new_in, new_out);
                } else {
                    (next.reserve_y, next.reserve_x) = (new_in, new_out);
                }
                let calls = vec![
                    (input, token::Call::TransferFrom { from: caller, to: this, value: d.clone() }),
                    (output, token::Call::Transfer { to: caller, value: out.clone() }),
                ];
                let event =
                    Event::Swap { trader: caller, amount_in: d.clone(), amount_out: out.clone(), x_for_y: *x_for_y };
                Some(Plan { calls, next, event, output: vec![out], writes: vec![Field::ReserveX, Field::ReserveY] })
            }
            Call::Seed { amount_x, amount_y } => {
                if self.total_shares != zero || *amount_x == zero || *amount_y == zero {
                    return None;
                }
                // An empty share supply means empty reserves (the last burn pays both out), so the deposit sets them.
                next.reserve_x = amount_x.clone();
                next.reserve_y = amount_y.clone();
                next.total_shares = amount_x.clone();
                store(&mut next.shares, caller, self.shares_of(caller) + amount_x);
                let calls = self.pulls(this, caller, amount_x, amount_y);
                let event = Event::Deposit {
                    provider: caller,
                    shares: amount_x.clone(),
                    amount_x: amount_x.clone(),
                    amount_y: amount_y.clone(),
                };
                Some(Plan { calls, next, event, output: vec![amount_x.clone()], writes: Field::ALL.to_vec() })
            }
            Call::Add { shares: s, max_x, max_y } => {
                let total = &self.total_shares;
                if *total == zero || *s == zero {
                    return None;
                }
                let cx = ceil_div(&(s * &self.reserve_x), total);
                let cy = ceil_div(&(s * &self.reserve_y), total);
                next.total_shares = total + s;
                next.reserve_x = &self.reserve_x + &cx;
                next.reserve_y = &self.reserve_y + &cy;
                if cx > *max_x
                    || cy > *max_y
                    || next.total_shares > *CAP
                    || next.reserve_x > *CAP
                    || next.reserve_y > *CAP
                {
                    return None;
                }
                store(&mut next.shares, caller, self.shares_of(caller) + s);
                let calls = self.pulls(this, caller, &cx, &cy);
                let event =
                    Event::Deposit { provider: caller, shares: s.clone(), amount_x: cx.clone(), amount_y: cy.clone() };
                Some(Plan { calls, next, event, output: vec![cx, cy], writes: Field::ALL.to_vec() })
            }
            Call::Remove { shares: s, min_x, min_y } => {
                let owned = self.shares_of(caller);
                if *s == zero || *s > owned {
                    return None;
                }
                let total = &self.total_shares;
                let px = s * &self.reserve_x / total;
                let py = s * &self.reserve_y / total;
                if px == zero || py == zero || px < *min_x || py < *min_y {
                    return None;
                }
                store(&mut next.shares, caller, owned - s);
                next.total_shares = total - s;
                next.reserve_x = &self.reserve_x - &px;
                next.reserve_y = &self.reserve_y - &py;
                let calls = vec![
                    (self.token_x, token::Call::Transfer { to: caller, value: px.clone() }),
                    (self.token_y, token::Call::Transfer { to: caller, value: py.clone() }),
                ];
                let event =
                    Event::Withdraw { provider: caller, shares: s.clone(), amount_x: px.clone(), amount_y: py.clone() };
                Some(Plan { calls, next, event, output: vec![px, py], writes: Field::ALL.to_vec() })
            }
        }
    }

    /// A deposit's token calls: X, then Y, each pulled from `caller` into the pool.
    fn pulls(&self, this: Address, caller: Address, x: &BigUint, y: &BigUint) -> Vec<(Address, token::Call)> {
        let pull = |value: &BigUint| token::Call::TransferFrom { from: caller, to: this, value: value.clone() };
        vec![(self.token_x, pull(x)), (self.token_y, pull(y))]
    }

    /// `Err` unless the share supply is the sum of the providers' shares, and every reserve and the share
    /// supply are within `CAP`.
    pub fn check_shares(&self) -> Result<(), String> {
        let sum: BigUint = self.shares.values().sum();
        if sum != self.total_shares {
            return Err(format!("shares sum to {sum}, but totalShares is {}", self.total_shares));
        }
        for (what, v) in [("reserveX", &self.reserve_x), ("reserveY", &self.reserve_y), ("totalShares", &sum)] {
            if *v > *CAP {
                return Err(format!("{what} {v} exceeds CAP"));
            }
        }
        Ok(())
    }
}

impl Field {
    const ALL: [Field; 4] = [Field::ReserveX, Field::ReserveY, Field::TotalShares, Field::Shares];
}

/// Sets `key` to `value`, keeping the map free of zero entries.
fn store(map: &mut BTreeMap<Address, BigUint>, key: Address, value: BigUint) {
    if value == BigUint::ZERO {
        map.remove(&key);
    } else {
        map.insert(key, value);
    }
}

/// The pool as a deployed contract, at the roots its `ORACLE` line states:
/// `pool tokenX <R> tokenY <R> reserveX <R> reserveY <R> totalShares <R> shares <R>`. `shares` maps an
/// address to a `uint256`; every other field is one word at its root.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PoolModel {
    pub token_x_root: u64,
    pub token_y_root: u64,
    pub reserve_x_root: u64,
    pub reserve_y_root: u64,
    pub total_shares_root: u64,
    pub shares_root: u64,
}

impl PoolModel {
    /// The roots in the `ORACLE` line's order.
    pub fn roots(&self) -> [u64; 6] {
        [
            self.token_x_root,
            self.token_y_root,
            self.reserve_x_root,
            self.reserve_y_root,
            self.total_shares_root,
            self.shares_root,
        ]
    }

    /// The constructor's argument kinds: `(address tokenX, address tokenY)`.
    pub fn constructor(&self) -> &'static [AbiType] {
        &[AbiType::Address, AbiType::Address]
    }

    pub fn shares_slot(&self, provider: &Address) -> [u8; 32] {
        layout::nested(self.shares_root, &[*provider])
    }

    /// The position of `field`, whose share entry is `caller`'s.
    pub fn slot(&self, field: Field, caller: &Address) -> [u8; 32] {
        match field {
            Field::ReserveX => layout::root(self.reserve_x_root),
            Field::ReserveY => layout::root(self.reserve_y_root),
            Field::TotalShares => layout::root(self.total_shares_root),
            Field::Shares => self.shares_slot(caller),
        }
    }

    /// The positions a creation writes: the two token addresses.
    pub fn deploy_writes(&self) -> Vec<[u8; 32]> {
        vec![layout::root(self.token_x_root), layout::root(self.token_y_root)]
    }

    /// Every position to check after a step over `parties`: a label, the position and the expected word.
    pub fn positions(&self, p: &Pool, parties: &[(String, Address)]) -> Vec<(String, [u8; 32], BigUint)> {
        let address = |a: Address| BigUint::from_bytes_be(&a.0);
        let mut out = vec![
            ("tokenX slot".to_owned(), layout::root(self.token_x_root), address(p.token_x)),
            ("tokenY slot".to_owned(), layout::root(self.token_y_root), address(p.token_y)),
            ("reserveX slot".to_owned(), layout::root(self.reserve_x_root), p.reserve_x.clone()),
            ("reserveY slot".to_owned(), layout::root(self.reserve_y_root), p.reserve_y.clone()),
            ("totalShares slot".to_owned(), layout::root(self.total_shares_root), p.total_shares.clone()),
        ];
        for (n, a) in parties {
            out.push((format!("shares of {n} slot"), self.shares_slot(a), p.shares_of(*a)));
        }
        out
    }
}

/// The calldata of a view with these argument words.
fn view(signature: &str, args: &[[u8; 32]]) -> Vec<u8> {
    [selector(signature), args.concat()].concat()
}

/// Every view to check after a step over `parties`: a label, the calldata and the expected return data.
pub fn getters(p: &Pool, parties: &[(String, Address)]) -> Vec<(String, Vec<u8>, Vec<u8>)> {
    let w = |v: &BigUint| word(v).expect("a pool value within CAP").to_vec();
    let mut out = vec![
        (TOKEN_X.to_owned(), view(TOKEN_X, &[]), p.token_x.word().to_vec()),
        (TOKEN_Y.to_owned(), view(TOKEN_Y, &[]), p.token_y.word().to_vec()),
        (RESERVES.to_owned(), view(RESERVES, &[]), [w(&p.reserve_x), w(&p.reserve_y)].concat()),
        (TOTAL_SHARES.to_owned(), view(TOTAL_SHARES, &[]), w(&p.total_shares)),
    ];
    for (n, a) in parties {
        out.push((format!("sharesOf({n})"), view(SHARES_OF, &[a.word()]), w(&p.shares_of(*a))));
    }
    out
}

/// Which contract a history step calls.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Target {
    /// The pool's token X.
    X,
    /// The pool's token Y.
    Y,
    /// The pool.
    Pool,
}

/// One transaction of a pool history.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Step {
    pub target: Target,
    /// The sender, and so the immediate caller.
    pub caller: Address,
    pub action: Action,
    /// The value sent, in wei: 1 now and then, which every function rejects.
    pub value: u64,
}

/// Where a history's world places X, Y and the pool. A history's outcomes do not depend on these addresses.
const HISTORY_ADDRESSES: [Address; 3] = [Address([0xa0; 20]), Address([0xb0; 20]), Address([0xc0; 20])];

impl Target {
    /// Where a history's world places the contract. A rendered history names it instead.
    pub fn address(self) -> Address {
        HISTORY_ADDRESSES[self as usize]
    }
}

/// A reproducible pool history of `len` random calls, drawn from SplitMix64 with `seed`, after a fixed setup.
///
/// Tokens X and Y each issue `supply` to `providers[0]`, which the pool (X, Y) then trades. The setup sends a
/// third of each supply to every other provider, has each provider approve the pool for `CAP` of both tokens,
/// and seeds the pool from `providers[0]` with a sixth of each supply, capped at `CAP`. Each random call comes
/// from a uniformly chosen provider, sends 1 wei one time in 32, and is, with these weights out of 12: an
/// approval of X or Y (3), a swap of X for Y (2) or of Y for X (2), a seed (1), an addition (2) or a removal (2).
/// While the pool is empty, half of the calls other than approvals become seeds. Amounts are drawn around the
/// model's own quotes, costs, payouts, balances, allowances and bounds (`choose`), so most calls meet a boundary
/// on one side or the other; a removal burns at most half of the caller's shares unless it draws all of them. A call that fails stays in the history: the runtime must
/// revert it too. The stream is part of the test's identity: changing it changes the recorded scenarios.
pub fn history(seed: u64, providers: &[Address], supply: &BigUint, len: usize) -> Vec<Step> {
    assert!(!providers.is_empty(), "a history needs a provider");
    let [x, y, p] = HISTORY_ADDRESSES;
    let token = Kind::Token(TokenModel { supply_root: 0, balances_root: 1, allowances_root: 2 });
    let pool = Kind::Pool(PoolModel {
        token_x_root: 0,
        token_y_root: 1,
        reserve_x_root: 2,
        reserve_y_root: 3,
        total_shares_root: 4,
        shares_root: 5,
    });
    let (holder, w) = (providers[0], |v: &BigUint| word(v).expect("a word"));
    let mut world = World::default();
    for (at, kind, args) in [
        (x, token, [holder.word(), w(supply)].concat()),
        (y, token, [holder.word(), w(supply)].concat()),
        (p, pool, [x.word(), y.word()].concat()),
    ] {
        world = world.deploy(kind, at, &args, 0).expect("the history's deployments succeed").0;
    }
    let mut steps = vec![];
    let third = supply / 3u8;
    let sixth = (supply / 6u8).min(CAP.clone());
    for other in &providers[1..] {
        for target in [Target::X, Target::Y] {
            steps.push(Step {
                target,
                caller: holder,
                action: Action::Transfer { to: *other, amount: third.clone() },
                value: 0,
            });
        }
    }
    for provider in providers {
        for target in [Target::X, Target::Y] {
            let action = Action::Approve { spender: p, amount: CAP.clone() };
            steps.push(Step { target, caller: *provider, action, value: 0 });
        }
    }
    steps.push(Step {
        target: Target::Pool,
        caller: holder,
        action: Action::Seed { amount_x: sixth.clone(), amount_y: sixth },
        value: 0,
    });
    for step in &steps {
        world = world
            .call(step.target.address(), step.caller, &step.action, 0)
            .ok()
            .flatten()
            .expect("the setup succeeds")
            .0;
    }
    let mut g = SplitMix64(seed);
    for _ in 0..len {
        let caller = providers[(g.next() % providers.len() as u64) as usize];
        let value = u64::from(g.next().is_multiple_of(32));
        let mut method = g.next() % 12;
        let pool_state = world.pool(&p).expect("the pool").clone();
        let ledger = |at: Address| world.ledger(&at).expect("a token").clone();
        let (lx, ly) = (ledger(x), ledger(y));
        let (rx, ry) = pool_state.reserves();
        let total = pool_state.total_shares();
        let own = pool_state.shares_of(caller);
        // An empty pool rejects every call but a seed, so half of those calls become seeds.
        if total == BigUint::ZERO && method >= 3 && g.next().is_multiple_of(2) {
            method = 7;
        }
        let (target, action) = match method {
            0..=2 => {
                let (target, l) = if g.next().is_multiple_of(2) { (Target::X, &lx) } else { (Target::Y, &ly) };
                let balance = l.balance_of(caller);
                let amount = choose(&mut g, &[BigUint::ZERO, balance.clone(), CAP.clone(), MAX.clone()], &balance);
                (target, Action::Approve { spender: p, amount })
            }
            3..=6 => {
                let x_for_y = method < 5;
                let (l, input, output) = if x_for_y { (&lx, &rx, &ry) } else { (&ly, &ry, &rx) };
                let (balance, allowed) = (l.balance_of(caller), l.allowance(caller, p));
                let room = if *CAP > *input { &*CAP - input } else { BigUint::ZERO };
                // Half the budget, so that a swap rarely spends a whole balance.
                let budget = balance.clone().min(allowed.clone()).min(room.clone()) / 2u8;
                let amount_in = choose(
                    &mut g,
                    &[BigUint::ZERO, BigUint::from(1u8), up(&balance), up(&allowed), up(&room), &*CAP + 1u8],
                    &budget,
                );
                let q = quote(input, output, &amount_in).unwrap_or_default();
                let min_out = choose(&mut g, &[BigUint::ZERO, q.clone(), up(&q), &*CAP + 1u8], &q);
                (Target::Pool, Action::Swap { x_for_y, amount_in, min_out })
            }
            7 => {
                let budget = |l: &Token| l.balance_of(caller).min(l.allowance(caller, p)).min(CAP.clone());
                let (bx, by) = (budget(&lx), budget(&ly));
                let amount_x = choose(&mut g, &[BigUint::ZERO, &*CAP + 1u8], &bx);
                let amount_y = choose(&mut g, &[BigUint::ZERO, by.clone()], &by);
                (Target::Pool, Action::Seed { amount_x, amount_y })
            }
            8 | 9 => {
                let room = if *CAP > total { &*CAP - &total } else { BigUint::ZERO };
                // Fewer shares than the caller can pay for with its balances and allowances, at most S.
                let afford = |l: &Token, r: &BigUint| {
                    let budget = l.balance_of(caller).min(l.allowance(caller, p));
                    if *r == BigUint::ZERO {
                        BigUint::ZERO
                    } else {
                        (budget * &total / r).max(BigUint::from(1u8)) - 1u8
                    }
                };
                let bound = total.clone().min(afford(&lx, &rx)).min(afford(&ly, &ry));
                let shares = choose(&mut g, &[BigUint::ZERO, BigUint::from(1u8), total.clone(), up(&room)], &bound);
                let cost =
                    |r: &BigUint| if total == BigUint::ZERO { BigUint::ZERO } else { ceil_div(&(&shares * r), &total) };
                let (cx, cy) = (cost(&rx), cost(&ry));
                let max_x = choose(&mut g, &[cx.clone(), CAP.clone(), &*CAP + 1u8], &cx);
                let max_y = choose(&mut g, &[cy.clone(), CAP.clone(), cy.clone().max(BigUint::from(1u8)) - 1u8], &cy);
                (Target::Pool, Action::AddLiquidity { shares, max_x, max_y })
            }
            _ => {
                let shares = choose(&mut g, &[BigUint::ZERO, BigUint::from(1u8), own.clone(), up(&own)], &(&own / 2u8));
                let pay = |r: &BigUint| if total == BigUint::ZERO { BigUint::ZERO } else { &shares * r / &total };
                let (px, py) = (pay(&rx), pay(&ry));
                let min_x = choose(&mut g, &[BigUint::ZERO, px.clone(), up(&px)], &px);
                let min_y = choose(&mut g, &[BigUint::ZERO, py.clone(), up(&py)], &py);
                (Target::Pool, Action::RemoveLiquidity { shares, min_x, min_y })
            }
        };
        if let Some((next, _)) = world.call(target.address(), caller, &action, value).expect("a call") {
            world = next;
        }
        steps.push(Step { target, caller, action, value });
    }
    steps
}

/// `v + 1`, or `M` for `v = M`: a value just past a bound that a call can still encode.
fn up(v: &BigUint) -> BigUint {
    (v + 1u8).min(MAX.clone())
}

/// From draws of `g`: three times in four a value within `bound`, the bound itself or a uniform value up to
/// it alike, and otherwise one of `specials`, each equally likely.
fn choose(g: &mut SplitMix64, specials: &[BigUint], bound: &BigUint) -> BigUint {
    match g.next() % 8 {
        0..=2 => bound.clone(),
        3..=5 => g.word() % (bound + 1u8),
        _ => specials[(g.next() % specials.len() as u64) as usize].clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const X: Address = Address([0x0a; 20]);
    const Y: Address = Address([0x0b; 20]);
    const P: Address = Address([0x0c; 20]);
    const A: Address = Address([0x11; 20]);

    fn n(v: u64) -> BigUint {
        BigUint::from(v)
    }

    fn seeded(x: BigUint, y: BigUint) -> Pool {
        let pool = Pool::deploy(X, Y).unwrap();
        pool.plan(P, A, &Call::Seed { amount_x: x, amount_y: y }).unwrap().next
    }

    /// D3's quote on D4's numbers, and the fee-less quote that the RFC says pays 909.
    #[test]
    fn the_quote_matches_the_rfc() {
        assert_eq!(quote(&n(1000), &n(10_000), &n(100)), Some(n(906)));
        assert_eq!(quote(&n(10_000), &n(1000), &n(100)), Some(n(9)));
        assert_eq!(quote(&n(10_000), &n(1000), &n(1)), Some(n(0)));
        let big = BigUint::from(1u8) << 80u32;
        assert_eq!(quote(&big, &n(1997), &big), Some(n(997)));
        assert_eq!(quote(&big, &n(1997), &(&big - 1u8)), Some(n(996)));
        assert_eq!(n(100) * n(10_000) / n(1100), n(909), "without the fee");
        assert_eq!(quote(&n(0), &n(1), &n(0)), None);
    }

    #[test]
    fn a_swap_rejects_each_bound() {
        let pool = seeded(n(1000), n(10_000));
        let swap = |d: BigUint, min: u64| Call::Swap { x_for_y: true, amount_in: d, min_out: n(min) };
        assert!(pool.plan(P, A, &swap(n(100), 906)).is_some());
        for (call, why) in [
            (swap(n(100), 907), "minOut"),
            (swap(n(0), 0), "zero input"),
            (swap(CAP.clone(), 0), "x + d above CAP"),
            (swap(&*CAP + 1u8, 0), "amount above CAP"),
            (Call::Swap { x_for_y: true, amount_in: n(1), min_out: &*CAP + 1u8 }, "minOut above CAP"),
            (Call::Swap { x_for_y: false, amount_in: n(1), min_out: n(0) }, "out rounds to zero"),
        ] {
            assert!(pool.plan(P, A, &call).is_none(), "{why}");
        }
        assert!(Pool::deploy(X, Y).unwrap().plan(P, A, &swap(n(1), 0)).is_none(), "empty reserves");
    }

    #[test]
    fn deploy_needs_two_distinct_nonzero_tokens() {
        assert!(Pool::deploy(X, X).is_none());
        assert!(Pool::deploy(Address::ZERO, Y).is_none());
        assert!(Pool::deploy(X, Address::ZERO).is_none());
    }

    #[test]
    fn the_last_burn_returns_both_reserves() {
        let pool = seeded(n(7), n(3));
        let all = Call::Remove { shares: n(7), min_x: n(7), min_y: n(3) };
        let plan = pool.plan(P, A, &all).unwrap();
        assert_eq!((plan.output.clone(), plan.next.total_shares()), (vec![n(7), n(3)], n(0)));
        assert_eq!(plan.next.reserves(), (n(0), n(0)));
        plan.next.check_shares().unwrap();
        let seed_again = Call::Seed { amount_x: n(1), amount_y: n(1) };
        assert!(plan.next.plan(P, A, &seed_again).is_some(), "an empty pool can be seeded again");
        assert!(pool.plan(P, A, &seed_again).is_none(), "a seeded pool cannot");
    }
}
