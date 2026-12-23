//! RFC 0007: the token's independent model.
//!
//! A fixed-supply ERC-20 ledger over unbounded naturals. It applies the RFC's policy directly and shares no
//! code or strategy with the plan, the generated Yul, the Rattle source or A's 256-bit limbs: amounts are
//! `BigUint`, and each result is checked against `M = 2²⁵⁶ − 1` once, after exact arithmetic.
//!
//! A call either succeeds with exactly one event or fails. A failure changes nothing, which is the model of
//! an empty revert with full rollback. RFC 0017's managed token (`managed`) keeps the same ledger and adds
//! `mint` and `burn`, which the fixed-supply token never calls. Absent balances and allowances are zero, and a
//! zero value is never stored, so two models are equal exactly when every getter agrees.

use std::collections::BTreeMap;
use std::sync::LazyLock;

use anyhow::{Result, bail};
use num_bigint::BigUint;

use crate::address::Address;
use crate::codegen::abi::{AbiType, keccak256};
use crate::layout;
use crate::oracle::{Effect, ExpectedLog, Stateful, constructor_args, selector, true_word, word};
use crate::scenarios::Action;
use crate::vectors::SplitMix64;

/// The token's ABI, as RFC 0007 fixes it.
const TOTAL_SUPPLY: &str = "totalSupply()";
const BALANCE_OF: &str = "balanceOf(address)";
const ALLOWANCE: &str = "allowance(address,address)";
const SIGNATURES: [&str; 6] = [
    TOTAL_SUPPLY,
    BALANCE_OF,
    ALLOWANCE,
    "transfer(address,uint256)",
    "approve(address,uint256)",
    "transferFrom(address,address,uint256)",
];
const TRANSFER_EVENT: &str = "Transfer(address,address,uint256)";
const APPROVAL_EVENT: &str = "Approval(address,address,uint256)";

/// `2²⁵⁶ − 1`, the largest value of a `uint256`.
pub static MAX: LazyLock<BigUint> = LazyLock::new(|| (BigUint::from(1u8) << 256u32) - 1u8);

/// A mutating call, as the token's caller sends it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Call {
    Transfer { to: Address, value: BigUint },
    Approve { spender: Address, value: BigUint },
    TransferFrom { from: Address, to: Address, value: BigUint },
}

impl Call {
    /// The `uint256` argument.
    pub fn amount(&self) -> &BigUint {
        let (Call::Transfer { value, .. } | Call::Approve { value, .. } | Call::TransferFrom { value, .. }) = self;
        value
    }
}

/// An event, with its two indexed addresses and its data word.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Event {
    Transfer { from: Address, to: Address, value: BigUint },
    Approval { owner: Address, spender: Address, value: BigUint },
}

/// The ledger. Only nonzero entries are stored.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    supply: BigUint,
    balances: BTreeMap<Address, BigUint>,
    allowances: BTreeMap<(Address, Address), BigUint>,
}

impl Token {
    /// Issues `supply` to `holder` and logs the issuance as a transfer from the zero address. `None` for a
    /// zero holder or a supply above `M`.
    pub fn deploy(holder: Address, supply: BigUint) -> Option<(Token, Event)> {
        if holder == Address::ZERO || supply > *MAX {
            return None;
        }
        let mut token = Token { supply: supply.clone(), balances: BTreeMap::new(), allowances: BTreeMap::new() };
        store(&mut token.balances, holder, supply.clone());
        Some((token, Event::Transfer { from: Address::ZERO, to: holder, value: supply }))
    }

    pub fn total_supply(&self) -> BigUint {
        self.supply.clone()
    }

    pub fn balance_of(&self, account: Address) -> BigUint {
        self.balances.get(&account).cloned().unwrap_or_default()
    }

    pub fn allowance(&self, owner: Address, spender: Address) -> BigUint {
        self.allowances.get(&(owner, spender)).cloned().unwrap_or_default()
    }

    /// Every nonzero balance, by account.
    pub fn balances(&self) -> impl Iterator<Item = (Address, &BigUint)> {
        self.balances.iter().map(|(a, v)| (*a, v))
    }

    /// Every nonzero allowance, by owner and spender.
    pub fn allowances(&self) -> impl Iterator<Item = (Address, Address, &BigUint)> {
        self.allowances.iter().map(|((o, s), v)| (*o, *s, v))
    }

    /// Applies `call` from the immediate `caller`. `Some(event)` on success, which also returns `true`;
    /// `None` on failure, with the ledger unchanged.
    pub fn apply(&mut self, caller: Address, call: &Call) -> Option<Event> {
        // A `uint256` argument above `M` cannot be encoded, so no caller can send it.
        if *call.amount() > *MAX {
            return None;
        }
        match call {
            Call::Transfer { to, value } => self.move_balance(caller, *to, value),
            Call::Approve { spender, value } => {
                if caller == Address::ZERO || *spender == Address::ZERO {
                    return None;
                }
                store(&mut self.allowances, (caller, *spender), value.clone());
                Some(Event::Approval { owner: caller, spender: *spender, value: value.clone() })
            }
            // Every delegated transfer spends the caller's allowance: the owner's own, a self-transfer and an
            // allowance of `M` alike. A zero amount needs no allowance.
            Call::TransferFrom { from, to, value } => {
                let allowed = self.allowance(*from, caller);
                if *value > allowed {
                    return None;
                }
                let event = self.move_balance(*from, *to, value)?;
                store(&mut self.allowances, (*from, caller), allowed - value);
                Some(event)
            }
        }
    }

    /// RFC 0017: issues `value` to `to` and logs it as a transfer from the zero address. `None` for the zero
    /// address or a supply that would exceed `M`; a balance never exceeds the supply, so that bounds it too.
    /// Who may mint is the managed token's rule, not the ledger's.
    pub fn mint(&mut self, to: Address, value: &BigUint) -> Option<Event> {
        let (supply, credited) = (&self.supply + value, self.balance_of(to) + value);
        if to == Address::ZERO || supply > *MAX || credited > *MAX {
            return None;
        }
        self.supply = supply;
        store(&mut self.balances, to, credited);
        Some(Event::Transfer { from: Address::ZERO, to, value: value.clone() })
    }

    /// RFC 0017: retires `value` from `from`'s own balance and logs it as a transfer to the zero address.
    /// `None` for the zero address or a balance, or a supply, that does not cover it.
    pub fn burn(&mut self, from: Address, value: &BigUint) -> Option<Event> {
        let available = self.balance_of(from);
        if from == Address::ZERO || *value > available || *value > self.supply {
            return None;
        }
        self.supply -= value;
        store(&mut self.balances, from, available - value);
        Some(Event::Transfer { from, to: Address::ZERO, value: value.clone() })
    }

    /// Moves `value` from `from` to `to`. A self-transfer still needs the balance and changes nothing.
    fn move_balance(&mut self, from: Address, to: Address, value: &BigUint) -> Option<Event> {
        if from == Address::ZERO || to == Address::ZERO {
            return None;
        }
        let available = self.balance_of(from);
        if *value > available {
            return None;
        }
        if from != to {
            let credited = self.balance_of(to) + value;
            if credited > *MAX {
                return None;
            }
            store(&mut self.balances, from, available - value);
            store(&mut self.balances, to, credited);
        }
        Some(Event::Transfer { from, to, value: value.clone() })
    }
}

/// Sets `key` to `value`, keeping the map free of zero entries so that equal ledgers compare equal.
fn store<K: Ord>(map: &mut BTreeMap<K, BigUint>, key: K, value: BigUint) {
    if value == BigUint::ZERO {
        map.remove(&key);
    } else {
        map.insert(key, value);
    }
}

/// The token as a deployed contract: the ledger above at the roots its `ORACLE` line states,
/// `token supply <R> balances <R> allowances <R>`. Allowances are a two-key map, owner first.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TokenModel {
    pub supply_root: u64,
    pub balances_root: u64,
    pub allowances_root: u64,
}

impl TokenModel {
    pub fn supply_slot(&self) -> [u8; 32] {
        layout::root(self.supply_root)
    }

    pub fn balance_slot(&self, a: &Address) -> [u8; 32] {
        layout::nested(self.balances_root, &[*a])
    }

    pub fn allowance_slot(&self, owner: &Address, spender: &Address) -> [u8; 32] {
        layout::nested(self.allowances_root, &[*owner, *spender])
    }

    /// The positions a successful `call` from `caller` writes. Every balance move between distinct accounts
    /// writes both balances, a self-transfer writes none, and `approve` and every `transferFrom` write the
    /// allowance, even when its value does not change.
    pub(crate) fn writes(&self, caller: Address, call: &Call) -> Vec<[u8; 32]> {
        let moved = |from: Address, to: Address| {
            if from == to { vec![] } else { vec![self.balance_slot(&from), self.balance_slot(&to)] }
        };
        let mut w = match call {
            Call::Transfer { to, .. } => moved(caller, *to),
            Call::Approve { spender, .. } => vec![self.allowance_slot(&caller, spender)],
            Call::TransferFrom { from, to, .. } => {
                [moved(*from, *to), vec![self.allowance_slot(from, &caller)]].concat()
            }
        };
        w.sort();
        w
    }
}

/// The log of `event`, which the managed token emits too.
pub(crate) fn log(event: &Event) -> ExpectedLog {
    let (signature, x, y, value) = match event {
        Event::Transfer { from, to, value } => (TRANSFER_EVENT, from, to, value),
        Event::Approval { owner, spender, value } => (APPROVAL_EVENT, owner, spender, value),
    };
    let topics = vec![keccak256(signature.as_bytes()), x.word(), y.word()];
    ExpectedLog { topics, data: word(value).expect("a word").to_vec() }
}

impl Stateful for TokenModel {
    type State = Token;

    fn signatures(&self) -> &'static [&'static str] {
        &SIGNATURES
    }

    fn constructor(&self) -> &'static [AbiType] {
        &[AbiType::Address, AbiType::Uint256]
    }

    fn supply_is_sum_of_balances(&self) -> bool {
        true
    }

    /// Creation fails on the arguments `constructor_args` rejects or on the zero holder.
    fn deploy(&self, args: &[u8], value: u64) -> Option<(Token, Effect)> {
        let (holder, supply) = constructor_args(args, value)?;
        let (token, event) = Token::deploy(holder, supply)?;
        let mut writes = vec![self.supply_slot(), self.balance_slot(&holder)];
        writes.sort();
        Some((token, Effect { logs: vec![log(&event)], writes, output: vec![] }))
    }

    fn apply(&self, t: &mut Token, sender: &Address, action: &Action, value: u64) -> Result<Option<Effect>> {
        let call = match action {
            Action::Transfer { to, amount } => Call::Transfer { to: *to, value: amount.clone() },
            Action::Approve { spender, amount } => Call::Approve { spender: *spender, value: amount.clone() },
            Action::TransferFrom { from, to, amount } => {
                Call::TransferFrom { from: *from, to: *to, value: amount.clone() }
            }
            Action::Deploy(_)
            | Action::Move { .. }
            | Action::Grant { .. }
            | Action::Revoke { .. }
            | Action::Mint { .. }
            | Action::Burn { .. }
            | Action::Swap { .. }
            | Action::Seed { .. }
            | Action::AddLiquidity { .. }
            | Action::RemoveLiquidity { .. }
            | Action::Deposit { .. }
            | Action::Redeem { .. }
            | Action::Donate { .. } => bail!("the token model has no {action:?}"),
        };
        if value != 0 {
            return Ok(None);
        }
        let Some(event) = t.apply(*sender, &call) else { return Ok(None) };
        Ok(Some(Effect { logs: vec![log(&event)], writes: self.writes(*sender, &call), output: true_word() }))
    }

    fn getters(&self, t: &Token, accounts: &[(String, Address)]) -> Vec<(String, Vec<u8>, BigUint)> {
        let balance_of = selector(BALANCE_OF);
        let allowance = selector(ALLOWANCE);
        let mut out = vec![(TOTAL_SUPPLY.to_owned(), selector(TOTAL_SUPPLY), t.total_supply())];
        for (n, a) in accounts {
            let mut data = Vec::with_capacity(36);
            data.extend_from_slice(&balance_of);
            data.extend_from_slice(&a.word());
            out.push((format!("balanceOf({n})"), data, t.balance_of(*a)));
        }
        for (n, o) in accounts {
            let ow = o.word();
            for (m, s) in accounts {
                let mut data = Vec::with_capacity(68);
                data.extend_from_slice(&allowance);
                data.extend_from_slice(&ow);
                data.extend_from_slice(&s.word());
                out.push((format!("allowance({n}, {m})"), data, t.allowance(*o, *s)));
            }
        }
        out
    }

    fn positions(&self, t: &Token, accounts: &[(String, Address)]) -> Vec<(String, [u8; 32], BigUint)> {
        let mut out = vec![("supply slot".to_owned(), self.supply_slot(), t.total_supply())];
        for (n, a) in accounts {
            out.push((format!("balance of {n} slot"), self.balance_slot(a), t.balance_of(*a)));
        }
        for (n, o) in accounts {
            for (m, s) in accounts {
                out.push((format!("allowance of {n} for {m} slot"), self.allowance_slot(o, s), t.allowance(*o, *s)));
            }
        }
        out
    }
}

/// One call of a history: its immediate caller and the call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Step {
    pub caller: Address,
    pub call: Call,
}

/// A reproducible history of `len` calls on a token issued to `holder`, drawn from SplitMix64 with `seed`.
///
/// Callers are the nonzero `accounts`, and address arguments are any of `accounts`, so the zero address
/// appears when listed. Each method is equally likely. Each amount is one of 0, 1, 2¹²⁸ − 1, 2¹²⁸, 2¹²⁸ + 1,
/// `M`, the relevant balance or allowance, that plus one, or a uniform word. The relevant value comes from the
/// model as the history runs, so amounts meet balances and allowances on both sides. The stream is part of
/// the test's identity: changing it changes the recorded vectors.
pub fn history(seed: u64, holder: Address, supply: &BigUint, accounts: &[Address], len: usize) -> Vec<Step> {
    let (mut token, _) = Token::deploy(holder, supply.clone()).expect("a nonzero holder and a supply within M");
    let callers: Vec<Address> = accounts.iter().copied().filter(|a| *a != Address::ZERO).collect();
    assert!(!callers.is_empty(), "a history needs a nonzero account");
    let mut g = SplitMix64(seed);
    let mut steps = vec![];
    for _ in 0..len {
        let caller = pick(&mut g, &callers);
        let (x, y) = (pick(&mut g, accounts), pick(&mut g, accounts));
        let method = g.next() % 3;
        let relevant = match method {
            0 => token.balance_of(caller),
            1 => token.allowance(caller, x),
            // Only a delegated transfer draws again, for the spender's allowance or the source's balance.
            _ => {
                if g.next().is_multiple_of(2) {
                    token.allowance(x, caller)
                } else {
                    token.balance_of(x)
                }
            }
        };
        let value = amount(&mut g, relevant);
        let call = match method {
            0 => Call::Transfer { to: x, value },
            1 => Call::Approve { spender: x, value },
            _ => Call::TransferFrom { from: x, to: y, value },
        };
        // A call that fails stays in the history: the runtime must revert it too.
        token.apply(caller, &call);
        steps.push(Step { caller, call });
    }
    steps
}

/// One of `from`, uniformly, from one draw of `g`. The managed token's history shares it.
pub(crate) fn pick(g: &mut SplitMix64, from: &[Address]) -> Address {
    from[(g.next() % from.len() as u64) as usize]
}

/// An amount from one draw of `g`, a second for a uniform word: 0, 1, 2¹²⁸ − 1, 2¹²⁸, 2¹²⁸ + 1, `M`,
/// `relevant`, `relevant + 1` capped at `M`, or a uniform word, each equally likely. The managed token's
/// history shares it.
pub(crate) fn amount(g: &mut SplitMix64, relevant: BigUint) -> BigUint {
    let w = || BigUint::from(1u8) << 128u32;
    match g.next() % 9 {
        0 => BigUint::ZERO,
        1 => BigUint::from(1u8),
        2 => w() - 1u8,
        3 => w(),
        4 => w() + 1u8,
        5 => MAX.clone(),
        6 => relevant,
        7 => (relevant + 1u8).min(MAX.clone()),
        _ => g.word(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const A: Address = Address([0x11; 20]);
    const B: Address = Address([0x22; 20]);
    const S: Address = Address([0x33; 20]);

    fn n(v: u64) -> BigUint {
        BigUint::from(v)
    }

    #[test]
    fn deploy_rejects_a_zero_holder_and_a_supply_above_max() {
        assert!(Token::deploy(Address::ZERO, n(1)).is_none());
        assert!(Token::deploy(A, &*MAX + 1u8).is_none());
        let (t, e) = Token::deploy(A, MAX.clone()).unwrap();
        assert_eq!((t.balance_of(A), t.total_supply()), (MAX.clone(), MAX.clone()));
        assert_eq!(e, Event::Transfer { from: Address::ZERO, to: A, value: MAX.clone() });
    }

    #[test]
    fn a_failed_call_changes_nothing() {
        let (mut t, _) = Token::deploy(A, n(7)).unwrap();
        t.apply(A, &Call::Approve { spender: S, value: n(10) }).unwrap();
        let before = t.clone();
        for (caller, call) in [
            (A, Call::Transfer { to: B, value: n(8) }),
            (A, Call::Transfer { to: A, value: n(8) }),
            (S, Call::TransferFrom { from: A, to: B, value: n(8) }),
            (S, Call::TransferFrom { from: A, to: B, value: n(11) }),
            (A, Call::TransferFrom { from: A, to: B, value: n(1) }),
            (A, Call::Approve { spender: S, value: &*MAX + 1u8 }),
        ] {
            assert_eq!(t.apply(caller, &call), None, "{call:?}");
            assert_eq!(t, before, "{call:?} changed the ledger");
        }
    }

    #[test]
    fn credit_overflow_is_checked_although_a_fixed_supply_cannot_reach_it() {
        let balances = BTreeMap::from([(A, n(1)), (B, MAX.clone())]);
        let mut t = Token { supply: MAX.clone(), balances, allowances: BTreeMap::new() };
        assert_eq!(t.apply(A, &Call::Transfer { to: B, value: n(1) }), None);
    }
}
