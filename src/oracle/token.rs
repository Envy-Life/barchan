//! RFC 0007: the token's independent model.
//!
//! A fixed-supply ERC-20 ledger over unbounded naturals. It applies the RFC's policy directly and shares no
//! code or strategy with the plan, the generated Yul, the Rattle source or A's 256-bit limbs: amounts are
//! `BigUint`, and each result is checked against `M = 2²⁵⁶ − 1` once, after exact arithmetic.
//!
//! A call either succeeds with exactly one event or fails. A failure changes nothing, which is the model of
//! an empty revert with full rollback. Absent balances and allowances are zero, and a zero value is never
//! stored, so two models are equal exactly when every getter agrees.

use std::collections::BTreeMap;
use std::sync::LazyLock;

use anyhow::{Result, bail};
use num_bigint::BigUint;

use crate::address::Address;
use crate::codegen::abi::keccak256;
use crate::layout;
use crate::oracle::Stateful;
use crate::oracle::ledger::{Effect, ExpectedLog, selector, word};
use crate::scenarios::Action;
use crate::vectors::SplitMix64;

/// The token's ABI, as RFC 0007 fixes it.
const SIGNATURES: [&str; 6] = [
    "totalSupply()",
    "balanceOf(address)",
    "allowance(address,address)",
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
    balances: BTreeMap<[u8; 20], BigUint>,
    allowances: BTreeMap<([u8; 20], [u8; 20]), BigUint>,
}

impl Token {
    /// Issues `supply` to `holder` and logs the issuance as a transfer from the zero address. `None` for a
    /// zero holder or a supply above `M`.
    pub fn deploy(holder: Address, supply: BigUint) -> Option<(Token, Event)> {
        if holder == Address::ZERO || supply > *MAX {
            return None;
        }
        let mut token = Token { supply: supply.clone(), balances: BTreeMap::new(), allowances: BTreeMap::new() };
        token.set_balance(holder, supply.clone());
        Some((token, Event::Transfer { from: Address::ZERO, to: holder, value: supply }))
    }

    pub fn total_supply(&self) -> BigUint {
        self.supply.clone()
    }

    pub fn balance_of(&self, account: Address) -> BigUint {
        self.balances.get(&account.0).cloned().unwrap_or_default()
    }

    pub fn allowance(&self, owner: Address, spender: Address) -> BigUint {
        self.allowances.get(&(owner.0, spender.0)).cloned().unwrap_or_default()
    }

    /// Every nonzero balance, by account.
    pub fn balances(&self) -> impl Iterator<Item = (Address, &BigUint)> {
        self.balances.iter().map(|(a, v)| (Address(*a), v))
    }

    /// Every nonzero allowance, by owner and spender.
    pub fn allowances(&self) -> impl Iterator<Item = (Address, Address, &BigUint)> {
        self.allowances.iter().map(|((o, s), v)| (Address(*o), Address(*s), v))
    }

    /// Applies `call` from the immediate `caller`. `Some(event)` on success, which also returns `true`;
    /// `None` on failure, with the ledger unchanged.
    pub fn apply(&mut self, caller: Address, call: &Call) -> Option<Event> {
        if call_value_too_large(call) {
            return None;
        }
        match call {
            Call::Transfer { to, value } => self.move_balance(caller, *to, value),
            Call::Approve { spender, value } => {
                if caller == Address::ZERO || *spender == Address::ZERO {
                    return None;
                }
                self.set_allowance(caller, *spender, value.clone());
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
                self.set_allowance(*from, caller, allowed - value);
                Some(event)
            }
        }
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
            self.set_balance(from, available - value);
            self.set_balance(to, credited);
        }
        Some(Event::Transfer { from, to, value: value.clone() })
    }

    fn set_balance(&mut self, account: Address, value: BigUint) {
        if value == BigUint::ZERO {
            self.balances.remove(&account.0);
        } else {
            self.balances.insert(account.0, value);
        }
    }

    fn set_allowance(&mut self, owner: Address, spender: Address, value: BigUint) {
        if value == BigUint::ZERO {
            self.allowances.remove(&(owner.0, spender.0));
        } else {
            self.allowances.insert((owner.0, spender.0), value);
        }
    }
}

/// A `uint256` argument above `M` cannot be encoded, so no caller can send it.
fn call_value_too_large(call: &Call) -> bool {
    let (Call::Transfer { value, .. } | Call::Approve { value, .. } | Call::TransferFrom { value, .. }) = call;
    *value > *MAX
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
    fn writes(&self, caller: Address, call: &Call) -> Vec<[u8; 32]> {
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

fn log(event: &Event) -> ExpectedLog {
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

    /// Creation takes `(address holder, uint256 supply)` and fails on any value, other argument lengths, a
    /// holder word with high bits set or the zero holder.
    fn deploy(&self, args: &[u8], value: u64) -> Option<(Token, Effect)> {
        if value != 0 || args.len() != 64 || args[..12].iter().any(|b| *b != 0) {
            return None;
        }
        let holder = Address(args[12..32].try_into().expect("20 bytes"));
        let (token, event) = Token::deploy(holder, BigUint::from_bytes_be(&args[32..64]))?;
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
            other => bail!("the token model has no {other:?}"),
        };
        if value != 0 {
            return Ok(None);
        }
        let Some(event) = t.apply(*sender, &call) else { return Ok(None) };
        let one = word(&BigUint::from(1u8)).expect("a word").to_vec();
        Ok(Some(Effect { logs: vec![log(&event)], writes: self.writes(*sender, &call), output: one }))
    }

    fn getters(&self, t: &Token, accounts: &[(String, Address)]) -> Vec<(String, Vec<u8>, BigUint)> {
        let mut out = vec![("totalSupply()".to_owned(), selector(SIGNATURES[0]), t.total_supply())];
        for (n, a) in accounts {
            let data = [selector(SIGNATURES[1]), a.word().to_vec()].concat();
            out.push((format!("balanceOf({n})"), data, t.balance_of(*a)));
        }
        for (n, o) in accounts {
            for (m, s) in accounts {
                let data = [selector(SIGNATURES[2]), o.word().to_vec(), s.word().to_vec()].concat();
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
    let pick = |g: &mut SplitMix64, from: &[Address]| from[(g.next() % from.len() as u64) as usize];
    let w = BigUint::from(1u8) << 128u32;
    let fixed = [BigUint::ZERO, BigUint::from(1u8), &w - 1u8, w.clone(), &w + 1u8, MAX.clone()];
    let mut steps = vec![];
    for _ in 0..len {
        let caller = pick(&mut g, &callers);
        let (x, y) = (pick(&mut g, accounts), pick(&mut g, accounts));
        let method = g.next() % 3;
        let relevant = match method {
            0 => token.balance_of(caller),
            1 => token.allowance(caller, x),
            _ if g.next().is_multiple_of(2) => token.allowance(x, caller),
            _ => token.balance_of(x),
        };
        let r = g.next();
        let value = match r % 9 {
            i @ 0..=5 => fixed[i as usize].clone(),
            6 => relevant,
            7 => (relevant + 1u8).min(MAX.clone()),
            _ => g.word(),
        };
        let call = match method {
            0 => Call::Transfer { to: x, value },
            1 => Call::Approve { spender: x, value },
            _ => Call::TransferFrom { from: x, to: y, value },
        };
        token.apply(caller, &call);
        steps.push(Step { caller, call });
    }
    steps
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
        let mut t = Token { supply: MAX.clone(), balances: BTreeMap::new(), allowances: BTreeMap::new() };
        t.set_balance(A, n(1));
        t.set_balance(B, MAX.clone());
        assert_eq!(t.apply(A, &Call::Transfer { to: B, value: n(1) }), None);
    }
}
