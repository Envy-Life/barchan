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

use num_bigint::BigUint;

use crate::address::Address;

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
