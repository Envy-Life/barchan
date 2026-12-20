//! RFC 0006: the independent ledger model, selected by the `ORACLE` line
//! `ledger supply <root> balances <root>`.
//!
//! It states the ledger's observable contract from the RFC alone (D1 to D5) and never reads a plan, ABI or
//! artifact. Balances and supply are unbounded integers checked against `2²⁵⁶ − 1` where the contract would
//! overflow. Storage positions come from the roots on the `ORACLE` line and `layout::nested`, which tests
//! check against solc's own layout, so a plan that declares other roots disagrees with the model.

use std::collections::BTreeMap;

use num_bigint::BigUint;

use anyhow::{Result, bail};

use crate::address::Address;
use crate::codegen::abi::keccak256;
use crate::layout;
use crate::oracle::Stateful;
use crate::scenarios::Action;

/// The event signature the model expects (D1).
pub const EVENT: &str = "Moved(address,address,uint256)";

/// The roots the example declares, as its `ORACLE` states them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LedgerModel {
    /// The slot that holds the total supply.
    pub supply_root: u64,
    /// The root of the mapping from address to balance.
    pub balances_root: u64,
}

/// The ledger's abstract state.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Ledger {
    /// The total supply, fixed at deployment.
    pub supply: BigUint,
    balances: BTreeMap<Address, BigUint>,
}

impl Ledger {
    /// The balance of `a`; a missing key holds 0.
    pub fn balance(&self, a: &Address) -> BigUint {
        self.balances.get(a).cloned().unwrap_or_default()
    }
}

/// One log the contract must emit, without the emitting address.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExpectedLog {
    /// Topic 0, the hash of `EVENT`, then the sender and the destination.
    pub topics: Vec<[u8; 32]>,
    /// The amount, one word.
    pub data: Vec<u8>,
}

/// What a successful transaction must observably do.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Effect {
    /// The logs, in emission order.
    pub logs: Vec<ExpectedLog>,
    /// The storage positions it writes, sorted. A reverted transaction keeps none.
    pub writes: Vec<[u8; 32]>,
    /// The return data; creation returns the runtime, which the runner checks separately.
    pub output: Vec<u8>,
}

impl LedgerModel {
    /// The position of the total supply.
    pub fn supply_slot(&self) -> [u8; 32] {
        layout::root(self.supply_root)
    }

    /// The position of `a`'s balance.
    pub fn balance_slot(&self, a: &Address) -> [u8; 32] {
        layout::nested(self.balances_root, &[*a])
    }

    /// A deployment with `args` appended to the creation code and `value` sent, or `None` where creation must
    /// fail: any value, arguments other than exactly two words, a holder word with high bits set, or the
    /// zero holder (D3). Zero supply deploys.
    pub fn deploy(&self, args: &[u8], value: u64) -> Option<(Ledger, Effect)> {
        if value != 0 || args.len() != 64 || args[..12].iter().any(|b| *b != 0) {
            return None;
        }
        let holder = Address(args[12..32].try_into().expect("20 bytes"));
        if holder == Address::ZERO {
            return None;
        }
        let supply = BigUint::from_bytes_be(&args[32..64]);
        let mut writes = vec![self.supply_slot(), self.balance_slot(&holder)];
        writes.sort();
        let effect = Effect { logs: vec![moved(&Address::ZERO, &holder, &supply)], writes, output: vec![] };
        let ledger = Ledger { supply: supply.clone(), balances: BTreeMap::from([(holder, supply)]) };
        Some((ledger, effect))
    }

    /// `move(to, amount)` from `sender` with `value`, applied to `l`, or `None` with `l` unchanged where it must
    /// revert: any value, a zero sender or destination, an amount above the sender's balance, or a credit
    /// past `2²⁵⁶ − 1`. A self-move writes nothing and still logs (D4). Success returns one word holding 1 (D5).
    pub fn transfer(
        &self,
        l: &mut Ledger,
        sender: &Address,
        to: &Address,
        amount: &BigUint,
        value: u64,
    ) -> Option<Effect> {
        if value != 0 || *sender == Address::ZERO || *to == Address::ZERO {
            return None;
        }
        let from_balance = l.balance(sender);
        if *amount > from_balance {
            return None;
        }
        let mut writes = vec![];
        if sender != to {
            let credited = l.balance(to) + amount;
            word(&credited)?;
            l.balances.insert(*sender, from_balance - amount);
            l.balances.insert(*to, credited);
            writes = vec![self.balance_slot(sender), self.balance_slot(to)];
            writes.sort();
        }
        let one = word(&BigUint::from(1u8)).expect("a word");
        Some(Effect { logs: vec![moved(sender, to, amount)], writes, output: one.to_vec() })
    }
}

impl Stateful for LedgerModel {
    type State = Ledger;

    fn signatures(&self) -> &'static [&'static str] {
        &["move(address,uint256)", "totalSupply()", "balanceOf(address)"]
    }

    fn deploy(&self, args: &[u8], value: u64) -> Option<(Ledger, Effect)> {
        LedgerModel::deploy(self, args, value)
    }

    fn apply(&self, l: &mut Ledger, sender: &Address, action: &Action, value: u64) -> Result<Option<Effect>> {
        let Action::Move { to, amount } = action else { bail!("the ledger model has no {action:?}") };
        Ok(self.transfer(l, sender, to, amount, value))
    }

    fn getters(&self, l: &Ledger, accounts: &[(String, Address)]) -> Vec<(String, Vec<u8>, BigUint)> {
        let mut out = vec![("totalSupply()".to_owned(), selector("totalSupply()"), l.supply.clone())];
        for (n, a) in accounts {
            let data = [selector("balanceOf(address)"), a.word().to_vec()].concat();
            out.push((format!("balanceOf({n})"), data, l.balance(a)));
        }
        out
    }

    fn positions(&self, l: &Ledger, accounts: &[(String, Address)]) -> Vec<(String, [u8; 32], BigUint)> {
        let mut out = vec![("supply slot".to_owned(), self.supply_slot(), l.supply.clone())];
        for (n, a) in accounts {
            out.push((format!("balance of {n} slot"), self.balance_slot(a), l.balance(a)));
        }
        out
    }
}

/// The 4-byte selector of `signature`.
pub fn selector(signature: &str) -> Vec<u8> {
    keccak256(signature.as_bytes())[..4].to_vec()
}

/// The 32-byte big-endian word of `v`, or `None` above `2²⁵⁶ − 1`.
pub fn word(v: &BigUint) -> Option<[u8; 32]> {
    let bytes = v.to_bytes_be();
    if bytes.len() > 32 {
        return None;
    }
    let mut w = [0u8; 32];
    w[32 - bytes.len()..].copy_from_slice(&bytes);
    Some(w)
}

fn moved(from: &Address, to: &Address, amount: &BigUint) -> ExpectedLog {
    let topic0 = keccak256(EVENT.as_bytes());
    ExpectedLog { topics: vec![topic0, from.word(), to.word()], data: word(amount).expect("a word").to_vec() }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn account(b: u8) -> Address {
        Address([b; 20])
    }

    fn args(holder: &Address, supply: u64) -> Vec<u8> {
        [holder.word(), word(&supply.into()).unwrap()].concat()
    }

    /// The RFC sequence and the shared test case from wave-2.md.
    #[test]
    fn the_rfc_sequence() {
        let m = LedgerModel { supply_root: 0, balances_root: 1 };
        let (alice, bob) = (account(0xa1), account(0xb0));
        let (mut l, e) = m.deploy(&args(&alice, 10), 0).unwrap();
        assert_eq!((l.supply.clone(), l.balance(&alice), l.balance(&bob)), (10u8.into(), 10u8.into(), 0u8.into()));
        assert_eq!(e.logs[0].topics[1], [0; 32]);
        assert!(m.transfer(&mut l, &alice, &bob, &4u8.into(), 0).is_some());
        assert_eq!((l.balance(&alice), l.balance(&bob)), (6u8.into(), 4u8.into()));
        let before = l.clone();
        assert!(m.transfer(&mut l, &alice, &bob, &7u8.into(), 0).is_none());
        assert_eq!(l, before);
        let e = m.transfer(&mut l, &bob, &bob, &4u8.into(), 0).unwrap();
        assert_eq!((l.balance(&bob), e.writes.len(), e.logs.len()), (4u8.into(), 0, 1));
        assert!(m.transfer(&mut l, &bob, &bob, &5u8.into(), 0).is_none(), "a self-move still checks the balance");
    }

    #[test]
    fn deployment_rejects_bad_arguments() {
        let m = LedgerModel { supply_root: 0, balances_root: 1 };
        let good = args(&account(1), 7);
        assert!(m.deploy(&good, 0).is_some());
        assert!(m.deploy(&args(&Address::ZERO, 7), 0).is_none());
        assert!(m.deploy(&good, 1).is_none());
        assert!(m.deploy(&good[..63], 0).is_none());
        let mut dirty = good.clone();
        dirty[11] = 1;
        assert!(m.deploy(&dirty, 0).is_none());
        assert!(m.deploy(&args(&account(1), 0), 0).is_some(), "zero supply deploys");
    }

    #[test]
    fn credits_cannot_pass_the_largest_word() {
        let m = LedgerModel { supply_root: 0, balances_root: 1 };
        let max = (BigUint::from(1u8) << 256u32) - 1u8;
        let (mut l, _) = m.deploy(&[account(1).word(), word(&max).unwrap()].concat(), 0).unwrap();
        l.balances.insert(account(2), 1u8.into());
        assert!(m.transfer(&mut l, &account(1), &account(2), &max, 0).is_none());
        assert!(m.transfer(&mut l, &account(1), &account(2), &(max - 1u8), 0).is_some());
        assert!(m.transfer(&mut l, &account(1), &Address::ZERO, &0u8.into(), 0).is_none());
    }
}
