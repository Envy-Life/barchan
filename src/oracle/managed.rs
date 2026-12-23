//! RFC 0017: the managed token's independent model.
//!
//! The ERC-20 ledger of RFC 0007 (`token::Token`) with an owner fixed at deployment, a set of minters, and
//! two calls that change the supply. Only the owner grants or revokes minting, a minter mints to a nonzero
//! account, and any holder burns from its own balance. Every rule uses the immediate caller. Amounts are
//! `BigUint`, checked against `M = 2²⁵⁶ − 1` once after exact arithmetic, so the model shares no code or
//! strategy with the plan, the generated Yul or the limb arithmetic of the Rattle items.
//!
//! A call either succeeds or fails, and a failure changes nothing. Granting and revoking each log one
//! `MinterSet(account, allowed)`, minting a `Transfer` from the zero address and burning a `Transfer` to it.
//! The owner is not a minter unless it grants itself.

use std::collections::BTreeSet;

use anyhow::{Result, bail};
use num_bigint::BigUint;

use crate::address::Address;
use crate::codegen::abi::{AbiType, keccak256};
use crate::layout;
use crate::oracle::token::{self, Event, MAX, Token, TokenModel, amount, pick};
use crate::oracle::{Effect, ExpectedLog, Stateful, constructor_words, selector, word};
use crate::scenarios::Action;
use crate::vectors::SplitMix64;

const OWNER: &str = "owner()";
const IS_MINTER: &str = "isMinter(address)";
/// The managed token's ABI, as this model fixes it: RFC 0007's six functions, which a test checks against the
/// token's model, and RFC 0017's six.
const SIGNATURES: [&str; 12] = [
    "totalSupply()",
    "balanceOf(address)",
    "allowance(address,address)",
    "transfer(address,uint256)",
    "approve(address,uint256)",
    "transferFrom(address,address,uint256)",
    OWNER,
    IS_MINTER,
    "grantMinter(address)",
    "revokeMinter(address)",
    "mint(address,uint256)",
    "burn(uint256)",
];
const MINTER_SET_EVENT: &str = "MinterSet(address,bool)";

/// A call that only the managed token has, as its caller sends it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Call {
    /// `grantMinter(account)`: the owner lets `account` mint.
    Grant { account: Address },
    /// `revokeMinter(account)`: the owner stops `account` minting.
    Revoke { account: Address },
    /// `mint(to, value)`: a minter issues `value` to `to`.
    Mint { to: Address, value: BigUint },
    /// `burn(value)`: the caller retires `value` of its own balance.
    Burn { value: BigUint },
    /// One of RFC 0007's calls, with the token's own rules.
    Erc20(token::Call),
}

/// An event of the managed token: the ledger's, or a change of permission.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ManagedEvent {
    /// A `Transfer` or `Approval` of the ledger, including a mint's and a burn's.
    Ledger(Event),
    /// `MinterSet(account, allowed)`, from a grant (`true`) or a revoke (`false`).
    MinterSet { account: Address, allowed: bool },
}

/// The managed token's whole state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Managed {
    ledger: Token,
    owner: Address,
    minters: BTreeSet<Address>,
}

impl Managed {
    /// Issues `supply` to `holder` under `owner`, logging the issuance as a transfer from the zero address.
    /// `None` for a zero owner or holder, or a supply above `M`.
    pub fn deploy(owner: Address, holder: Address, supply: BigUint) -> Option<(Managed, Event)> {
        if owner == Address::ZERO {
            return None;
        }
        let (ledger, event) = Token::deploy(holder, supply)?;
        Some((Managed { ledger, owner, minters: BTreeSet::new() }, event))
    }

    /// The account that grants and revokes minting, fixed at deployment.
    pub fn owner(&self) -> Address {
        self.owner
    }

    /// Whether `account` may mint.
    pub fn is_minter(&self, account: Address) -> bool {
        self.minters.contains(&account)
    }

    /// The ERC-20 ledger: supply, balances and allowances.
    pub fn ledger(&self) -> &Token {
        &self.ledger
    }

    /// Applies `call` from the immediate `caller`. `Some(event)` on success, `None` on failure with the
    /// state unchanged.
    pub fn apply(&mut self, caller: Address, call: &Call) -> Option<ManagedEvent> {
        match call {
            Call::Grant { account } => self.set_minter(caller, *account, true),
            Call::Revoke { account } => self.set_minter(caller, *account, false),
            // A `uint256` argument above `M` cannot be encoded, so no caller can send it.
            Call::Mint { value, .. } | Call::Burn { value } if *value > *MAX => None,
            Call::Mint { to, value } => {
                if !self.is_minter(caller) {
                    return None;
                }
                self.ledger.mint(*to, value).map(ManagedEvent::Ledger)
            }
            Call::Burn { value } => self.ledger.burn(caller, value).map(ManagedEvent::Ledger),
            Call::Erc20(c) => self.ledger.apply(caller, c).map(ManagedEvent::Ledger),
        }
    }

    /// Lets `account` mint or stops it, if `caller` is the owner. Logs the flag even when it does not change.
    fn set_minter(&mut self, caller: Address, account: Address, allowed: bool) -> Option<ManagedEvent> {
        if caller != self.owner {
            return None;
        }
        if allowed {
            self.minters.insert(account);
        } else {
            self.minters.remove(&account);
        }
        Some(ManagedEvent::MinterSet { account, allowed })
    }

    /// `Err` unless the balances sum to the supply.
    pub fn check_supply(&self) -> Result<(), String> {
        let sum: BigUint = self.ledger.balances().map(|(_, v)| v).sum();
        let supply = self.ledger.total_supply();
        if sum == supply { Ok(()) } else { Err(format!("balances sum to {sum}, but the supply is {supply}")) }
    }
}

/// The managed token as a deployed contract, at the roots its `ORACLE` line states:
/// `managed owner <R> minters <R> supply <R> balances <R> allowances <R>`. `minters` maps an address to a
/// `bool`; the ERC-20 fields are laid out as the token's.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ManagedModel {
    /// The slot that holds the owner's address.
    pub owner_root: u64,
    /// The root of the mapping from address to its minting flag.
    pub minters_root: u64,
    /// The ERC-20 ledger's roots.
    pub token: TokenModel,
}

impl ManagedModel {
    /// The owner's slot.
    pub fn owner_slot(&self) -> [u8; 32] {
        layout::root(self.owner_root)
    }

    /// The slot of `a`'s minting flag.
    pub fn minter_slot(&self, a: &Address) -> [u8; 32] {
        layout::nested(self.minters_root, &[*a])
    }
}

fn log(event: &ManagedEvent) -> ExpectedLog {
    match event {
        ManagedEvent::Ledger(e) => token::log(e),
        ManagedEvent::MinterSet { account, allowed } => ExpectedLog {
            topics: vec![keccak256(MINTER_SET_EVENT.as_bytes()), account.word()],
            data: word(&BigUint::from(u8::from(*allowed))).expect("a word").to_vec(),
        },
    }
}

impl Stateful for ManagedModel {
    type State = Managed;

    fn signatures(&self) -> &'static [&'static str] {
        &SIGNATURES
    }

    fn constructor(&self) -> &'static [AbiType] {
        &[AbiType::Address, AbiType::Address, AbiType::Uint256]
    }

    fn supply_is_sum_of_balances(&self) -> bool {
        true
    }

    /// Creation takes `(owner, holder, supply)` and fails on malformed arguments, value, or a zero owner or
    /// holder.
    fn deploy(&self, args: &[u8], value: u64) -> Option<(Managed, Effect)> {
        let ([owner, holder], supply) = constructor_words::<2>(args, value)?;
        let (state, event) = Managed::deploy(owner, holder, supply)?;
        let mut writes = vec![self.owner_slot(), self.token.supply_slot(), self.token.balance_slot(&holder)];
        writes.sort();
        Some((state, Effect { logs: vec![token::log(&event)], writes, output: vec![] }))
    }

    /// A successful grant or revoke writes the flag even when it does not change, and a mint or burn writes
    /// the supply and the balance even for zero.
    fn apply(&self, m: &mut Managed, sender: &Address, action: &Action, value: u64) -> Result<Option<Effect>> {
        let t = &self.token;
        let (call, mut writes) = match action {
            Action::Grant { account } => (Call::Grant { account: *account }, vec![self.minter_slot(account)]),
            Action::Revoke { account } => (Call::Revoke { account: *account }, vec![self.minter_slot(account)]),
            Action::Mint { to, amount } => {
                (Call::Mint { to: *to, value: amount.clone() }, vec![t.supply_slot(), t.balance_slot(to)])
            }
            Action::Burn { amount } => {
                (Call::Burn { value: amount.clone() }, vec![t.supply_slot(), t.balance_slot(sender)])
            }
            // The token's model states RFC 0007's calls: their value rule, event, writes and output.
            Action::Transfer { .. } | Action::Approve { .. } | Action::TransferFrom { .. } => {
                return t.apply(&mut m.ledger, sender, action, value);
            }
            Action::Deploy(_)
            | Action::Move { .. }
            | Action::Swap { .. }
            | Action::Seed { .. }
            | Action::AddLiquidity { .. }
            | Action::RemoveLiquidity { .. }
            | Action::Deposit { .. }
            | Action::Redeem { .. }
            | Action::Donate { .. } => bail!("the managed token model has no {action:?}"),
        };
        if value != 0 {
            return Ok(None);
        }
        let Some(event) = m.apply(*sender, &call) else { return Ok(None) };
        writes.sort();
        Ok(Some(Effect { logs: vec![log(&event)], writes, output: vec![] }))
    }

    fn getters(&self, m: &Managed, accounts: &[(String, Address)]) -> Vec<(String, Vec<u8>, BigUint)> {
        let mut out = self.token.getters(&m.ledger, accounts);
        out.push((OWNER.to_owned(), selector(OWNER), BigUint::from_bytes_be(&m.owner.0)));
        let is_minter = selector(IS_MINTER);
        for (n, a) in accounts {
            let mut data = Vec::with_capacity(36);
            data.extend_from_slice(&is_minter);
            data.extend_from_slice(&a.word());
            out.push((format!("isMinter({n})"), data, BigUint::from(u8::from(m.is_minter(*a)))));
        }
        out
    }

    fn positions(&self, m: &Managed, accounts: &[(String, Address)]) -> Vec<(String, [u8; 32], BigUint)> {
        let mut out = self.token.positions(&m.ledger, accounts);
        out.push(("owner slot".to_owned(), self.owner_slot(), BigUint::from_bytes_be(&m.owner.0)));
        for (n, a) in accounts {
            out.push((
                format!("minter flag of {n} slot"),
                self.minter_slot(a),
                BigUint::from(u8::from(m.is_minter(*a))),
            ));
        }
        out
    }

    /// The balances sum to the supply, and every nonzero balance belongs to a named account, so the
    /// `balanceOf` getters the runner checks sum to `totalSupply` too.
    fn invariant(&self, m: &Managed, accounts: &[(String, Address)]) -> Result<(), String> {
        m.check_supply()?;
        let named: BigUint = accounts.iter().map(|(_, a)| m.ledger.balance_of(*a)).sum();
        if named != m.ledger.total_supply() {
            return Err(format!("the named accounts hold {named} of a supply of {}", m.ledger.total_supply()));
        }
        Ok(())
    }
}

/// One call of a history: its immediate caller and the call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Step {
    /// The immediate caller.
    pub caller: Address,
    /// What it calls.
    pub call: Call,
}

/// A reproducible history of `len` calls on a managed token that `owner` deployed with `supply` issued to
/// `holder`, drawn from SplitMix64 with `seed`.
///
/// Callers are the nonzero `accounts`, and address arguments are any of `accounts`, so the zero address
/// appears when listed. Each of the seven methods is equally likely, and a mint or a permission change comes
/// from the owner or a current minter half the time, so both outcomes stay reachable. Each amount is one of
/// 0, 1, 2¹²⁸ − 1, 2¹²⁸, 2¹²⁸ + 1, `M`, the relevant balance, allowance or headroom below `M`, that plus
/// one, or a uniform word, drawn as the token's history draws it. The stream is part of the test's identity:
/// changing it changes the recorded scenarios.
pub fn history(
    seed: u64,
    owner: Address,
    holder: Address,
    supply: &BigUint,
    accounts: &[Address],
    len: usize,
) -> Vec<Step> {
    let (mut m, _) = Managed::deploy(owner, holder, supply.clone()).expect("a nonzero owner and holder");
    let callers: Vec<Address> = accounts.iter().copied().filter(|a| *a != Address::ZERO).collect();
    assert!(!callers.is_empty(), "a history needs a nonzero account");
    let mut g = SplitMix64(seed);
    let mut steps = vec![];
    for _ in 0..len {
        let method = g.next() % 7;
        let authorized = g.next().is_multiple_of(2);
        let caller = match method {
            3 | 4 if authorized => m.owner(),
            5 if authorized => {
                let minters: Vec<Address> = callers.iter().copied().filter(|a| m.is_minter(*a)).collect();
                if minters.is_empty() { pick(&mut g, &callers) } else { pick(&mut g, &minters) }
            }
            _ => pick(&mut g, &callers),
        };
        let (x, y) = (pick(&mut g, accounts), pick(&mut g, accounts));
        let ledger = m.ledger();
        let relevant = match method {
            0 | 6 => ledger.balance_of(caller),
            1 => ledger.allowance(caller, x),
            // Only a delegated transfer draws again, for the spender's allowance or the source's balance.
            2 => {
                if g.next().is_multiple_of(2) {
                    ledger.allowance(x, caller)
                } else {
                    ledger.balance_of(x)
                }
            }
            _ => &*MAX - ledger.total_supply(),
        };
        let value = amount(&mut g, relevant);
        let call = match method {
            0 => Call::Erc20(token::Call::Transfer { to: x, value }),
            1 => Call::Erc20(token::Call::Approve { spender: x, value }),
            2 => Call::Erc20(token::Call::TransferFrom { from: x, to: y, value }),
            3 => Call::Grant { account: x },
            4 => Call::Revoke { account: x },
            5 => Call::Mint { to: x, value },
            _ => Call::Burn { value },
        };
        // A call that fails stays in the history: the runtime must revert it too.
        m.apply(caller, &call);
        steps.push(Step { caller, call });
    }
    steps
}

#[cfg(test)]
mod tests {
    use super::*;

    const A: Address = Address([0x11; 20]);
    const B: Address = Address([0x22; 20]);

    fn n(v: u64) -> BigUint {
        BigUint::from(v)
    }

    #[test]
    fn only_the_owner_changes_permissions_and_only_minters_mint() {
        let (mut m, _) = Managed::deploy(A, A, n(7)).unwrap();
        let before = m.clone();
        assert_eq!(m.apply(B, &Call::Grant { account: B }), None);
        assert_eq!(m.apply(A, &Call::Mint { to: A, value: n(1) }), None, "the owner is not a minter");
        assert_eq!(m, before);
        assert_eq!(
            m.apply(A, &Call::Grant { account: B }),
            Some(ManagedEvent::MinterSet { account: B, allowed: true })
        );
        assert!(m.is_minter(B));
        assert_eq!(m.apply(B, &Call::Revoke { account: B }), None, "a minter cannot revoke");
        m.check_supply().unwrap();
    }

    #[test]
    fn the_first_six_signatures_are_the_tokens() {
        let token = TokenModel { supply_root: 0, balances_root: 1, allowances_root: 2 };
        assert_eq!(SIGNATURES[..6], *token.signatures());
    }

    #[test]
    fn deploy_rejects_a_zero_owner_or_holder() {
        assert!(Managed::deploy(Address::ZERO, A, n(7)).is_none());
        assert!(Managed::deploy(A, Address::ZERO, n(7)).is_none());
        assert!(Managed::deploy(A, A, &*MAX + 1u8).is_none());
        let (m, e) = Managed::deploy(B, A, n(7)).unwrap();
        assert_eq!((m.owner(), m.ledger().balance_of(A)), (B, n(7)));
        assert_eq!(e, Event::Transfer { from: Address::ZERO, to: A, value: n(7) });
    }
}
