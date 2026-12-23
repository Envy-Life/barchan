//! RFC 0033: the vault's independent model.
//!
//! A fee-free EIP-4626 vault over one asset token, over unbounded naturals: the asset's address, the assets the
//! vault counts, the share supply and each owner's shares. The rules are EIP-4626's own, applied directly to
//! `BigUint`: a conversion multiplies, divides and rounds down, against the caller, in both directions. The model
//! shares no code or strategy with the Rattle items, the plan or the generated Yul.
//!
//! It covers `deposit`, `redeem` by the share owner, `donate`, `asset`, `totalAssets`, `totalSupply`,
//! `balanceOf`, `convertToShares` and `convertToAssets`. An empty vault converts one for one. Any amount, sum or
//! conversion above `CAP = 2¹¹² − 1` reverts, a deposit worth no share reverts, and `donate` needs a share
//! outstanding.
//!
//! As with the pool, `Vault::plan` names the one token call and what the vault commits if it succeeds, and
//! `world::World` runs it. The contract pulls a deposit before it converts, which is not observable here: either
//! failure reverts the whole call.

use std::collections::BTreeMap;

use num_bigint::BigUint;

use crate::address::Address;
use crate::codegen::abi::{AbiType, keccak256};
use crate::layout;
use crate::oracle::pool::CAP;
use crate::oracle::token;
use crate::oracle::{ExpectedLog, selector, word};

const ASSET: &str = "asset()";
const TOTAL_ASSETS: &str = "totalAssets()";
const TOTAL_SUPPLY: &str = "totalSupply()";
const BALANCE_OF: &str = "balanceOf(address)";
const CONVERT_TO_SHARES: &str = "convertToShares(uint256)";
const CONVERT_TO_ASSETS: &str = "convertToAssets(uint256)";
/// The vault's ABI: EIP-4626's names for the methods it supports, and `donate`.
pub const SIGNATURES: [&str; 9] = [
    "deposit(uint256,address)",
    "redeem(uint256,address,address)",
    "donate(uint256)",
    ASSET,
    TOTAL_ASSETS,
    TOTAL_SUPPLY,
    BALANCE_OF,
    CONVERT_TO_SHARES,
    CONVERT_TO_ASSETS,
];
const DEPOSIT_EVENT: &str = "Deposit(address,address,uint256,uint256)";
const WITHDRAW_EVENT: &str = "Withdraw(address,address,address,uint256,uint256)";
const DONATE_EVENT: &str = "Donate(address,uint256)";

/// The amounts whose conversions are checked after every step, with `CAP + 1`, which must revert.
const SAMPLES: [u32; 6] = [0, 1, 2, 3, 4, 1000];

/// A vault call, as its caller sends it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Call {
    /// `deposit(assets, receiver)`.
    Deposit { assets: BigUint, receiver: Address },
    /// `redeem(shares, receiver, owner)`.
    Redeem { shares: BigUint, receiver: Address, owner: Address },
    /// `donate(assets)`.
    Donate { assets: BigUint },
}

/// What a vault call does if its token call succeeds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Plan {
    /// The call to the asset, made with the vault as the caller.
    pub call: token::Call,
    /// The vault's state afterwards.
    pub next: Vault,
    /// The log the vault emits after the asset's.
    pub log: ExpectedLog,
    /// The returned words.
    pub output: Vec<BigUint>,
    /// The fields the call writes.
    pub writes: Vec<Field>,
}

/// A vault field that a call writes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Field {
    TotalAssets,
    TotalSupply,
    /// The shares of this owner.
    Shares(Address),
}

/// The vault's whole state. Only nonzero share balances are stored, so equal vaults compare equal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Vault {
    asset: Address,
    managed: BigUint,
    supply: BigUint,
    shares: BTreeMap<Address, BigUint>,
}

/// `⌊x·n / d⌋`, or `x` in an empty vault. `None` where an operand or the result is above `CAP`.
fn convert(x: &BigUint, n: &BigUint, d: &BigUint) -> Option<BigUint> {
    let y = if *d == BigUint::ZERO { x.clone() } else { x * n / d };
    (*x <= *CAP && y <= *CAP).then_some(y)
}

/// The log of `signature` with these indexed addresses and data words.
fn log(signature: &str, indexed: &[Address], data: &[&BigUint]) -> ExpectedLog {
    let mut topics = vec![keccak256(signature.as_bytes())];
    topics.extend(indexed.iter().map(Address::word));
    ExpectedLog { topics, data: data.iter().flat_map(|v| word(v).expect("an amount within CAP")).collect() }
}

impl Vault {
    /// An empty vault over `asset`. `None` for the zero address.
    pub fn deploy(asset: Address) -> Option<Vault> {
        let zero = BigUint::ZERO;
        (asset != Address::ZERO).then(|| Vault { asset, managed: zero.clone(), supply: zero, shares: BTreeMap::new() })
    }

    pub fn asset(&self) -> Address {
        self.asset
    }

    /// `totalAssets`: the assets deposited and donated and not yet redeemed.
    pub fn total_assets(&self) -> &BigUint {
        &self.managed
    }

    pub fn total_supply(&self) -> &BigUint {
        &self.supply
    }

    pub fn shares_of(&self, owner: Address) -> BigUint {
        self.shares.get(&owner).cloned().unwrap_or_default()
    }

    /// `convertToShares(assets)`, where it does not revert.
    pub fn to_shares(&self, assets: &BigUint) -> Option<BigUint> {
        convert(assets, &self.supply, &self.managed)
    }

    /// `convertToAssets(shares)`, where it does not revert.
    pub fn to_assets(&self, shares: &BigUint) -> Option<BigUint> {
        convert(shares, &self.managed, &self.supply)
    }

    fn set_shares(&mut self, owner: Address, value: BigUint) {
        if value == BigUint::ZERO {
            self.shares.remove(&owner);
        } else {
            self.shares.insert(owner, value);
        }
    }

    /// Plans `call` from the immediate `caller` with the vault at `this`, or `None` where the vault rejects it
    /// whatever the asset does. A planned call may still fail in the asset.
    pub fn plan(&self, this: Address, caller: Address, call: &Call) -> Option<Plan> {
        let mut next = self.clone();
        let pull = |assets: &BigUint| token::Call::TransferFrom { from: caller, to: this, value: assets.clone() };
        let all = |owner: Address| vec![Field::TotalAssets, Field::TotalSupply, Field::Shares(owner)];
        match call {
            Call::Deposit { assets, receiver } => {
                let shares = self.to_shares(assets)?;
                next.managed += assets;
                next.supply += &shares;
                if *receiver == Address::ZERO || shares == BigUint::ZERO || next.managed > *CAP || next.supply > *CAP {
                    return None;
                }
                next.set_shares(*receiver, self.shares_of(*receiver) + &shares);
                let log = log(DEPOSIT_EVENT, &[caller, *receiver], &[assets, &shares]);
                Some(Plan { call: pull(assets), next, log, output: vec![shares], writes: all(*receiver) })
            }
            Call::Redeem { shares, receiver, owner } => {
                let owned = self.shares_of(*owner);
                if *owner != caller || *shares > owned {
                    return None;
                }
                let assets = self.to_assets(shares)?;
                next.managed -= &assets;
                next.supply -= shares;
                next.set_shares(*owner, owned - shares);
                let log = log(WITHDRAW_EVENT, &[caller, *receiver, *owner], &[&assets, shares]);
                let call = token::Call::Transfer { to: *receiver, value: assets.clone() };
                Some(Plan { call, next, log, output: vec![assets], writes: all(*owner) })
            }
            Call::Donate { assets } => {
                next.managed += assets;
                if self.supply == BigUint::ZERO || next.managed > *CAP {
                    return None;
                }
                let log = log(DONATE_EVENT, &[caller], &[assets]);
                Some(Plan { call: pull(assets), next, log, output: vec![], writes: vec![Field::TotalAssets] })
            }
        }
    }

    /// `Err` unless the owners' shares sum to the share supply, which is at most the counted assets and zero
    /// exactly when they are, and the vault holds at least the counted assets: `held` is its asset balance.
    pub fn check(&self, held: &BigUint) -> Result<(), String> {
        let sum: BigUint = self.shares.values().sum();
        let (managed, supply) = (&self.managed, &self.supply);
        if sum != *supply {
            Err(format!("shares sum to {sum}, but totalSupply is {supply}"))
        } else if supply > managed || (*supply == BigUint::ZERO) != (*managed == BigUint::ZERO) {
            Err(format!("{supply} shares over {managed} assets"))
        } else if managed > held || *managed > *CAP {
            Err(format!("totalAssets is {managed}, but the vault holds {held}"))
        } else {
            Ok(())
        }
    }
}

/// The vault as a deployed contract, at the roots its `ORACLE` line states:
/// `vault asset <R> totalAssets <R> totalSupply <R> shares <R>`. `shares` maps an address to a `uint256`; every
/// other field is one word at its root.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VaultModel {
    pub asset_root: u64,
    pub total_assets_root: u64,
    pub total_supply_root: u64,
    pub shares_root: u64,
}

impl VaultModel {
    /// The constructor's argument kinds: `(address asset)`.
    pub fn constructor(&self) -> &'static [AbiType] {
        &[AbiType::Address]
    }

    pub fn shares_slot(&self, owner: &Address) -> [u8; 32] {
        layout::nested(self.shares_root, &[*owner])
    }

    /// The positions a creation writes: the asset's address.
    pub fn deploy_writes(&self) -> Vec<[u8; 32]> {
        vec![layout::root(self.asset_root)]
    }

    /// The position of `field`.
    pub fn slot(&self, field: Field) -> [u8; 32] {
        match field {
            Field::TotalAssets => layout::root(self.total_assets_root),
            Field::TotalSupply => layout::root(self.total_supply_root),
            Field::Shares(owner) => self.shares_slot(&owner),
        }
    }

    /// Every position to check after a step over `parties`: a label, the position and the expected word.
    pub fn positions(&self, v: &Vault, parties: &[(String, Address)]) -> Vec<(String, [u8; 32], BigUint)> {
        let mut out = vec![
            ("asset slot".to_owned(), layout::root(self.asset_root), BigUint::from_bytes_be(&v.asset.0)),
            ("totalAssets slot".to_owned(), layout::root(self.total_assets_root), v.managed.clone()),
            ("totalSupply slot".to_owned(), layout::root(self.total_supply_root), v.supply.clone()),
        ];
        out.extend(parties.iter().map(|(n, a)| (format!("shares of {n} slot"), self.shares_slot(a), v.shares_of(*a))));
        out
    }
}

/// Every view to check after a step over `parties`: a label, the calldata and the expected return data, or
/// `None` for an empty revert.
pub fn getters(v: &Vault, parties: &[(String, Address)]) -> Vec<(String, Vec<u8>, Option<Vec<u8>>)> {
    let w = |v: &BigUint| word(v).expect("a vault value within a word");
    let some = |v: &BigUint| Some(w(v).to_vec());
    let view = |signature: &str, args: &[[u8; 32]]| [selector(signature), args.concat()].concat();
    let mut out = vec![
        (ASSET.to_owned(), view(ASSET, &[]), Some(v.asset.word().to_vec())),
        (TOTAL_ASSETS.to_owned(), view(TOTAL_ASSETS, &[]), some(&v.managed)),
        (TOTAL_SUPPLY.to_owned(), view(TOTAL_SUPPLY, &[]), some(&v.supply)),
    ];
    for (n, a) in parties {
        out.push((format!("balanceOf({n})"), view(BALANCE_OF, &[a.word()]), some(&v.shares_of(*a))));
    }
    for x in SAMPLES.map(BigUint::from).into_iter().chain([&*CAP + 1u8]) {
        for (signature, y) in [(CONVERT_TO_SHARES, v.to_shares(&x)), (CONVERT_TO_ASSETS, v.to_assets(&x))] {
            out.push((format!("{signature} at {x}"), view(signature, &[w(&x)]), y.as_ref().and_then(some)));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const ASSET: Address = Address([0x0a; 20]);
    const V: Address = Address([0x0c; 20]);
    const A: Address = Address([0x11; 20]);
    const B: Address = Address([0x22; 20]);

    fn n(v: u64) -> BigUint {
        BigUint::from(v)
    }

    fn deposit(assets: BigUint) -> Call {
        Call::Deposit { assets, receiver: A }
    }

    /// Two shares over three assets.
    fn three_for_two() -> Vault {
        let v = Vault::deploy(ASSET).unwrap().plan(V, A, &deposit(n(2))).unwrap().next;
        v.plan(V, B, &Call::Donate { assets: n(1) }).unwrap().next
    }

    #[test]
    fn four_assets_buy_two_shares_at_three_for_two() {
        let v = three_for_two();
        assert_eq!((v.to_shares(&n(4)), v.to_assets(&n(2))), (Some(n(2)), Some(n(3))));
        let plan = v.plan(V, A, &deposit(n(4))).unwrap();
        assert_eq!(plan.output, [n(2)]);
        assert_eq!((plan.next.total_supply(), plan.next.total_assets()), (&n(4), &n(7)));
        assert!(v.plan(V, A, &deposit(n(1))).is_none(), "one asset is worth no share");
    }

    #[test]
    fn the_last_redemption_empties_the_vault() {
        let v = three_for_two();
        let redeem = |shares| Call::Redeem { shares: n(shares), receiver: B, owner: A };
        assert!(v.plan(V, A, &redeem(3)).is_none(), "more than owned");
        assert!(v.plan(V, B, &redeem(1)).is_none(), "not the owner");
        assert_eq!(v.plan(V, A, &redeem(1)).unwrap().output, [n(1)], "⌊3/2⌋");
        let plan = v.plan(V, A, &redeem(2)).unwrap();
        assert_eq!(plan.output, [n(3)]);
        assert_eq!(plan.next, Vault::deploy(ASSET).unwrap());
        assert!(plan.next.plan(V, B, &Call::Donate { assets: n(1) }).is_none(), "no shareholder");
        assert_eq!(plan.next.to_shares(&n(5)), Some(n(5)), "one for one again");
        assert!(Vault::deploy(Address::ZERO).is_none());
    }

    #[test]
    fn the_caps_hold() {
        let v = Vault::deploy(ASSET).unwrap();
        assert!(v.plan(V, A, &deposit(&*CAP + 1u8)).is_none());
        let full = v.plan(V, A, &deposit(CAP.clone())).unwrap().next;
        full.check(&CAP).unwrap();
        assert!(full.check(&(&*CAP - 1u8)).is_err(), "a vault that holds less than it counts");
        assert!(full.plan(V, A, &deposit(n(1))).is_none());
        assert!(full.plan(V, A, &Call::Donate { assets: n(1) }).is_none());
    }
}
