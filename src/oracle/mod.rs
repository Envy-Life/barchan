//! An example's independent oracle, from its `ORACLE` file.
//!
//! It is deliberately separate from the translator's interpreter, so a mistake in one does not hide in both.
//! Each line names a function and its expected behavior where the value fits in the result type; elsewhere the
//! function is undefined and the contract must revert:
//!
//! ```text
//! <function> add <K>                 x + K
//! <function> piecewise <T> <A> <M>   x + A when x < T, otherwise (x - T) * M   (RFC 0004)
//! <endpoint> transfer                (s, d, a) ↦ (s − a, d + a) over 256-bit words   (RFC 0010, `words`)
//! <endpoint> transfer_swapped        the same with the results exchanged
//! <endpoint> covers                  (s, a) ↦ a ≤ s
//! <endpoint> spend                   (x, a) ↦ x − a, defined when a ≤ x   (RFC 0007)
//! <endpoint> mul                     (a, b) ↦ a × b, defined when a × b ≤ 2²⁵⁶ − 1   (RFC 0017)
//! <endpoint> div                     (a, d) ↦ ⌊a / d⌋ for a uint64 d, defined when d ≠ 0
//! <endpoint> select                  (k, a, b, d) ↦ a × b if k = 0, ⌊a / d⌋ if k = 1, else a
//! <endpoint> select_swapped          the same with k = 0 and k = 1 exchanged
//! <endpoint> divmod                  (a, b) ↦ (⌊a / b⌋, a mod b), defined when b ≠ 0   (RFC 0018)
//! <endpoint> divmod_swapped          the same with the results exchanged
//! <endpoint> pool_quote              (x, y, d) ↦ (997·d·y, 1000·x + 997·d) for amounts at most 2¹¹² − 1   (RFC 0018)
//! <endpoint> pool_swap               (x, y, d, minOut, q, r) ↦ (out, x + d, y − out), out = ⌊997·d·y / (1000·x + 997·d)⌋
//! <endpoint> pool_swap_feeless       the same with out = ⌊d·y / (x + d)⌋, a mutant
//! <endpoint> pool_seed               (a, b) ↦ a
//! <endpoint> pool_join_terms         (S, s, r) ↦ (s·r + S − 1, S)
//! <endpoint> pool_join               (S, o, s, rx, ry, maxX, maxY, qx, ex, qy, ey) ↦ (cx, cy, rx + cx, ry + cy, S + s, o + s)
//! <endpoint> pool_exit_terms         (S, s, r) ↦ (s·r, S)
//! <endpoint> pool_exit               (S, o, s, rx, ry, minX, minY, qx, ex, qy, ey) ↦ (px, py, rx − px, ry − py, S − s, o − s)
//! ledger supply <R> balances <R>     RFC 0006's ledger, with its fields at these roots (`ledger`)
//! token supply <R> balances <R> allowances <R>   RFC 0007's token, likewise (`token`)
//! managed owner <R> minters <R> supply <R> balances <R> allowances <R>
//!                                    RFC 0017's managed token, likewise (`managed`)
//! pool tokenX <R> tokenY <R> reserveX <R> reserveY <R> totalShares <R> shares <R>
//!                                    RFC 0018's pool, likewise (`pool`)
//! vault asset <R> totalAssets <R> totalSupply <R> shares <R>
//!                                    RFC 0033's vault, likewise (`vault`)
//! double supply <R> balances <R> allowances <R> mode <R> nth <R> calls <R>
//!                                    RFC 0018's misbehaving token, likewise (`double`)
//! ```
//!
//! A pool, vault or double line describes one artifact set of a multi-contract `SCENARIOS` file, which
//! `world::World` runs together with the `token` sets it names.
//!
//! A word line names a contract plan's ABI endpoint rather than a MIR function, so the binding of words to
//! limbs and the result order are what the test observes.
//!
//! Evaluation uses widened `u128` arithmetic and checks the result against the result type's maximum once,
//! after choosing the branch, so it shares no code or strategy with the guards in the generated Yul.
//!
//! **What the oracle shares with the implementation.** Only vocabulary and hashing, each pinned by a check that
//! does not use it:
//!
//! - `AbiType`, `IntTy` and `mir::export::decimal` name types and read decimals; they decide no behavior.
//! - `codegen::abi::keccak256`, a call of `tiny-keccak`, derives both the selectors and event topics the oracle
//!   expects and those the dispatcher emits, so a wrong hash would agree with itself. The selectors and topics
//!   recorded with `cast` for RFC 0007 (`tests/fixtures/token/abi.json`, checked in `tests/token.rs`) and the
//!   Lean model's own Keccak (`verification/opcodes.sh` checks each event topic) pin it.
//! - `layout::nested` computes mapping slots. `tests/stateful.rs` checks it against the slots solc's own
//!   layout uses (`Layout.sol`). The Yul `map_slot` helper is separate code, which the Anvil runs compare with it.

use anyhow::{Result, anyhow, bail};

use crate::mir::export::decimal;

pub(crate) mod double;
pub(crate) mod ledger;
pub mod managed;
pub mod pool;
pub(crate) mod pool_math;
pub mod token;
pub mod vault;
pub(crate) mod words;
pub mod world;

pub(crate) use double::DoubleModel;
pub(crate) use ledger::LedgerModel;
pub use managed::ManagedModel;
pub(crate) use pool::PoolModel;
pub(crate) use token::TokenModel;
pub(crate) use vault::VaultModel;
pub(crate) use words::Words;

use num_bigint::BigUint;

use crate::address::Address;
use crate::codegen::abi::{AbiType, keccak256};
use crate::scenarios::Action;

/// One log the contract must emit, without the emitting address.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExpectedLog {
    /// Topic 0, the hash of the event's signature, then each indexed field.
    pub topics: Vec<[u8; 32]>,
    /// The fields that are not indexed, one word each.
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

/// The 4-byte selector of `signature`.
pub fn selector(signature: &str) -> Vec<u8> {
    keccak256(signature.as_bytes())[..4].to_vec()
}

/// The ABI word `true`, which a successful ERC-20 call returns.
pub fn true_word() -> Vec<u8> {
    word(&BigUint::from(1u8)).expect("a word").to_vec()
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

/// Decodes the `(address holder, uint256 supply)` arguments of a nonpayable constructor, or `None` where
/// creation must fail on them: any value, other than exactly two words, or a holder word with high bits set.
/// The ledger and the token share this constructor (RFC 0006 D3, RFC 0007).
pub fn constructor_args(args: &[u8], value: u64) -> Option<(Address, BigUint)> {
    let ([holder], supply) = constructor_words::<1>(args, value)?;
    Some((holder, supply))
}

/// Decodes `N` address words and then one `uint256` word, the arguments of a nonpayable constructor, or `None`
/// where creation must fail on them: any value, other than exactly `N + 1` words, or an address word with
/// high bits set.
pub fn constructor_words<const N: usize>(args: &[u8], value: u64) -> Option<([Address; N], BigUint)> {
    if value != 0 || args.len() != 32 * (N + 1) {
        return None;
    }
    let (heads, last) = args.split_at(32 * N);
    let mut addresses = [Address::ZERO; N];
    for (address, w) in addresses.iter_mut().zip(heads.chunks(32)) {
        if w[..12].iter().any(|b| *b != 0) {
            return None;
        }
        *address = Address(w[12..].try_into().expect("a 32-byte chunk"));
    }
    Some((addresses, BigUint::from_bytes_be(last)))
}

/// A stateful contract's independent model, which `evmtest::run_scenarios` drives on mined transactions
/// (RFC 0006, RFC 0007). It states the contract's ABI, events and storage layout itself and never reads a
/// plan, ABI or artifact.
pub trait Stateful {
    /// The abstract state after each step.
    type State: Clone;

    /// The function signatures the contract must expose.
    fn signatures(&self) -> &'static [&'static str];

    /// The kind of each constructor argument word, by position, as every `deploy` line must list them.
    fn constructor(&self) -> &'static [AbiType];

    /// Whether the contract's supply is the sum of its balances, so the runner also checks after each step
    /// that the runtime's `balanceOf` over the named accounts and transfer parties sums to its `totalSupply`.
    /// A model must state it: the ledger, the token and the managed token all keep it, the last although it
    /// mints and burns.
    fn supply_is_sum_of_balances(&self) -> bool;

    /// A deployment with `args` appended to the creation code and `value` sent, or `None` where creation
    /// must fail.
    fn deploy(&self, args: &[u8], value: u64) -> Option<(Self::State, Effect)>;

    /// Applies one call from `sender` with `value`. `Ok(None)` where it must revert, with `state`
    /// unchanged. An error for an action the model does not describe.
    fn apply(&self, state: &mut Self::State, sender: &Address, action: &Action, value: u64) -> Result<Option<Effect>>;

    /// Every getter to check after a step: a label, the calldata and the expected word.
    fn getters(&self, state: &Self::State, accounts: &[(String, Address)]) -> Vec<(String, Vec<u8>, BigUint)>;

    /// Every storage position to check after a step: a label, the position and the expected word.
    fn positions(&self, state: &Self::State, accounts: &[(String, Address)]) -> Vec<(String, [u8; 32], BigUint)>;

    /// A property every state the model reaches must have, checked after each step: `Err` describes the
    /// violation. Since the getters are checked against the same state, a property of the named accounts
    /// also holds of what the contract reports.
    fn invariant(&self, _state: &Self::State, _accounts: &[(String, Address)]) -> Result<(), String> {
        Ok(())
    }
}

/// One function's expected arithmetic.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Expected {
    /// `x + k`.
    Add { k: u128 },
    /// `x + a` below `t`, `(x - t) * m` from `t` on.
    Piecewise { t: u128, a: u128, m: u128 },
    /// A word endpoint's model (RFC 0010).
    Words(Words),
    /// RFC 0006's ledger model, under the name `ledger`.
    Ledger(LedgerModel),
    /// RFC 0007's token model, under the name `token`.
    Token(TokenModel),
    /// RFC 0017's managed token model, under the name `managed`.
    Managed(ManagedModel),
    /// RFC 0018's pool model, under the name `pool`.
    Pool(PoolModel),
    /// RFC 0033's vault model, under the name `vault`.
    Vault(VaultModel),
    /// RFC 0018's misbehaving token, under the name `double`.
    Double(DoubleModel),
}

impl Expected {
    /// The exact value on `x`, or `None` where it exceeds `max` (or a `u128`).
    fn eval(self, max: u128, x: u128) -> Option<u128> {
        let y = match self {
            Expected::Add { k } => x.checked_add(k)?,
            Expected::Piecewise { t, a, .. } if x < t => x.checked_add(a)?,
            Expected::Piecewise { t, m, .. } => (x - t).checked_mul(m)?,
            Expected::Words(_)
            | Expected::Ledger(_)
            | Expected::Token(_)
            | Expected::Managed(_)
            | Expected::Pool(_)
            | Expected::Vault(_)
            | Expected::Double(_) => return None,
        };
        (y <= max).then_some(y)
    }
}

/// Each named function's expected behavior.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Oracle {
    entries: Vec<(String, Expected)>,
}

impl Oracle {
    pub fn parse(text: &str) -> Result<Oracle> {
        let mut entries: Vec<(String, Expected)> = vec![];
        for (i, line) in text.lines().enumerate() {
            let bad = || {
                anyhow!(
                    "ORACLE line {}: expected `<function> add <K>`, `<function> piecewise <T> <A> <M>` or `<endpoint> transfer|transfer_swapped|covers|spend|mul|div|select|select_swapped|divmod|divmod_swapped|pool_quote|pool_swap|pool_swap_feeless|pool_seed|pool_join_terms|pool_join|pool_exit_terms|pool_exit` or `ledger supply <R> balances <R>` or `token supply <R> balances <R> allowances <R>` or `managed owner <R> minters <R> supply <R> balances <R> allowances <R>` or `pool tokenX <R> tokenY <R> reserveX <R> reserveY <R> totalShares <R> shares <R>` or `vault asset <R> totalAssets <R> totalSupply <R> shares <R>` or `double supply <R> balances <R> allowances <R> mode <R> nth <R> calls <R>`, found `{line}`",
                    i + 1
                )
            };
            let number = |s: &str| decimal::<u128>(s).map_err(|_| bad());
            let words: Vec<&str> = line.split(' ').collect();
            let (name, expected) = match words.as_slice() {
                [name, "add", k] => (*name, Expected::Add { k: number(k)? }),
                ["ledger", "supply", s, "balances", b] => {
                    let root = |r: &str| decimal::<u64>(r).map_err(|_| bad());
                    let (supply_root, balances_root) = (root(s)?, root(b)?);
                    if supply_root == balances_root {
                        bail!("ORACLE line {}: the ledger's roots must differ", i + 1);
                    }
                    ("ledger", Expected::Ledger(LedgerModel { supply_root, balances_root }))
                }
                ["token", "supply", s, "balances", b, "allowances", a] => {
                    let root = |r: &str| decimal::<u64>(r).map_err(|_| bad());
                    let (supply_root, balances_root, allowances_root) = (root(s)?, root(b)?, root(a)?);
                    if supply_root == balances_root
                        || supply_root == allowances_root
                        || balances_root == allowances_root
                    {
                        bail!("ORACLE line {}: the token's roots must differ", i + 1);
                    }
                    ("token", Expected::Token(TokenModel { supply_root, balances_root, allowances_root }))
                }
                ["managed", "owner", o, "minters", m, "supply", s, "balances", b, "allowances", a] => {
                    let root = |r: &str| decimal::<u64>(r).map_err(|_| bad());
                    let roots = [root(o)?, root(m)?, root(s)?, root(b)?, root(a)?];
                    if roots.iter().enumerate().any(|(i, r)| roots[..i].contains(r)) {
                        bail!("ORACLE line {}: the managed token's roots must differ", i + 1);
                    }
                    let [owner_root, minters_root, supply_root, balances_root, allowances_root] = roots;
                    let token = TokenModel { supply_root, balances_root, allowances_root };
                    ("managed", Expected::Managed(ManagedModel { owner_root, minters_root, token }))
                }
                ["pool", "tokenX", x, "tokenY", y, "reserveX", rx, "reserveY", ry, "totalShares", t, "shares", sh] => {
                    let root = |r: &str| decimal::<u64>(r).map_err(|_| bad());
                    let roots = [root(x)?, root(y)?, root(rx)?, root(ry)?, root(t)?, root(sh)?];
                    distinct(&roots, "the pool's", i)?;
                    let [token_x_root, token_y_root, reserve_x_root, reserve_y_root, total_shares_root, shares_root] =
                        roots;
                    let m = PoolModel {
                        token_x_root,
                        token_y_root,
                        reserve_x_root,
                        reserve_y_root,
                        total_shares_root,
                        shares_root,
                    };
                    ("pool", Expected::Pool(m))
                }
                ["vault", "asset", a, "totalAssets", ta, "totalSupply", ts, "shares", sh] => {
                    let root = |r: &str| decimal::<u64>(r).map_err(|_| bad());
                    let roots = [root(a)?, root(ta)?, root(ts)?, root(sh)?];
                    distinct(&roots, "the vault's", i)?;
                    let [asset_root, total_assets_root, total_supply_root, shares_root] = roots;
                    let m = VaultModel { asset_root, total_assets_root, total_supply_root, shares_root };
                    ("vault", Expected::Vault(m))
                }
                ["double", "supply", s, "balances", b, "allowances", a, "mode", m, "nth", n, "calls", c] => {
                    let root = |r: &str| decimal::<u64>(r).map_err(|_| bad());
                    let roots = [root(s)?, root(b)?, root(a)?, root(m)?, root(n)?, root(c)?];
                    distinct(&roots, "the double's", i)?;
                    let [supply_root, balances_root, allowances_root, mode_root, nth_root, calls_root] = roots;
                    let token = TokenModel { supply_root, balances_root, allowances_root };
                    ("double", Expected::Double(DoubleModel { token, mode_root, nth_root, calls_root }))
                }
                [name, keyword] if Words::parse(keyword).is_some() => {
                    (*name, Expected::Words(Words::parse(keyword).expect("matched")))
                }
                [name, "piecewise", t, a, m] => {
                    let (t, a, m) = (number(t)?, number(a)?, number(m)?);
                    if t == 0 || m == 0 {
                        bail!("ORACLE line {}: piecewise needs T > 0 and M > 0", i + 1);
                    }
                    (*name, Expected::Piecewise { t, a, m })
                }
                _ => return Err(bad()),
            };
            if entries.iter().any(|(n, _)| n == name) {
                bail!("ORACLE line {}: `{name}` is listed twice", i + 1);
            }
            entries.push((name.to_owned(), expected));
        }
        if entries.is_empty() {
            bail!("ORACLE lists no functions");
        }
        Ok(Oracle { entries })
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.entries.iter().map(|(n, _)| n.as_str())
    }

    /// The expected arithmetic of `function`, if listed.
    pub fn expected(&self, function: &str) -> Option<Expected> {
        self.entries.iter().find(|(n, _)| n == function).map(|(_, e)| *e)
    }

    /// What `function(x)` returns for a result type whose largest value is `max`, or `None` where it is
    /// undefined. `None` also for a function the oracle doesn't list.
    pub fn eval(&self, function: &str, max: u128, x: u128) -> Option<u128> {
        self.expected(function)?.eval(max, x)
    }

    /// The word model of `endpoint`, if listed as one.
    pub fn words(&self, endpoint: &str) -> Option<Words> {
        match self.expected(endpoint)? {
            Expected::Words(w) => Some(w),
            _ => None,
        }
    }

    /// RFC 0006's ledger model, if the oracle selects it.
    pub fn ledger(&self) -> Option<LedgerModel> {
        match self.expected("ledger")? {
            Expected::Ledger(m) => Some(m),
            _ => None,
        }
    }

    /// RFC 0007's token model, if the oracle selects it.
    pub fn token(&self) -> Option<TokenModel> {
        match self.expected("token")? {
            Expected::Token(m) => Some(m),
            _ => None,
        }
    }

    /// RFC 0017's managed token model, if the oracle selects it.
    pub fn managed(&self) -> Option<ManagedModel> {
        match self.expected("managed")? {
            Expected::Managed(m) => Some(m),
            _ => None,
        }
    }

    /// RFC 0018's pool model, if the oracle selects it.
    pub fn pool(&self) -> Option<PoolModel> {
        match self.expected("pool")? {
            Expected::Pool(m) => Some(m),
            _ => None,
        }
    }

    /// RFC 0033's vault model, if the oracle selects it.
    pub fn vault(&self) -> Option<VaultModel> {
        match self.expected("vault")? {
            Expected::Vault(m) => Some(m),
            _ => None,
        }
    }

    /// RFC 0018's misbehaving token, if the oracle selects it.
    pub fn double(&self) -> Option<DoubleModel> {
        match self.expected("double")? {
            Expected::Double(m) => Some(m),
            _ => None,
        }
    }

    pub fn lists(&self, function: &str) -> bool {
        self.expected(function).is_some()
    }
}

/// Fails, naming `ORACLE` line `i + 1` and `whose` roots, unless every root differs.
fn distinct(roots: &[u64], whose: &str, i: usize) -> Result<()> {
    if roots.iter().enumerate().any(|(k, r)| roots[..k].contains(r)) {
        bail!("ORACLE line {}: {whose} roots must differ", i + 1);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn piecewise_matches_the_rfc_table() {
        let o = Oracle::parse("quote piecewise 10 1 3\n").unwrap();
        let q = |x| o.eval("quote", 65535, x);
        for (x, want) in [(0, Some(1)), (9, Some(10)), (10, Some(0)), (11, Some(3)), (100, Some(270))] {
            assert_eq!(q(x), want, "quote({x})");
        }
        assert_eq!(q(21855), Some(65535));
        assert_eq!(q(21856), None);
        assert_eq!(q(65535), None);
        let alt = Oracle::parse("quote piecewise 4 2 2\n").unwrap();
        let q = |x| alt.eval("quote", 65535, x);
        assert_eq!((q(3), q(4), q(32771), q(32772)), (Some(5), Some(0), Some(65534), None));
    }

    #[test]
    fn the_managed_line_names_five_distinct_roots() {
        let o = Oracle::parse("managed owner 3 minters 4 supply 0 balances 1 allowances 2\n").unwrap();
        let m = o.managed().unwrap();
        assert_eq!((m.owner_root, m.minters_root, m.token.supply_root, m.token.allowances_root), (3, 4, 0, 2));
        assert_eq!((o.token(), o.ledger()), (None, None));
        for bad in [
            "managed owner 3 minters 3 supply 0 balances 1 allowances 2",
            "managed owner 3 minters 4 supply 0 balances 1 allowances 0",
            "managed owner 3 minters 4 supply 0 balances 1",
        ] {
            assert!(Oracle::parse(bad).is_err(), "`{bad}` was accepted");
        }
    }

    #[test]
    fn the_pool_and_double_lines_name_six_distinct_roots() {
        let o = Oracle::parse("pool tokenX 0 tokenY 1 reserveX 2 reserveY 3 totalShares 4 shares 5\n").unwrap();
        assert_eq!(o.pool().unwrap().roots(), [0, 1, 2, 3, 4, 5]);
        assert_eq!((o.token(), o.double()), (None, None));
        let d = Oracle::parse("double supply 0 balances 1 allowances 2 mode 3 nth 4 calls 5").unwrap().double();
        assert_eq!(d.map(|d| (d.token.allowances_root, d.calls_root)), Some((2, 5)));
        for bad in [
            "pool tokenX 0 tokenY 0 reserveX 2 reserveY 3 totalShares 4 shares 5",
            "pool tokenX 0 tokenY 1 reserveX 2 reserveY 3 totalShares 4",
            "double supply 0 balances 1 allowances 2 mode 3 nth 4 calls 4",
        ] {
            assert!(Oracle::parse(bad).is_err(), "`{bad}` was accepted");
        }
    }

    #[test]
    fn the_vault_line_names_four_distinct_roots() {
        let o = Oracle::parse("vault asset 0 totalAssets 1 totalSupply 2 shares 3\n").unwrap();
        assert_eq!(o.vault().map(|v| (v.asset_root, v.shares_root)), Some((0, 3)));
        assert_eq!(o.pool(), None);
        for bad in ["vault asset 0 totalAssets 1 totalSupply 1 shares 3", "vault asset 0 totalAssets 1 totalSupply 2"] {
            assert!(Oracle::parse(bad).is_err(), "`{bad}` was accepted");
        }
    }

    #[test]
    fn constructor_words_reject_value_length_and_dirty_addresses() {
        let a = Address([0x11; 20]);
        let args = [a.word(), Address([0x22; 20]).word(), word(&BigUint::from(7u8)).unwrap()].concat();
        let ([x, y], supply) = constructor_words::<2>(&args, 0).unwrap();
        assert_eq!((x, y.0[0], supply), (a, 0x22, BigUint::from(7u8)));
        assert!(constructor_words::<2>(&args, 1).is_none());
        assert!(constructor_words::<2>(&args[..64], 0).is_none());
        assert!(constructor_words::<1>(&args, 0).is_none());
        let mut dirty = args.clone();
        dirty[32 + 11] = 1;
        assert!(constructor_words::<2>(&dirty, 0).is_none());
    }

    #[test]
    fn piecewise_rejects_degenerate_constants() {
        for bad in
            ["quote piecewise 0 1 3", "quote piecewise 10 1 0", "quote piecewise 10 1", "quote piecewise 1 2 3 4"]
        {
            assert!(Oracle::parse(bad).is_err(), "`{bad}` was accepted");
        }
    }
}
