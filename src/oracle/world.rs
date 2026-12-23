//! RFC 0018: several deployed contracts that call one another, as one independent model.
//!
//! The world maps each deployed address to its kind, chosen by the artifact set's `ORACLE` line (`token`,
//! `double`, `pool` or `vault`), and to that kind's model state. A transaction runs as nested calls: a pool call
//! plans its token calls (`pool::Pool::plan`), runs each against the token's model with the pool as the immediate
//! caller, and commits only if every one returns exactly one `true` word. Anything that reverts, at any depth,
//! reverts the whole transaction, which is what the pool does with a failed token call, so a call either
//! returns a new world or none, and the old world is the rollback.
//!
//! An outcome lists every log with its emitter in emission order, the positions written per address and the
//! return data. A call to an address with no deployment in the world reverts, as the pool's check for code
//! makes it, and so does a call a contract does not implement or one that carries value.

use std::collections::BTreeMap;

use anyhow::{Result, bail};
use num_bigint::BigUint;

use crate::address::Address;
use crate::codegen::abi::AbiType;
use crate::oracle::double::{Double, DoubleModel};
use crate::oracle::pool::{self, Pool, PoolModel};
use crate::oracle::token::{self, Token, TokenModel};
use crate::oracle::vault::{self, Vault, VaultModel};
use crate::oracle::{ExpectedLog, Oracle, Stateful, constructor_args, true_word, word};
use crate::scenarios::Action;

/// What an artifact set's `ORACLE` line says it deploys.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// RFC 0007's token.
    Token(TokenModel),
    /// A misbehaving token (`double`).
    Double(DoubleModel),
    /// RFC 0018's pool.
    Pool(PoolModel),
    /// RFC 0033's vault.
    Vault(VaultModel),
}

impl Kind {
    /// The kind `oracle` selects, which must be exactly one of `token`, `double`, `pool` and `vault`.
    pub fn of(oracle: &Oracle) -> Result<Kind> {
        match (oracle.token(), oracle.double(), oracle.pool(), oracle.vault()) {
            (Some(m), None, None, None) => Ok(Kind::Token(m)),
            (None, Some(m), None, None) => Ok(Kind::Double(m)),
            (None, None, Some(m), None) => Ok(Kind::Pool(m)),
            (None, None, None, Some(m)) => Ok(Kind::Vault(m)),
            _ => {
                bail!("a deployed contract's ORACLE must select exactly one of `token`, `double`, `pool` and `vault`")
            }
        }
    }

    /// The kind of each constructor argument word, by position.
    pub fn constructor(&self) -> &'static [AbiType] {
        match self {
            Kind::Token(m) => m.constructor(),
            Kind::Double(m) => m.constructor(),
            Kind::Pool(m) => m.constructor(),
            Kind::Vault(m) => m.constructor(),
        }
    }

    /// The functions the contract must expose. A double exposes the token's.
    pub fn signatures(&self) -> &'static [&'static str] {
        match self {
            Kind::Token(m) => m.signatures(),
            Kind::Double(m) => m.token.signatures(),
            Kind::Pool(_) => &pool::SIGNATURES,
            Kind::Vault(_) => &vault::SIGNATURES,
        }
    }

    /// Whether the contract keeps an ERC-20 ledger, whose `balanceOf` must sum to its `totalSupply`.
    pub fn is_token(&self) -> bool {
        matches!(self, Kind::Token(_) | Kind::Double(_))
    }
}

/// A deployed contract's model state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum State {
    Token(Token),
    Double(Double),
    Pool(Pool),
    Vault(Vault),
}

/// What a successful transaction observably did.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Outcome {
    /// Every log with its emitter, in emission order.
    pub logs: Vec<(Address, ExpectedLog)>,
    /// The positions written at each address, sorted. An address that writes nothing is absent.
    pub writes: BTreeMap<Address, Vec<[u8; 32]>>,
    /// The top-level call's return data; empty for a creation, whose runtime the runner checks itself.
    pub output: Vec<u8>,
}

impl Outcome {
    /// Records the positions a call wrote. A call that wrote none leaves no entry, as in the trace.
    fn write(&mut self, at: Address, slots: impl IntoIterator<Item = [u8; 32]>) {
        let slots: Vec<_> = slots.into_iter().collect();
        if slots.is_empty() {
            return;
        }
        let w = self.writes.entry(at).or_default();
        w.extend(slots);
        w.sort();
    }
}

/// A message, decoded from a scenario's action.
enum Msg {
    Erc20(token::Call),
    Pool(pool::Call),
    Vault(vault::Call),
    /// A call that none of the world's kinds implements.
    Other,
}

impl Msg {
    fn of(action: &Action) -> Msg {
        match action.clone() {
            Action::Transfer { to, amount } => Msg::Erc20(token::Call::Transfer { to, value: amount }),
            Action::Approve { spender, amount } => Msg::Erc20(token::Call::Approve { spender, value: amount }),
            Action::TransferFrom { from, to, amount } => {
                Msg::Erc20(token::Call::TransferFrom { from, to, value: amount })
            }
            Action::Swap { x_for_y, amount_in, min_out } => Msg::Pool(pool::Call::Swap { x_for_y, amount_in, min_out }),
            Action::Seed { amount_x, amount_y } => Msg::Pool(pool::Call::Seed { amount_x, amount_y }),
            Action::AddLiquidity { shares, max_x, max_y } => Msg::Pool(pool::Call::Add { shares, max_x, max_y }),
            Action::RemoveLiquidity { shares, min_x, min_y } => Msg::Pool(pool::Call::Remove { shares, min_x, min_y }),
            Action::Deposit { assets, receiver } => Msg::Vault(vault::Call::Deposit { assets, receiver }),
            Action::Redeem { shares, receiver, owner } => Msg::Vault(vault::Call::Redeem { shares, receiver, owner }),
            Action::Donate { assets } => Msg::Vault(vault::Call::Donate { assets }),
            Action::Deploy(_)
            | Action::Move { .. }
            | Action::Grant { .. }
            | Action::Revoke { .. }
            | Action::Mint { .. }
            | Action::Burn { .. } => Msg::Other,
        }
    }
}

/// Every deployed contract and its state.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct World {
    contracts: BTreeMap<Address, (Kind, State)>,
}

impl World {
    /// The world after creating a contract of `kind` at `at` with `args` appended to its creation code and
    /// `value` sent, and the creation's outcome; `None` where creation must fail. Replaces nothing: `at` is a
    /// fresh address.
    pub fn deploy(&self, kind: Kind, at: Address, args: &[u8], value: u64) -> Option<(World, Outcome)> {
        let mut out = Outcome::default();
        let state = match kind {
            Kind::Token(m) => {
                let (holder, supply) = constructor_args(args, value)?;
                let (t, event) = Token::deploy(holder, supply)?;
                out.logs.push((at, token::log(&event)));
                out.write(at, [m.supply_slot(), m.balance_slot(&holder)]);
                State::Token(t)
            }
            Kind::Double(m) => {
                let (d, event) = m.create(args, value)?;
                let token::Event::Transfer { to: holder, .. } = event else { unreachable!("issuance is a transfer") };
                out.logs.push((at, token::log(&event)));
                out.write(at, m.deploy_writes(&holder));
                State::Double(d)
            }
            Kind::Pool(m) => {
                let [x, y] = address_words(args, value)?;
                let p = Pool::deploy(x, y)?;
                out.write(at, m.deploy_writes());
                State::Pool(p)
            }
            Kind::Vault(m) => {
                let [asset] = address_words(args, value)?;
                let v = Vault::deploy(asset)?;
                out.write(at, m.deploy_writes());
                State::Vault(v)
            }
        };
        let mut next = self.clone();
        next.contracts.insert(at, (kind, state));
        Some((next, out))
    }

    /// The world after `sender` sends `action` with `value` to `to`, and the transaction's outcome; `None`
    /// where the transaction reverts. An error for a creation, which `deploy` models.
    pub fn call(&self, to: Address, sender: Address, action: &Action, value: u64) -> Result<Option<(World, Outcome)>> {
        if let Action::Deploy(_) = action {
            bail!("a creation is not a call");
        }
        let mut next = self.clone();
        let mut out = Outcome::default();
        Ok(next.run(&mut out, to, sender, &Msg::of(action), value).map(|data| {
            out.output = data;
            (next, out)
        }))
    }

    /// Runs one message frame and returns its return data, or `None` where it reverts. A revert leaves `self`
    /// and `out` partly changed; the caller discards both.
    fn run(&mut self, out: &mut Outcome, to: Address, caller: Address, msg: &Msg, value: u64) -> Option<Vec<u8>> {
        // Every function of every kind is nonpayable.
        if value != 0 {
            return None;
        }
        let (kind, state) = self.contracts.get_mut(&to)?;
        let kind = *kind;
        match (kind, state, msg) {
            (Kind::Token(m), State::Token(t), Msg::Erc20(call)) => {
                let event = t.apply(caller, call)?;
                out.logs.push((to, token::log(&event)));
                out.write(to, m.writes(caller, call));
                Some(true_word())
            }
            (Kind::Double(m), State::Double(d), Msg::Erc20(call)) => {
                let reply = d.apply(caller, call)?;
                if let Some(event) = &reply.event {
                    out.logs.push((to, token::log(event)));
                    out.write(to, m.token.writes(caller, call));
                }
                if reply.counted {
                    out.write(to, [m.calls_slot()]);
                }
                Some(reply.data)
            }
            (Kind::Pool(m), State::Pool(p), Msg::Pool(call)) => {
                let plan = p.plan(to, caller, call)?;
                // The pool is the immediate caller of each token; any reply but one canonical `true` reverts.
                for (token, call) in &plan.calls {
                    if self.run(out, *token, to, &Msg::Erc20(call.clone()), 0)? != true_word() {
                        return None;
                    }
                }
                self.contracts.insert(to, (kind, State::Pool(plan.next)));
                out.logs.push((to, plan.event.log()));
                out.write(to, plan.writes.iter().map(|f| m.slot(*f, &caller)));
                Some(output_words(&plan.output))
            }
            (Kind::Vault(m), State::Vault(v), Msg::Vault(call)) => {
                let plan = v.plan(to, caller, call)?;
                let asset = v.asset();
                if self.run(out, asset, to, &Msg::Erc20(plan.call.clone()), 0)? != true_word() {
                    return None;
                }
                out.write(to, plan.writes.iter().map(|f| m.slot(*f)));
                out.logs.push((to, plan.log));
                self.contracts.insert(to, (kind, State::Vault(plan.next)));
                Some(output_words(&plan.output))
            }
            _ => None,
        }
    }

    /// The kind deployed at `at`, if any.
    pub fn kind(&self, at: &Address) -> Option<Kind> {
        self.contracts.get(at).map(|(k, _)| *k)
    }

    /// The ledger of the token or double at `at`, if any.
    pub fn ledger(&self, at: &Address) -> Option<&Token> {
        match self.contracts.get(at)? {
            (_, State::Token(t)) => Some(t),
            (_, State::Double(d)) => Some(d.ledger()),
            (_, State::Pool(_) | State::Vault(_)) => None,
        }
    }

    /// The pool at `at`, if any.
    pub fn pool(&self, at: &Address) -> Option<&Pool> {
        match self.contracts.get(at)? {
            (_, State::Pool(p)) => Some(p),
            _ => None,
        }
    }

    /// The vault at `at`, if any.
    pub fn vault(&self, at: &Address) -> Option<&Vault> {
        match self.contracts.get(at)? {
            (_, State::Vault(v)) => Some(v),
            _ => None,
        }
    }

    /// Every view of the contract at `at` to check over `parties`: a label, the calldata and the expected
    /// return data, or `None` for an empty revert.
    pub fn getters(&self, at: &Address, parties: &[(String, Address)]) -> Vec<(String, Vec<u8>, Option<Vec<u8>>)> {
        let words = |rows: Vec<(String, Vec<u8>, BigUint)>| {
            rows.into_iter().map(|(what, data, v)| (what, data, Some(word(&v).expect("a word").to_vec()))).collect()
        };
        match self.contracts.get(at) {
            Some((Kind::Token(m), State::Token(t))) => words(m.getters(t, parties)),
            Some((Kind::Double(m), State::Double(d))) => words(m.token.getters(d.ledger(), parties)),
            Some((Kind::Pool(_), State::Pool(p))) => {
                pool::getters(p, parties).into_iter().map(|(what, data, v)| (what, data, Some(v))).collect()
            }
            Some((Kind::Vault(_), State::Vault(v))) => vault::getters(v, parties),
            _ => vec![],
        }
    }

    /// Every storage position of the contract at `at` to check over `parties`: a label, the position and the
    /// expected word.
    pub fn positions(&self, at: &Address, parties: &[(String, Address)]) -> Vec<(String, [u8; 32], BigUint)> {
        match self.contracts.get(at) {
            Some((Kind::Token(m), State::Token(t))) => m.positions(t, parties),
            Some((Kind::Double(m), State::Double(d))) => m.positions(d, parties),
            Some((Kind::Pool(m), State::Pool(p))) => m.positions(p, parties),
            Some((Kind::Vault(m), State::Vault(v))) => m.positions(v, parties),
            _ => vec![],
        }
    }

    /// RFC 0018's accounting invariants, over every contract: each ledger's balances sum to its supply, each
    /// pool's shares sum to its share supply within `CAP`, and each pool's reserves equal its balances in its
    /// two tokens. A pool whose token has no ledger in the world has accepted no deposit, so its reserves are 0.
    /// RFC 0033 adds the vault's (`Vault::check`), which may hold more of its asset than it counts.
    pub fn invariant(&self) -> Result<(), String> {
        for (at, (_, state)) in &self.contracts {
            match state {
                State::Token(t) => supply(at, t)?,
                State::Double(d) => supply(at, d.ledger())?,
                State::Vault(v) => {
                    let held = self.ledger(&v.asset()).map(|t| t.balance_of(*at)).unwrap_or_default();
                    v.check(&held).map_err(|e| format!("vault {at}: {e}"))?;
                }
                State::Pool(p) => {
                    p.check_shares().map_err(|e| format!("pool {at}: {e}"))?;
                    let (rx, ry) = p.reserves();
                    for (token, reserve) in [(p.token_x(), rx), (p.token_y(), ry)] {
                        let held = self.ledger(&token).map(|t| t.balance_of(*at)).unwrap_or_default();
                        if held != reserve {
                            return Err(format!(
                                "pool {at} records a reserve of {reserve} but holds {held} of {token}"
                            ));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

/// The return data of a pool or vault call.
fn output_words(output: &[BigUint]) -> Vec<u8> {
    output.iter().flat_map(|v| word(v).expect("an amount within CAP")).collect()
}

/// `Err` unless `t`'s balances sum to its supply.
fn supply(at: &Address, t: &Token) -> Result<(), String> {
    let sum: BigUint = t.balances().map(|(_, v)| v).sum();
    if sum == t.total_supply() {
        Ok(())
    } else {
        Err(format!("token {at}: balances sum to {sum}, but the supply is {}", t.total_supply()))
    }
}

/// Decodes `N` address words, the arguments of a nonpayable constructor, or `None` where creation must fail on
/// them: any value, other than exactly `N` words, or an address word with high bits set.
fn address_words<const N: usize>(args: &[u8], value: u64) -> Option<[Address; N]> {
    if value != 0 || args.len() != 32 * N {
        return None;
    }
    let mut out = [Address::ZERO; N];
    for (a, w) in out.iter_mut().zip(args.chunks(32)) {
        if w[..12].iter().any(|b| *b != 0) {
            return None;
        }
        *a = Address(w[12..].try_into().expect("a 32-byte chunk"));
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const X: Address = Address([0x0a; 20]);
    const Y: Address = Address([0x0b; 20]);
    const P: Address = Address([0x0c; 20]);
    const A: Address = Address([0x11; 20]);

    const TOKEN: Kind = Kind::Token(TokenModel { supply_root: 0, balances_root: 1, allowances_root: 2 });
    const POOL: Kind = Kind::Pool(PoolModel {
        token_x_root: 0,
        token_y_root: 1,
        reserve_x_root: 2,
        reserve_y_root: 3,
        total_shares_root: 4,
        shares_root: 5,
    });

    fn n(v: u64) -> BigUint {
        BigUint::from(v)
    }

    fn args(words: &[[u8; 32]]) -> Vec<u8> {
        words.concat()
    }

    #[test]
    fn a_pool_needs_code_at_its_tokens() {
        let supply = word(&n(100)).unwrap();
        let (w, _) = World::default().deploy(TOKEN, X, &args(&[A.word(), supply]), 0).unwrap();
        // Y has no code: the pool deploys, but a seed reverts at Y's pull after X's succeeded.
        let (w, out) = w.deploy(POOL, P, &args(&[X.word(), Y.word()]), 0).unwrap();
        assert!(out.logs.is_empty());
        let w = w.call(X, A, &Action::Approve { spender: P, amount: n(10) }, 0).unwrap().unwrap().0;
        let seed = Action::Seed { amount_x: n(5), amount_y: n(5) };
        assert!(w.call(P, A, &seed, 0).unwrap().is_none());
        assert!(w.call(P, A, &Action::Transfer { to: A, amount: n(0) }, 0).unwrap().is_none(), "no such function");
        assert!(World::default().deploy(POOL, P, &args(&[X.word(), X.word()]), 0).is_none());
        assert!(World::default().deploy(POOL, P, &args(&[X.word(), Y.word()]), 1).is_none());
        w.invariant().unwrap();
    }
}
