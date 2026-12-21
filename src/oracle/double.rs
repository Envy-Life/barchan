//! RFC 0018: the model of a misbehaving token, a test double for the pool's settlement rules.
//!
//! The double is RFC 0007's ledger (`token::Token`) with a counter of `transfer` and `transferFrom` calls and a
//! fixed misbehavior, both chosen at creation: `constructor(holder, supply, mode, nth)`. Call `k` (counting from
//! 1, and only calls that were not rolled back) misbehaves when `nth` is 0 or `k = nth`; every other call is
//! the honest token's. `approve` is always honest and is not counted. The modes:
//!
//! | mode | misbehaving call |
//! | --- | --- |
//! | 0 | none: the honest token |
//! | 1 | returns `false` and moves nothing |
//! | 2 | moves as the token does, then returns no data |
//! | 3 | moves, then returns 31 zero bytes |
//! | 4 | moves, then returns 64 bytes: `true` and a zero word |
//! | 5 | moves, then returns the word 2, a dirty `bool` |
//! | 6 | reverts |
//!
//! A counted call writes the counter even when it misbehaves, unless it reverts. `tests/fixtures/pool/TokenDouble.sol`
//! implements the same table.

use num_bigint::BigUint;

use crate::address::Address;
use crate::codegen::abi::AbiType;
use crate::layout;
use crate::oracle::token::{self, Event, Token, TokenModel};
use crate::oracle::{Stateful, constructor_words, true_word, word};

/// How a double's misbehaving call behaves.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Honest,
    False,
    Empty,
    Short,
    Long,
    DirtyBool,
    Revert,
}

impl Mode {
    fn of(n: u8) -> Option<Mode> {
        Some(match n {
            0 => Mode::Honest,
            1 => Mode::False,
            2 => Mode::Empty,
            3 => Mode::Short,
            4 => Mode::Long,
            5 => Mode::DirtyBool,
            6 => Mode::Revert,
            _ => return None,
        })
    }

    /// The return data of a misbehaving call that moves funds.
    fn data(self) -> Vec<u8> {
        match self {
            Mode::Honest => true_word(),
            Mode::False => vec![0; 32],
            Mode::Empty | Mode::Revert => vec![],
            Mode::Short => vec![0; 31],
            Mode::Long => [true_word(), vec![0; 32]].concat(),
            Mode::DirtyBool => word(&BigUint::from(2u8)).expect("a word").to_vec(),
        }
    }
}

/// The double's whole state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Double {
    ledger: Token,
    mode: Mode,
    mode_word: BigUint,
    nth: BigUint,
    calls: BigUint,
}

/// What one call to the double did, if it did not revert.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reply {
    /// The event it emitted, if any.
    pub event: Option<Event>,
    /// Its return data.
    pub data: Vec<u8>,
    /// Whether it wrote the counter.
    pub counted: bool,
}

impl Double {
    /// Issues `supply` to `holder` with the given misbehavior. `None` for the honest token's rejections or a
    /// mode outside the table.
    pub fn deploy(holder: Address, supply: BigUint, mode: BigUint, nth: BigUint) -> Option<(Double, Event)> {
        let m = Mode::of(u8::try_from(&mode).ok()?)?;
        let (ledger, event) = Token::deploy(holder, supply)?;
        Some((Double { ledger, mode: m, mode_word: mode, nth, calls: BigUint::ZERO }, event))
    }

    /// The ledger: supply, balances and allowances.
    pub fn ledger(&self) -> &Token {
        &self.ledger
    }

    /// Applies `call` from the immediate `caller`. `None` where it reverts, with the state unchanged.
    pub fn apply(&mut self, caller: Address, call: &token::Call) -> Option<Reply> {
        if let token::Call::Approve { .. } = call {
            let event = self.ledger.apply(caller, call)?;
            return Some(Reply { event: Some(event), data: true_word(), counted: false });
        }
        let k = &self.calls + 1u8;
        let misbehaves = self.nth == BigUint::ZERO || k == self.nth;
        let mode = if misbehaves { self.mode } else { Mode::Honest };
        let event = match mode {
            Mode::Revert => return None,
            Mode::False => None,
            _ => Some(self.ledger.apply(caller, call)?),
        };
        self.calls = k;
        Some(Reply { event, data: mode.data(), counted: true })
    }
}

/// The double as a deployed contract, at the roots its `ORACLE` line states:
/// `double supply <R> balances <R> allowances <R> mode <R> nth <R> calls <R>`. The ledger is laid out as the
/// token's; the last three fields are one word each.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DoubleModel {
    pub token: TokenModel,
    pub mode_root: u64,
    pub nth_root: u64,
    pub calls_root: u64,
}

impl DoubleModel {
    /// The constructor's argument kinds: `(address holder, uint256 supply, uint256 mode, uint256 nth)`.
    pub fn constructor(&self) -> &'static [AbiType] {
        &[AbiType::Address, AbiType::Uint256, AbiType::Uint256, AbiType::Uint256]
    }

    /// Decodes the constructor's arguments and creates the double, or `None` where creation must fail: any
    /// value, other than exactly four words, a dirty holder word, or `Double::deploy`'s rejections.
    pub fn create(&self, args: &[u8], value: u64) -> Option<(Double, Event)> {
        if args.len() != 128 {
            return None;
        }
        let ([holder], supply) = constructor_words::<1>(&args[..64], value)?;
        let number = |w: &[u8]| BigUint::from_bytes_be(w);
        Double::deploy(holder, supply, number(&args[64..96]), number(&args[96..]))
    }

    /// The positions a creation writes: the supply, the holder's balance, the mode and `nth`.
    pub fn deploy_writes(&self, holder: &Address) -> Vec<[u8; 32]> {
        vec![
            self.token.supply_slot(),
            self.token.balance_slot(holder),
            layout::root(self.mode_root),
            layout::root(self.nth_root),
        ]
    }

    pub fn calls_slot(&self) -> [u8; 32] {
        layout::root(self.calls_root)
    }

    /// Every position to check after a step over `parties`.
    pub fn positions(&self, d: &Double, parties: &[(String, Address)]) -> Vec<(String, [u8; 32], BigUint)> {
        let mut out = self.token.positions(&d.ledger, parties);
        out.push(("mode slot".to_owned(), layout::root(self.mode_root), d.mode_word.clone()));
        out.push(("nth slot".to_owned(), layout::root(self.nth_root), d.nth.clone()));
        out.push(("calls slot".to_owned(), self.calls_slot(), d.calls.clone()));
        out
    }
}
