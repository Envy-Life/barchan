//! RFC 0006: an example's `SCENARIOS` file, the transactions on which a stateful contract is tested.
//!
//! The file lists inputs only; the `ORACLE` model computes every expected receipt, log, getter and slot. Each
//! line is blank, a `#` comment or one of:
//!
//! ```text
//! account <name> <address>                          names an address for the lines below
//! deploy <sender> <arg>... [value <wei>]            a fresh deployment with these constructor arguments
//! deploy-args <sender> <hex>                         a fresh deployment with these exact argument bytes
//! move <sender> <to> <amount> [value <wei>]         `move(to, amount)` on the latest deployment
//! transfer <sender> <to> <amount> [value <wei>]     `transfer(to, amount)`             (RFC 0007)
//! approve <sender> <spender> <amount> [value <wei>] `approve(spender, amount)`         (RFC 0007)
//! transfer-from <sender> <from> <to> <amount> [value <wei>]
//!                                                   `transferFrom(from, to, amount)`   (RFC 0007)
//! grant <sender> <account> [value <wei>]            `grantMinter(account)`             (RFC 0017)
//! revoke <sender> <account> [value <wei>]           `revokeMinter(account)`            (RFC 0017)
//! mint <sender> <to> <amount> [value <wei>]         `mint(to, amount)`                 (RFC 0017)
//! burn <sender> <amount> [value <wei>]              `burn(amount)`                     (RFC 0017)
//! swap-x-for-y <sender> <in> <min> [value <wei>]     `swapXForY(amountIn, minOut)`      (RFC 0018)
//! swap-y-for-x <sender> <in> <min> [value <wei>]     `swapYForX(amountIn, minOut)`      (RFC 0018)
//! seed <sender> <x> <y> [value <wei>]                `seed(amountX, amountY)`           (RFC 0018)
//! add-liquidity <sender> <shares> <max x> <max y> [value <wei>]
//!                                                   `addLiquidity(shares, maxX, maxY)` (RFC 0018)
//! remove-liquidity <sender> <shares> <min x> <min y> [value <wei>]
//!                                                   `removeLiquidity(shares, minX, minY)` (RFC 0018)
//! deposit <sender> <assets> <receiver> [value <wei>] `deposit(assets, receiver)`       (RFC 0033)
//! redeem <sender> <shares> <receiver> <owner> [value <wei>]
//!                                                   `redeem(shares, receiver, owner)`  (RFC 0033)
//! donate <sender> <assets> [value <wei>]             `donate(assets)`                   (RFC 0033)
//! ```
//!
//! A file that declares a `contract` is a multi-contract file instead, read by `Deployments`, and a crate's `SETS`
//! file says where `barchan test` finds the artifacts of each contract it names (RFC 0018).
//!
//! Senders, holders and destinations are account names. Amounts and supplies are canonical decimals below
//! 2²⁵⁶. Each constructor argument is one word, read as the kind the model's constructor takes at its
//! position: an account name for an address, such a decimal for a `uint256`. The ledger and the token take
//! `<holder> <supply>`, the managed token `<owner> <holder> <supply>`. A failed deployment leaves the
//! previous one current.

use anyhow::{Context, Result, anyhow, bail};
use num_bigint::BigUint;

use crate::address::Address;
use crate::codegen::abi::{AbiType, keccak256};
use crate::mir::export::decimal;
use crate::word::{parse_value, to_word};

mod deployments;
pub mod sets;

pub use deployments::{Deployments, Line, LineKind};
pub use sets::{SetSource, Sets};

/// One transaction to send.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Action {
    /// Creation with the constructor arguments of `Scenarios::creation_args` appended.
    Deploy(Creation),
    /// `move(to, amount)`.
    Move { to: Address, amount: BigUint },
    /// `transfer(to, amount)` (RFC 0007).
    Transfer { to: Address, amount: BigUint },
    /// `approve(spender, amount)` (RFC 0007).
    Approve { spender: Address, amount: BigUint },
    /// `transferFrom(from, to, amount)` (RFC 0007).
    TransferFrom { from: Address, to: Address, amount: BigUint },
    /// `grantMinter(account)` (RFC 0017).
    Grant { account: Address },
    /// `revokeMinter(account)` (RFC 0017).
    Revoke { account: Address },
    /// `mint(to, amount)` (RFC 0017).
    Mint { to: Address, amount: BigUint },
    /// `burn(amount)` (RFC 0017).
    Burn { amount: BigUint },
    /// `swapXForY(amountIn, minOut)` when `x_for_y`, else `swapYForX(amountIn, minOut)` (RFC 0018).
    Swap { x_for_y: bool, amount_in: BigUint, min_out: BigUint },
    /// `seed(amountX, amountY)` (RFC 0018).
    Seed { amount_x: BigUint, amount_y: BigUint },
    /// `addLiquidity(shares, maxX, maxY)` (RFC 0018).
    AddLiquidity { shares: BigUint, max_x: BigUint, max_y: BigUint },
    /// `removeLiquidity(shares, minX, minY)` (RFC 0018).
    RemoveLiquidity { shares: BigUint, min_x: BigUint, min_y: BigUint },
    /// `deposit(assets, receiver)` (RFC 0033).
    Deposit { assets: BigUint, receiver: Address },
    /// `redeem(shares, receiver, owner)` (RFC 0033).
    Redeem { shares: BigUint, receiver: Address, owner: Address },
    /// `donate(assets)` (RFC 0033).
    Donate { assets: BigUint },
}

impl Action {
    /// The calldata of a call: the selector of its signature, then its argument words; `None` for a
    /// deployment. The signatures are the RFCs' own, not read from the artifacts, so a wrong ABI cannot agree
    /// with itself.
    pub fn calldata(&self) -> Option<Vec<u8>> {
        let w = |v: &BigUint| to_word(v);
        let (signature, words) = match self {
            Action::Deploy(_) => return None,
            Action::Move { to, amount } => ("move(address,uint256)", vec![to.word(), w(amount)]),
            Action::Transfer { to, amount } => ("transfer(address,uint256)", vec![to.word(), w(amount)]),
            Action::Approve { spender, amount } => ("approve(address,uint256)", vec![spender.word(), w(amount)]),
            Action::TransferFrom { from, to, amount } => {
                ("transferFrom(address,address,uint256)", vec![from.word(), to.word(), w(amount)])
            }
            Action::Grant { account } => ("grantMinter(address)", vec![account.word()]),
            Action::Revoke { account } => ("revokeMinter(address)", vec![account.word()]),
            Action::Mint { to, amount } => ("mint(address,uint256)", vec![to.word(), w(amount)]),
            Action::Burn { amount } => ("burn(uint256)", vec![w(amount)]),
            Action::Swap { x_for_y: true, amount_in, min_out } => {
                ("swapXForY(uint256,uint256)", vec![w(amount_in), w(min_out)])
            }
            Action::Swap { x_for_y: false, amount_in, min_out } => {
                ("swapYForX(uint256,uint256)", vec![w(amount_in), w(min_out)])
            }
            Action::Seed { amount_x, amount_y } => ("seed(uint256,uint256)", vec![w(amount_x), w(amount_y)]),
            Action::AddLiquidity { shares, max_x, max_y } => {
                ("addLiquidity(uint256,uint256,uint256)", vec![w(shares), w(max_x), w(max_y)])
            }
            Action::RemoveLiquidity { shares, min_x, min_y } => {
                ("removeLiquidity(uint256,uint256,uint256)", vec![w(shares), w(min_x), w(min_y)])
            }
            Action::Deposit { assets, receiver } => ("deposit(uint256,address)", vec![w(assets), receiver.word()]),
            Action::Redeem { shares, receiver, owner } => {
                ("redeem(uint256,address,address)", vec![w(shares), receiver.word(), owner.word()])
            }
            Action::Donate { assets } => ("donate(uint256)", vec![w(assets)]),
        };
        Some([keccak256(signature.as_bytes())[..4].to_vec(), words.concat()].concat())
    }
}

/// A deployment's constructor arguments, as its line states them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Creation {
    /// A `deploy` line's arguments as written, one word each. The model's constructor types them.
    Words(Vec<String>),
    /// A `deploy-args` line's exact bytes, which may be malformed on purpose.
    Bytes(Vec<u8>),
}

/// One line that sends a transaction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Step {
    /// The line number, from 1, to name the step in a report.
    pub line: usize,
    /// The line's text, to name the step in a report.
    pub text: String,
    /// The account that sends the transaction.
    pub sender: Address,
    /// The value sent, in wei.
    pub value: u64,
    /// What the transaction does.
    pub action: Action,
}

/// A parsed `SCENARIOS` file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Scenarios {
    /// The named accounts, in declaration order. Getters and slots are checked for each after every step.
    pub accounts: Vec<(String, Address)>,
    /// The transactions, in file order.
    pub steps: Vec<Step>,
}

impl Scenarios {
    /// Parses the file. Errors name the line.
    pub fn parse(text: &str) -> Result<Scenarios> {
        let mut out = Scenarios { accounts: vec![], steps: vec![] };
        for (i, line) in text.lines().enumerate() {
            let at = || format!("SCENARIOS line {}", i + 1);
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let words: Vec<&str> = line.split(' ').collect();
            if let ["account", name, address] = words.as_slice() {
                if out.accounts.iter().any(|(n, _)| n == name) {
                    bail!("{}: account `{name}` is declared twice", at());
                }
                let address = Address::parse(address).with_context(at)?;
                out.accounts.push(((*name).to_owned(), address));
                continue;
            }
            let step = out.step(i + 1, line, &words).with_context(at)?;
            out.steps.push(step);
        }
        if out.steps.is_empty() {
            bail!("SCENARIOS lists no transactions");
        }
        Ok(out)
    }

    fn account(&self, name: &str) -> Result<Address> {
        self.accounts
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, a)| *a)
            .ok_or_else(|| anyhow!("unknown account `{name}`"))
    }

    /// Fails, naming the line, unless every `deploy` line's arguments read as `constructor`'s kinds, so a
    /// line written for another constructor cannot become a silently different creation. Write a deliberately
    /// malformed deployment as `deploy-args`.
    pub fn check_constructor(&self, constructor: &[AbiType]) -> Result<()> {
        for step in &self.steps {
            if let Action::Deploy(creation) = &step.action {
                self.creation_args(creation, constructor)
                    .with_context(|| format!("SCENARIOS line {} `{}`", step.line, step.text))?;
            }
        }
        Ok(())
    }

    /// The bytes to append to the creation code. A `deploy` line's words read by position as `constructor`'s
    /// kinds: an account name for an `address`, a canonical decimal for a `uint256`.
    pub fn creation_args(&self, creation: &Creation, constructor: &[AbiType]) -> Result<Vec<u8>> {
        creation_bytes(creation, constructor, &|name| self.account(name))
    }

    fn step(&self, line: usize, text: &str, words: &[&str]) -> Result<Step> {
        let (head, value) = split_value(words)?;
        let (sender, action) = match head {
            ["deploy", sender, args @ ..] if !args.is_empty() => {
                (*sender, Action::Deploy(Creation::Words(args.iter().map(|a| (*a).to_owned()).collect())))
            }
            ["deploy-args", sender, bytes] => (*sender, Action::Deploy(Creation::Bytes(hex_bytes(bytes)?))),
            _ => call(head, &|name| self.account(name))?.ok_or_else(|| {
                anyhow!(
                    "expected `account`, `deploy`, `deploy-args`, `move`, `transfer`, `approve`, `transfer-from`, `grant`, `revoke`, `mint`, `burn`, `swap-x-for-y`, `swap-y-for-x`, `seed`, `add-liquidity`, `remove-liquidity`, `deposit`, `redeem` or `donate`, found `{text}`"
                )
            })?,
        };
        Ok(Step { line, text: text.to_owned(), sender: self.account(sender)?, value, action })
    }
}

/// A line's words without a trailing `value <wei>`, and that value, 0 if absent.
fn split_value<'a, 'b>(words: &'b [&'a str]) -> Result<(&'b [&'a str], u64)> {
    Ok(match words {
        [head @ .., "value", wei] => (head, decimal::<u64>(wei)?),
        _ => (words, 0),
    })
}

/// The exact bytes of a `deploy-args` line, with or without `0x`.
fn hex_bytes(text: &str) -> Result<Vec<u8>> {
    hex::decode(text.strip_prefix("0x").unwrap_or(text)).context("argument bytes")
}

/// Reads a call line's words, without `value`, as the sender's name and the action, each address argument
/// through `party`. `None` for a line that names no call.
fn call<'a>(head: &[&'a str], party: &dyn Fn(&str) -> Result<Address>) -> Result<Option<(&'a str, Action)>> {
    let word = |s: &str| parse_value(s, AbiType::Uint256);
    let swap = |x_for_y: bool, amount_in: &str, min_out: &str| -> Result<Action> {
        Ok(Action::Swap { x_for_y, amount_in: word(amount_in)?, min_out: word(min_out)? })
    };
    Ok(Some(match head {
        ["move", sender, to, amount] => (*sender, Action::Move { to: party(to)?, amount: word(amount)? }),
        ["transfer", sender, to, amount] => (*sender, Action::Transfer { to: party(to)?, amount: word(amount)? }),
        ["approve", sender, spender, amount] => {
            (*sender, Action::Approve { spender: party(spender)?, amount: word(amount)? })
        }
        ["transfer-from", sender, from, to, amount] => {
            let (from, to) = (party(from)?, party(to)?);
            (*sender, Action::TransferFrom { from, to, amount: word(amount)? })
        }
        ["grant", sender, account] => (*sender, Action::Grant { account: party(account)? }),
        ["revoke", sender, account] => (*sender, Action::Revoke { account: party(account)? }),
        ["mint", sender, to, amount] => (*sender, Action::Mint { to: party(to)?, amount: word(amount)? }),
        ["burn", sender, amount] => (*sender, Action::Burn { amount: word(amount)? }),
        ["swap-x-for-y", sender, amount_in, min_out] => (*sender, swap(true, amount_in, min_out)?),
        ["swap-y-for-x", sender, amount_in, min_out] => (*sender, swap(false, amount_in, min_out)?),
        ["seed", sender, x, y] => (*sender, Action::Seed { amount_x: word(x)?, amount_y: word(y)? }),
        ["add-liquidity", sender, shares, x, y] => {
            (*sender, Action::AddLiquidity { shares: word(shares)?, max_x: word(x)?, max_y: word(y)? })
        }
        ["remove-liquidity", sender, shares, x, y] => {
            (*sender, Action::RemoveLiquidity { shares: word(shares)?, min_x: word(x)?, min_y: word(y)? })
        }
        ["deposit", sender, assets, receiver] => {
            (*sender, Action::Deposit { assets: word(assets)?, receiver: party(receiver)? })
        }
        ["redeem", sender, shares, receiver, owner] => {
            let (receiver, owner) = (party(receiver)?, party(owner)?);
            (*sender, Action::Redeem { shares: word(shares)?, receiver, owner })
        }
        ["donate", sender, assets] => (*sender, Action::Donate { assets: word(assets)? }),
        _ => return Ok(None),
    }))
}

/// The bytes to append to the creation code: a `deploy-args` line's own, or a `deploy` line's words read by
/// position as `constructor`'s kinds, an address through `party` and a `uint256` as a canonical decimal.
fn creation_bytes(
    creation: &Creation,
    constructor: &[AbiType],
    party: &dyn Fn(&str) -> Result<Address>,
) -> Result<Vec<u8>> {
    let words = match creation {
        Creation::Bytes(bytes) => return Ok(bytes.clone()),
        Creation::Words(words) => words,
    };
    if words.len() != constructor.len() {
        bail!(
            "lists {} constructor arguments, but the model's constructor takes {}; write malformed arguments with `deploy-args`",
            words.len(),
            constructor.len()
        );
    }
    let word = |(text, kind): (&String, &AbiType)| match kind {
        AbiType::Address => Ok(party(text)?.word()),
        AbiType::Uint256 => Ok(to_word(&parse_value(text, AbiType::Uint256)?)),
        AbiType::Int(_) | AbiType::Bool => bail!("a constructor takes no {}", kind.abi_name()),
    };
    Ok(words.iter().zip(constructor).map(word).collect::<Result<Vec<_>>>()?.concat())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The ledger's and the token's constructor, `(address holder, uint256 supply)`.
    const HOLDER_SUPPLY: [AbiType; 2] = [AbiType::Address, AbiType::Uint256];
    /// The managed token's constructor, `(address owner, address holder, uint256 supply)`.
    const OWNER_HOLDER_SUPPLY: [AbiType; 3] = [AbiType::Address, AbiType::Address, AbiType::Uint256];

    #[test]
    fn a_scenario_parses() {
        let text = "# shared case\naccount a 0x00000000000000000000000000000000000000a1\n\
                    account b 0x2222222211111111111111111111111111111111\n\
                    deploy a a 10\nmove a b 4\nmove b b 4 value 1\ndeploy-args a 0x01\n";
        let s = Scenarios::parse(text).unwrap();
        assert_eq!(s.accounts.len(), 2);
        assert_eq!(s.steps.len(), 4);
        let Action::Deploy(creation) = &s.steps[0].action else { panic!() };
        let args = s.creation_args(creation, &HOLDER_SUPPLY).unwrap();
        assert_eq!((args.len(), args[63], args[31]), (64, 10, 0xa1));
        assert_eq!(s.steps[2].value, 1);
        assert_eq!(s.steps[3].action, Action::Deploy(Creation::Bytes(vec![1])));
    }

    #[test]
    fn token_lines_parse_into_calls() {
        let text = "account a 0x00000000000000000000000000000000000000a1\n\
                    account s 0x00000000000000000000000000000000000000c5\n\
                    deploy a a 10\ntransfer a s 1\napprove a s 2\ntransfer-from s a s 3 value 1\n";
        let s = Scenarios::parse(text).unwrap();
        let selectors: Vec<String> =
            s.steps[1..].iter().map(|st| hex::encode(&st.action.calldata().unwrap()[..4])).collect();
        assert_eq!(selectors, ["a9059cbb", "095ea7b3", "23b872dd"], "RFC 0007's recorded selectors");
        let data = s.steps[3].action.calldata().unwrap();
        assert_eq!((data.len(), data[35], data[67], data[99], s.steps[3].value), (100, 0xa1, 0xc5, 3, 1));
        assert_eq!(s.steps[0].action.calldata(), None);
    }

    #[test]
    fn managed_lines_parse_into_calls() {
        let text = "account a 0x00000000000000000000000000000000000000a1\n\
                    account b 0x00000000000000000000000000000000000000b2\n\
                    deploy a b a 7\ngrant a b\nrevoke a b\nmint b a 2\nburn a 3 value 1\n";
        let s = Scenarios::parse(text).unwrap();
        let Action::Deploy(creation) = &s.steps[0].action else { panic!() };
        let args = s.creation_args(creation, &OWNER_HOLDER_SUPPLY).unwrap();
        assert_eq!((args.len(), args[31], args[63], args[95]), (96, 0xb2, 0xa1, 7), "owner, holder, supply");
        let selectors: Vec<String> =
            s.steps[1..].iter().map(|st| hex::encode(&st.action.calldata().unwrap()[..4])).collect();
        let want: Vec<String> =
            ["grantMinter(address)", "revokeMinter(address)", "mint(address,uint256)", "burn(uint256)"]
                .iter()
                .map(|sig| hex::encode(&keccak256(sig.as_bytes())[..4]))
                .collect();
        assert_eq!(selectors, want);
        let mint = s.steps[3].action.calldata().unwrap();
        assert_eq!((mint.len(), mint[35], mint[67]), (68, 0xa1, 2));
        let burn = s.steps[4].action.calldata().unwrap();
        assert_eq!((burn.len(), burn[35], s.steps[4].value), (36, 3, 1));
    }

    #[test]
    fn a_deploy_line_must_match_the_constructor() {
        let text = "account a 0x00000000000000000000000000000000000000a1\n\
                    deploy a a 7\ndeploy-args a 0x01\ndeploy a a\n";
        let s = Scenarios::parse(text).unwrap();
        let err = format!("{:#}", s.check_constructor(&HOLDER_SUPPLY).unwrap_err());
        assert!(err.contains("line 4 `deploy a a`: lists 1 constructor arguments"), "{err}");
        let ok = Scenarios::parse(
            "account a 0x00000000000000000000000000000000000000a1\ndeploy a a 7\ndeploy-args a 0x01\n",
        );
        ok.unwrap().check_constructor(&HOLDER_SUPPLY).unwrap();
        assert!(Scenarios::parse(text).unwrap().check_constructor(&OWNER_HOLDER_SUPPLY).is_err());
    }

    /// Each word reads as the kind at its position, so a decimal cannot stand for an address or an account
    /// for a supply. The token's `deploy a 7 a` once deployed to the address 7 with Alice's address as the supply.
    #[test]
    fn constructor_words_read_by_kind() {
        let base = "account a 0x00000000000000000000000000000000000000a1\n";
        for (line, constructor, needle) in [
            ("deploy a 7 a", &HOLDER_SUPPLY[..], "line 2 `deploy a 7 a`: unknown account `7`"),
            ("deploy a a 7 a", &OWNER_HOLDER_SUPPLY[..], "unknown account `7`"),
            ("deploy a a a a", &OWNER_HOLDER_SUPPLY[..], "line 2 `deploy a a a a`"),
            ("deploy a b 1", &HOLDER_SUPPLY[..], "unknown account `b`"),
            ("deploy a a 01", &HOLDER_SUPPLY[..], "line 2"),
        ] {
            let s = Scenarios::parse(&format!("{base}{line}\n")).unwrap();
            let err = format!("{:#}", s.check_constructor(constructor).unwrap_err());
            assert!(err.contains(needle), "{line}: {err}");
        }
    }

    #[test]
    fn malformed_lines_name_the_line() {
        let base = "account a 0x00000000000000000000000000000000000000a1\n";
        for (text, needle) in [
            (format!("{base}move a c 1\n"), "line 2"),
            (format!("{base}move a a 01\n"), "line 2"),
            (format!("{base}account a 0x00000000000000000000000000000000000000a2\n"), "twice"),
            (format!("{base}melt a 1\n"), "line 2"),
            (format!("{base}burn a\n"), "line 2"),
            (format!("{base}deploy a\n"), "line 2"),
            (format!("{base}deploy a a 1 value x\n"), "line 2"),
            (base.to_owned(), "no transactions"),
        ] {
            let err = format!("{:#}", Scenarios::parse(&text).unwrap_err());
            assert!(err.contains(needle), "{text}: {err}");
        }
    }
}
