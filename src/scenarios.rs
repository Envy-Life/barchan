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
//! ```
//!
//! Senders, holders and destinations are account names. Amounts and supplies are canonical decimals below
//! 2²⁵⁶. Each constructor argument is one word: a declared account name is its address, anything else must
//! be such a decimal. The ledger and the token take `<holder> <supply>`, the managed token
//! `<owner> <holder> <supply>`. A failed deployment leaves the previous one current.

use anyhow::{Context, Result, anyhow, bail};
use num_bigint::BigUint;

use crate::address::Address;
use crate::codegen::abi::{AbiType, keccak256};
use crate::mir::export::decimal;
use crate::word::{parse_value, to_word};

/// One transaction to send.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Action {
    /// Creation with constructor arguments `args` appended. `words` is the number of arguments a `deploy`
    /// line lists, which must match the model's constructor; `None` for `deploy-args`, whose exact bytes
    /// may be malformed on purpose.
    Deploy { args: Vec<u8>, words: Option<usize> },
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
}

impl Action {
    /// The calldata of a call: the selector of its signature, then its argument words; `None` for a
    /// deployment. The signatures are the RFCs' own, not read from the artifacts, so a wrong ABI cannot agree
    /// with itself.
    pub fn calldata(&self) -> Option<Vec<u8>> {
        let w = |v: &BigUint| to_word(v);
        let (signature, words) = match self {
            Action::Deploy { .. } => return None,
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
        };
        Some([keccak256(signature.as_bytes())[..4].to_vec(), words.concat()].concat())
    }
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

    /// Fails, naming the line, if a `deploy` line lists other than `arity` constructor arguments, so a
    /// line written for another constructor cannot become a silently different creation. Write a deliberately
    /// malformed deployment as `deploy-args`.
    pub fn check_constructor(&self, arity: usize) -> Result<()> {
        for step in &self.steps {
            if let Action::Deploy { words: Some(n), .. } = step.action
                && n != arity
            {
                bail!(
                    "SCENARIOS line {} `{}`: lists {n} constructor arguments, but the model's constructor takes {arity}; write malformed arguments with `deploy-args`",
                    step.line,
                    step.text
                );
            }
        }
        Ok(())
    }

    /// One constructor argument word: a declared account's address, else a canonical decimal.
    fn argument(&self, text: &str) -> Result<[u8; 32]> {
        match self.accounts.iter().find(|(n, _)| n == text) {
            Some((_, address)) => Ok(address.word()),
            None => parse_value(text, AbiType::Uint256)
                .map(|v| to_word(&v))
                .with_context(|| format!("`{text}` is neither a declared account nor a decimal")),
        }
    }

    fn step(&self, line: usize, text: &str, words: &[&str]) -> Result<Step> {
        let word = |s: &str| parse_value(s, AbiType::Uint256);
        let (head, value) = match words {
            [head @ .., "value", wei] => (head, decimal::<u64>(wei)?),
            _ => (words, 0),
        };
        let (sender, action) = match head {
            ["deploy", sender, args @ ..] if !args.is_empty() => {
                let words: Vec<[u8; 32]> = args.iter().map(|a| self.argument(a)).collect::<Result<_>>()?;
                (sender, Action::Deploy { args: words.concat(), words: Some(words.len()) })
            }
            ["deploy-args", sender, bytes] => {
                let bytes = hex::decode(bytes.strip_prefix("0x").unwrap_or(bytes)).context("argument bytes")?;
                (sender, Action::Deploy { args: bytes, words: None })
            }
            ["move", sender, to, amount] => (sender, Action::Move { to: self.account(to)?, amount: word(amount)? }),
            ["transfer", sender, to, amount] => {
                (sender, Action::Transfer { to: self.account(to)?, amount: word(amount)? })
            }
            ["approve", sender, spender, amount] => {
                (sender, Action::Approve { spender: self.account(spender)?, amount: word(amount)? })
            }
            ["transfer-from", sender, from, to, amount] => {
                let (from, to) = (self.account(from)?, self.account(to)?);
                (sender, Action::TransferFrom { from, to, amount: word(amount)? })
            }
            ["grant", sender, account] => (sender, Action::Grant { account: self.account(account)? }),
            ["revoke", sender, account] => (sender, Action::Revoke { account: self.account(account)? }),
            ["mint", sender, to, amount] => (sender, Action::Mint { to: self.account(to)?, amount: word(amount)? }),
            ["burn", sender, amount] => (sender, Action::Burn { amount: word(amount)? }),
            _ => bail!(
                "expected `account`, `deploy`, `deploy-args`, `move`, `transfer`, `approve`, `transfer-from`, `grant`, `revoke`, `mint` or `burn`, found `{text}`"
            ),
        };
        Ok(Step { line, text: text.to_owned(), sender: self.account(sender)?, value, action })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_scenario_parses() {
        let text = "# shared case\naccount a 0x00000000000000000000000000000000000000a1\n\
                    account b 0x2222222211111111111111111111111111111111\n\
                    deploy a a 10\nmove a b 4\nmove b b 4 value 1\ndeploy-args a 0x01\n";
        let s = Scenarios::parse(text).unwrap();
        assert_eq!(s.accounts.len(), 2);
        assert_eq!(s.steps.len(), 4);
        let Action::Deploy { args, words } = &s.steps[0].action else { panic!() };
        assert_eq!((args.len(), args[63], args[31], *words), (64, 10, 0xa1, Some(2)));
        assert_eq!(s.steps[2].value, 1);
        assert_eq!(s.steps[3].action, Action::Deploy { args: vec![1], words: None });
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
        let Action::Deploy { args, .. } = &s.steps[0].action else { panic!() };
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
        let err = format!("{:#}", s.check_constructor(2).unwrap_err());
        assert!(err.contains("line 4 `deploy a a`: lists 1 constructor arguments"), "{err}");
        let ok = Scenarios::parse(
            "account a 0x00000000000000000000000000000000000000a1\ndeploy a a 7\ndeploy-args a 0x01\n",
        );
        ok.unwrap().check_constructor(2).unwrap();
        assert!(Scenarios::parse(text).unwrap().check_constructor(3).is_err());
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
            (format!("{base}deploy a b 1\n"), "neither a declared account nor a decimal"),
            (format!("{base}deploy a a 1 value x\n"), "line 2"),
            (base.to_owned(), "no transactions"),
        ] {
            let err = format!("{:#}", Scenarios::parse(&text).unwrap_err());
            assert!(err.contains(needle), "{text}: {err}");
        }
    }
}
