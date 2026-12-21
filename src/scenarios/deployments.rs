//! RFC 0018: a multi-contract `SCENARIOS` file, whose transactions create and call several named contracts.
//!
//! Besides blank lines, `#` comments and `account` lines, each line is one of:
//!
//! ```text
//! contract <name> <set>                             names a contract, created from the artifact set <set>
//! deploy <name> <sender> <arg>... [value <wei>]     a fresh deployment of <name> with these arguments
//! deploy-args <name> <sender> <hex>                  a fresh deployment of <name> with these exact bytes
//! <call> <name> <sender> <arg>... [value <wei>]     any call line of a single-contract file, sent to <name>
//! ```
//!
//! A `contract` line comes before any line that names it, and its name differs from every account. Where a
//! call or constructor takes an address, the word names an account or a contract; a contract stands for the
//! address of its latest successful deployment, which is known only once that deployment is mined, so calls
//! and arguments are read again at run time (`Deployments::action`, `Deployments::creation_args`). A failed
//! deployment leaves the previous one current. Senders are accounts. The runner learns what each set is from
//! the caller, which maps every set name to artifacts and an `ORACLE` (`evmtest::run_deployments`).

use anyhow::{Context, Result, anyhow, bail};

use super::{Action, Creation, call, creation_bytes, hex_bytes, split_value};
use crate::address::Address;
use crate::codegen::abi::AbiType;

/// What a line does to its contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LineKind {
    /// A fresh deployment.
    Deploy(Creation),
    /// A call: the line's words without the contract name and `value`, read again at run time.
    Call(Vec<String>),
}

/// One line that sends a transaction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Line {
    /// The line number, from 1, to name the step in a report.
    pub line: usize,
    /// The line's text, to name the step in a report.
    pub text: String,
    /// The contract it creates or calls.
    pub contract: String,
    /// The account that sends the transaction.
    pub sender: Address,
    /// The value sent, in wei.
    pub value: u64,
    pub kind: LineKind,
}

/// A parsed multi-contract `SCENARIOS` file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Deployments {
    /// The named accounts, in declaration order.
    pub accounts: Vec<(String, Address)>,
    /// Each contract's name and artifact set, in declaration order.
    pub contracts: Vec<(String, String)>,
    /// The transactions, in file order.
    pub steps: Vec<Line>,
}

/// The address that stands for a contract while a file is checked, before any deployment exists.
const PLACEHOLDER: Address = Address([0xcc; 20]);

impl Deployments {
    /// Whether `text` is a multi-contract file: one that declares a `contract`.
    pub fn is_multi(text: &str) -> bool {
        text.lines().any(|l| l.starts_with("contract "))
    }

    /// Parses the file. Every call line must read as a call, with contracts standing for a placeholder
    /// address. Errors name the line.
    pub fn parse(text: &str) -> Result<Deployments> {
        let mut out = Deployments { accounts: vec![], contracts: vec![], steps: vec![] };
        for (i, line) in text.lines().enumerate() {
            let at = || format!("SCENARIOS line {}", i + 1);
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let words: Vec<&str> = line.split(' ').collect();
            match words.as_slice() {
                ["account", name, address] => {
                    if out.declares(name) {
                        bail!("{}: `{name}` is declared twice", at());
                    }
                    let address = Address::parse(address).with_context(at)?;
                    out.accounts.push(((*name).to_owned(), address));
                }
                ["contract", name, set] => {
                    if out.declares(name) {
                        bail!("{}: `{name}` is declared twice", at());
                    }
                    out.contracts.push(((*name).to_owned(), (*set).to_owned()));
                }
                _ => {
                    let step = out.line(i + 1, line, &words).with_context(at)?;
                    out.steps.push(step);
                }
            }
        }
        if out.contracts.is_empty() {
            bail!("SCENARIOS declares no contract; a single-contract file is read by `Scenarios`");
        }
        if out.steps.is_empty() {
            bail!("SCENARIOS lists no transactions");
        }
        Ok(out)
    }

    fn declares(&self, name: &str) -> bool {
        self.accounts.iter().any(|(n, _)| n == name) || self.contracts.iter().any(|(n, _)| n == name)
    }

    fn account(&self, name: &str) -> Result<Address> {
        self.accounts
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, a)| *a)
            .ok_or_else(|| anyhow!("unknown account `{name}`"))
    }

    /// The artifact set of contract `name`.
    pub fn set(&self, name: &str) -> Option<&str> {
        self.contracts.iter().find(|(n, _)| n == name).map(|(_, s)| s.as_str())
    }

    /// The address a word names: an account's, or the current deployment of a contract, which `deployed`
    /// gives.
    fn party(&self, name: &str, deployed: &dyn Fn(&str) -> Option<Address>) -> Result<Address> {
        if self.set(name).is_some() {
            return deployed(name).ok_or_else(|| anyhow!("contract `{name}` is not deployed yet"));
        }
        self.account(name)
    }

    fn line(&self, line: usize, text: &str, words: &[&str]) -> Result<Line> {
        let (head, value) = split_value(words)?;
        let (contract, sender, kind) = match head {
            ["deploy", contract, sender, args @ ..] if !args.is_empty() => {
                let args = args.iter().map(|a| (*a).to_owned()).collect();
                (*contract, *sender, LineKind::Deploy(Creation::Words(args)))
            }
            ["deploy-args", contract, sender, bytes] => {
                (*contract, *sender, LineKind::Deploy(Creation::Bytes(hex_bytes(bytes)?)))
            }
            [op, contract, rest @ ..] => {
                let words: Vec<&str> = [&[*op], rest].concat();
                let placeholder = |_: &str| Some(PLACEHOLDER);
                let (sender, _) = call(&words, &|name| self.party(name, &placeholder))?.ok_or_else(|| {
                    anyhow!("expected `account`, `contract`, `deploy`, `deploy-args` or a call line, found `{text}`")
                })?;
                (*contract, sender, LineKind::Call(words.iter().map(|w| (*w).to_owned()).collect()))
            }
            _ => bail!("expected `account`, `contract`, `deploy`, `deploy-args` or a call line, found `{text}`"),
        };
        if self.set(contract).is_none() {
            bail!("`{contract}` is not a declared contract");
        }
        let sender = self.account(sender)?;
        Ok(Line { line, text: text.to_owned(), contract: contract.to_owned(), sender, value, kind })
    }

    /// The action of a call line, with each contract standing for its current deployment.
    pub fn action(&self, words: &[String], deployed: &dyn Fn(&str) -> Option<Address>) -> Result<Action> {
        let words: Vec<&str> = words.iter().map(String::as_str).collect();
        let (_, action) = call(&words, &|name| self.party(name, deployed))?
            .ok_or_else(|| anyhow!("`{}` is not a call", words.join(" ")))?;
        Ok(action)
    }

    /// The bytes to append to the creation code of a deployment, read by position as `constructor`'s kinds,
    /// with each contract standing for its current deployment.
    pub fn creation_args(
        &self,
        creation: &Creation,
        constructor: &[AbiType],
        deployed: &dyn Fn(&str) -> Option<Address>,
    ) -> Result<Vec<u8>> {
        creation_bytes(creation, constructor, &|name| self.party(name, deployed))
    }
}

#[cfg(test)]
mod tests {
    use num_bigint::BigUint;

    use super::*;

    const HEAD: &str = "account a 0x00000000000000000000000000000000000000a1\ncontract X token\ncontract P pool\n";

    #[test]
    fn contracts_stand_for_their_deployments() {
        let text = format!("{HEAD}deploy X a a 10\ndeploy P a X X\napprove X a P 5\nswap-x-for-y P a 3 1 value 2\n");
        let d = Deployments::parse(&text).unwrap();
        assert_eq!(d.contracts.len(), 2);
        assert_eq!((d.set("P"), d.set("a")), (Some("pool"), None));
        let x = Address([0x0a; 20]);
        let p = Address([0x0c; 20]);
        let deployed = |name: &str| match name {
            "X" => Some(x),
            "P" => Some(p),
            _ => None,
        };
        let LineKind::Deploy(creation) = &d.steps[1].kind else { panic!() };
        let args = d.creation_args(creation, &[AbiType::Address, AbiType::Address], &deployed).unwrap();
        assert_eq!(args, [x.word(), x.word()].concat());
        let LineKind::Call(words) = &d.steps[2].kind else { panic!() };
        assert_eq!(d.action(words, &deployed).unwrap(), Action::Approve { spender: p, amount: BigUint::from(5u8) });
        let LineKind::Call(words) = &d.steps[3].kind else { panic!() };
        let swap = d.action(words, &deployed).unwrap();
        assert_eq!((d.steps[3].contract.as_str(), d.steps[3].value), ("P", 2));
        assert_eq!(swap.calldata().unwrap()[..4], crate::oracle::selector("swapXForY(uint256,uint256)"));
        assert!(d.action(words, &|_| None).is_ok(), "a swap names no contract");
        let LineKind::Call(words) = &d.steps[2].kind else { panic!() };
        let err = format!("{:#}", d.action(words, &|_| None).unwrap_err());
        assert!(err.contains("contract `P` is not deployed yet"), "{err}");
    }

    #[test]
    fn malformed_lines_name_the_line() {
        for (text, needle) in [
            (format!("{HEAD}approve Q a P 5\n"), "line 4"),
            (format!("{HEAD}approve X P P 5\n"), "unknown account `P`"),
            (format!("{HEAD}approve X a Q 5\n"), "unknown account `Q`"),
            (format!("{HEAD}seed P a 1\n"), "line 4"),
            (format!("{HEAD}contract a token\n"), "twice"),
            (format!("{HEAD}deploy Q a 1\n"), "`Q` is not a declared contract"),
            (
                "account a 0x00000000000000000000000000000000000000a1\ndeploy a a 1\n".to_owned(),
                "not a declared contract",
            ),
            (HEAD.to_owned(), "no transactions"),
        ] {
            let err = format!("{:#}", Deployments::parse(&text).unwrap_err());
            assert!(err.contains(needle), "{text}: {err}");
        }
        assert!(Deployments::is_multi(HEAD));
        assert!(!Deployments::is_multi("account a 0x00000000000000000000000000000000000000a1\n"));
    }
}
