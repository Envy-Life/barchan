//! Mined transactions from any sender, and creation that may fail (RFC 0006).
//!
//! Anvil signs for an impersonated account, so a sender can be any address, including ones that differ from
//! another only above bit 127. A failed creation is an outcome, not an error: constructor tests expect it.

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};

use super::{Mined, Node, parse_bytes, quantity, rpc_address};
use crate::address::Address;

/// What a sender is given beyond the value it sends, so that gas never limits a test: 10¹⁸ wei.
const SENDER_BALANCE: u64 = 1_000_000_000_000_000_000;

/// What a mined creation transaction did.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Created {
    /// The creation transaction's receipt.
    pub mined: Mined,
    /// The new contract's address. Anvil 1.5.1 reports none for a failed creation.
    pub address: Option<String>,
    /// The code installed at `address` after the block; empty without an address.
    pub code: Vec<u8>,
}

impl Node {
    /// The node's chain id.
    pub fn chain_id(&self) -> Result<u64> {
        quantity(&self.rpc("eth_chainId", json!([]))?)
    }

    /// The funded account that `deploy`, `call` and `transact` use.
    pub fn default_sender(&self) -> Address {
        rpc_address(&self.from).expect("eth_accounts returns addresses")
    }

    /// Mines one transaction from `from`, which need not be a node account. The node signs for it only for
    /// this transaction, and funds it for gas and `value_wei`. Checks that the receipt names `from`.
    fn mine_from(&self, from: &Address, to: Option<&str>, data: &[u8], value_wei: u64) -> Result<Value> {
        let sender = from.to_string();
        let balance = u128::from(SENDER_BALANCE) + u128::from(value_wei);
        self.rpc("anvil_setBalance", json!([sender, format!("0x{balance:x}")]))?;
        let impersonate = sender != self.from.to_ascii_lowercase();
        if impersonate {
            self.rpc("anvil_impersonateAccount", json!([sender]))?;
        }
        let receipt = self.mine(&sender, to, data, value_wei);
        let stopped =
            if impersonate { self.rpc("anvil_stopImpersonatingAccount", json!([sender])).map(drop) } else { Ok(()) };
        // A mining failure explains more than a failure to stop impersonating that follows it.
        let receipt = receipt?;
        stopped?;
        let named = receipt["from"].as_str().map(str::to_ascii_lowercase);
        if named.as_deref() != Some(sender.as_str()) {
            bail!("receipt of a transaction from {sender} names sender {}", receipt["from"]);
        }
        Ok(receipt)
    }

    /// Like `transact`, but `from` is the sender and so the callee's `caller()`.
    pub fn transact_from(&self, from: &Address, to: &str, data: &[u8], value_wei: u64) -> Result<Mined> {
        Mined::of(&self.mine_from(from, Some(to), data, value_wei)?, self.gas_limit(Some(to)))
    }

    /// Mines one creation transaction from `from` carrying `code` (creation bytecode with any constructor
    /// arguments appended) and `value_wei`. Returns the receipt and the installed code whether or not the
    /// creation succeeded.
    pub fn create_from(&self, from: &Address, code: &[u8], value_wei: u64) -> Result<Created> {
        let receipt = self.mine_from(from, None, code, value_wei)?;
        let mined = Mined::of(&receipt, self.gas_limit(None))?;
        let address = match &receipt["contractAddress"] {
            Value::Null => None,
            a => {
                let text = a.as_str().with_context(|| format!("creation {}: bad contract address {a}", mined.hash))?;
                Some(rpc_address(text)?.to_string())
            }
        };
        if mined.success != address.is_some() {
            bail!("creation {}: status and contract address disagree: {receipt}", mined.hash);
        }
        let code = match &address {
            Some(a) => {
                parse_bytes(&self.rpc("eth_getCode", json!([a, "latest"]))?).with_context(|| format!("code at {a}"))?
            }
            None => vec![],
        };
        Ok(Created { mined, address, code })
    }
}
