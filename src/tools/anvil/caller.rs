//! Calls from an explicit sender (RFC 0003). `eth_call` simulates the call, so no sender key is needed.

use anyhow::{Context, Result, bail, ensure};
use serde_json::json;

use super::{Node, Outcome, parse_bytes};
use crate::address::Address;

impl Node {
    /// Like `Node::call`, but `from` is the sender and so the callee's `caller()`.
    pub fn call_from(&self, from: &Address, to: &str, data: &[u8], value_wei: u64) -> Result<Outcome> {
        self.eth_call(&from.to_string(), to, data, value_wei)
    }

    /// Sets the balance of `account`, so that a simulated call from it can carry value. Anvil refuses a
    /// value-bearing `eth_call` from an unfunded sender before the contract runs.
    pub fn fund(&self, account: &Address, wei: u64) -> Result<()> {
        self.rpc("anvil_setBalance", json!([account.to_string(), format!("0x{wei:x}")]))?;
        Ok(())
    }

    /// Records the whole chain state, for `restore`.
    pub fn snapshot(&self) -> Result<String> {
        let id = self.rpc("evm_snapshot", json!([]))?;
        Ok(id.as_str().with_context(|| format!("evm_snapshot returned {id}"))?.to_owned())
    }

    /// Returns to a snapshot, which it consumes, so that isolated runs can share one node.
    pub fn restore(&self, snapshot: &str) -> Result<()> {
        let restored = self.rpc("evm_revert", json!([snapshot]))?;
        ensure!(restored == true, "evm_revert to {snapshot} returned {restored}");
        Ok(())
    }

    /// The balance of `account`, in wei.
    pub fn balance(&self, account: &Address) -> Result<u128> {
        let v = self.rpc("eth_getBalance", json!([account.to_string(), "latest"]))?;
        let Some(digits) = v.as_str().and_then(|s| s.strip_prefix("0x")) else { bail!("not a balance: {v}") };
        u128::from_str_radix(digits, 16).with_context(|| format!("not a balance: {v}"))
    }

    /// The code at `account`, empty if it has none.
    pub fn code(&self, account: &Address) -> Result<Vec<u8>> {
        parse_bytes(&self.rpc("eth_getCode", json!([account.to_string(), "latest"]))?)
    }

    /// Replaces the code at `account` without a transaction. Its storage, balance and nonce stay.
    pub fn set_code(&self, account: &Address, code: &[u8]) -> Result<()> {
        self.rpc("anvil_setCode", json!([account.to_string(), format!("0x{}", hex::encode(code))]))?;
        ensure!(self.code(account)? == code, "{account} does not hold the new code");
        Ok(())
    }
}
