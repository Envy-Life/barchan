//! Calls from an explicit sender (RFC 0003). `eth_call` simulates the call, so no sender key is needed.

use anyhow::Result;
use serde_json::json;

use super::{Node, Outcome};
use crate::codegen::caller::Address;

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
}
