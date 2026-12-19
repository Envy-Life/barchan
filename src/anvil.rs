//! A disposable, loopback-only Anvil node and the RFC 0001 call matrix.

use anyhow::{Context, Result, anyhow, bail};
use serde_json::{Value, json};
use std::net::TcpListener;
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

pub const VERSION: &str = "1.5.1";

pub struct Node {
    child: Child,
    url: String,
    agent: ureq::Agent,
}

impl Drop for Node {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Node {
    pub fn start(anvil: &Path) -> Result<Node> {
        let version = Command::new(anvil).arg("--version").output().with_context(|| format!("could not run {}", anvil.display()))?;
        let text = String::from_utf8_lossy(&version.stdout);
        if !text.lines().next().unwrap_or("").contains(&format!("{VERSION}-v{VERSION}")) {
            bail!("{} is not Anvil {VERSION}: {}", anvil.display(), text.lines().next().unwrap_or("?"));
        }
        // Reserve a free port, then hand it to Anvil.
        let port = TcpListener::bind("127.0.0.1:0")?.local_addr()?.port();
        let child = Command::new(anvil)
            .args(["--host", "127.0.0.1", "--port", &port.to_string(), "--hardfork", "cancun", "--silent", "--no-mining"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .context("could not start anvil")?;
        let agent = ureq::AgentBuilder::new().timeout(Duration::from_secs(10)).build();
        let mut node = Node { child, url: format!("http://127.0.0.1:{port}"), agent };
        let deadline = Instant::now() + Duration::from_secs(20);
        loop {
            if let Some(status) = node.child.try_wait()? {
                bail!("anvil exited early with {status}");
            }
            if node.rpc("eth_chainId", json!([])).is_ok() {
                break;
            }
            if Instant::now() > deadline {
                bail!("anvil did not answer on {}", node.url);
            }
            std::thread::sleep(Duration::from_millis(100));
        }
        Ok(node)
    }

    /// Returns `Ok(result)` or `Err(error object)` for a JSON-RPC error; transport failures are `Err` too.
    fn rpc_raw(&self, method: &str, params: Value) -> Result<std::result::Result<Value, Value>> {
        let body = json!({ "jsonrpc": "2.0", "id": 1, "method": method, "params": params });
        let resp: Value = self.agent.post(&self.url).send_json(body)?.into_json()?;
        Ok(match resp.get("error") {
            Some(e) => Err(e.clone()),
            None => Ok(resp.get("result").cloned().unwrap_or(Value::Null)),
        })
    }

    fn rpc(&self, method: &str, params: Value) -> Result<Value> {
        self.rpc_raw(method, params)?.map_err(|e| anyhow!("{method} failed: {e}"))
    }

    pub fn deploy(&self, creation: &[u8]) -> Result<(String, Vec<u8>)> {
        let from = self.rpc("eth_accounts", json!([]))?[0].as_str().context("anvil has no accounts")?.to_owned();
        let tx = self.rpc("eth_sendTransaction", json!([{ "from": from, "data": format!("0x{}", hex::encode(creation)) }]))?;
        self.rpc("evm_mine", json!([]))?;
        let receipt = self.rpc("eth_getTransactionReceipt", json!([tx]))?;
        if receipt["status"] != "0x1" {
            bail!("deployment failed: {receipt}");
        }
        let address = receipt["contractAddress"].as_str().context("no contract address")?.to_owned();
        let code = self.rpc("eth_getCode", json!([address, "latest"]))?;
        let code = hex::decode(code.as_str().unwrap_or("0x").trim_start_matches("0x"))?;
        Ok((address, code))
    }

    pub fn call(&self, to: &str, data: &[u8], value_wei: u64) -> Result<Outcome> {
        let from = self.rpc("eth_accounts", json!([]))?[0].as_str().unwrap_or_default().to_owned();
        let tx = json!({ "from": from, "to": to, "data": format!("0x{}", hex::encode(data)), "value": format!("0x{value_wei:x}") });
        Ok(match self.rpc_raw("eth_call", json!([tx, "latest"]))? {
            Ok(v) => Outcome::Returned(hex::decode(v.as_str().unwrap_or_default().trim_start_matches("0x"))?),
            Err(e) => {
                let message = e["message"].as_str().unwrap_or_default();
                if !message.contains("execution reverted") {
                    bail!("eth_call failed for a reason other than a revert: {e}");
                }
                let data = e["data"].as_str().unwrap_or("0x").trim_start_matches("0x");
                Outcome::Reverted(hex::decode(data)?)
            }
        })
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Returned(Vec<u8>),
    Reverted(Vec<u8>),
}

pub fn word(v: u128) -> [u8; 32] {
    let mut w = [0u8; 32];
    w[16..].copy_from_slice(&v.to_be_bytes());
    w
}
