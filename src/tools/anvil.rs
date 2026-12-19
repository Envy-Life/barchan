//! A disposable, loopback-only Anvil node.

use std::net::TcpListener;
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

use anyhow::{Context, Result, anyhow, bail};
use serde_json::{Value, json};

pub const VERSION: &str = "1.5.1";

/// Anvil's default chain id, which tells our node apart from another server on the same port.
const CHAIN_ID: &str = "0x7a69";
const START_ATTEMPTS: usize = 3;

/// A running node. Dropping it kills the process.
pub struct Node {
    child: Child,
    url: String,
    agent: ureq::Agent,
    /// The funded account that deploys and calls.
    from: String,
}

impl Drop for Node {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// What an `eth_call` did.
#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Returned(Vec<u8>),
    Reverted(Vec<u8>),
}

pub fn check_version(anvil: &Path) -> Result<()> {
    let out =
        Command::new(anvil).arg("--version").output().with_context(|| format!("could not run {}", anvil.display()))?;
    let text = String::from_utf8_lossy(&out.stdout);
    let first = text.lines().next().unwrap_or("?");
    if !out.status.success() || !first.contains(&format!("{VERSION}-v{VERSION}")) {
        bail!("{} is not Anvil {VERSION}: {first}", anvil.display());
    }
    Ok(())
}

impl Node {
    pub fn start(anvil: &Path) -> Result<Node> {
        check_version(anvil)?;
        let mut last = anyhow!("anvil did not start");
        // Another process can take the reserved port before Anvil binds it; then try another port.
        for _ in 0..START_ATTEMPTS {
            match Node::start_once(anvil) {
                Ok(node) => return Ok(node),
                Err(e) => last = e,
            }
        }
        Err(last)
    }

    fn start_once(anvil: &Path) -> Result<Node> {
        let port = TcpListener::bind("127.0.0.1:0")?.local_addr()?.port();
        let child = Command::new(anvil)
            .args([
                "--host",
                "127.0.0.1",
                "--port",
                &port.to_string(),
                "--hardfork",
                "cancun",
                "--silent",
                "--no-mining",
            ])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .context("could not start anvil")?;
        let agent = ureq::AgentBuilder::new().timeout(Duration::from_secs(10)).build();
        let mut node = Node { child, url: format!("http://127.0.0.1:{port}"), agent, from: String::new() };
        let deadline = Instant::now() + Duration::from_secs(20);
        let chain_id = loop {
            if let Some(status) = node.child.try_wait()? {
                bail!("anvil exited early with {status}");
            }
            if let Ok(id) = node.rpc("eth_chainId", json!([])) {
                break id;
            }
            if Instant::now() > deadline {
                bail!("anvil did not answer on {}", node.url);
            }
            std::thread::sleep(Duration::from_millis(100));
        };
        // The answer must come from our child, not from another server that won the port.
        if node.child.try_wait()?.is_some() || chain_id != CHAIN_ID {
            bail!("another server answered on {} (chain id {chain_id})", node.url);
        }
        node.from = node.rpc("eth_accounts", json!([]))?[0].as_str().context("anvil has no accounts")?.to_owned();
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

    /// Deploys creation code and returns the contract's address and installed runtime.
    pub fn deploy(&self, creation: &[u8]) -> Result<(String, Vec<u8>)> {
        let tx = self.rpc(
            "eth_sendTransaction",
            json!([{ "from": self.from, "data": format!("0x{}", hex::encode(creation)) }]),
        )?;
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
        let tx = json!({ "from": self.from, "to": to, "data": format!("0x{}", hex::encode(data)), "value": format!("0x{value_wei:x}") });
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
