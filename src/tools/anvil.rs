//! A disposable, loopback-only Anvil node.

use std::collections::BTreeSet;
use std::fmt::{self, Write as _};
use std::io::ErrorKind;
use std::io::Read as _;
use std::marker::PhantomData;
use std::net::TcpListener;
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

use anyhow::{Context, Result, anyhow, bail};
use serde::de::{self, Deserialize, Deserializer, IgnoredAny, MapAccess, SeqAccess, Visitor};
use serde_json::{Value, json};

use super::VersionCache;
use crate::address::Address;
use crate::codegen::abi;

mod caller;
mod calls;
mod tx;

pub use calls::{Changes, Creation, Executed, Halt, Inside};

pub const VERSION: &str = "1.5.1";

/// Anvil's default chain id, which tells our node apart from another server on the same port.
const CHAIN_ID: &str = "0x7a69";
const START_ATTEMPTS: usize = 3;
/// Explicit gas for mined calls, so Anvil never estimates (and rejects) a deliberately reverting one. Tests
/// rely on this exact amount to tell a mined call from an `eth_call`.
const TX_GAS: u64 = 1_000_000;
/// Explicit gas for mined creations: enough for RFC 0018's unoptimized Solidity reference pool, whose code
/// deposit alone exceeds `TX_GAS`.
const CREATE_GAS: u64 = 10_000_000;
const RECEIPT_WAIT: Duration = Duration::from_secs(5);
const POLL_INTERVAL: Duration = Duration::from_millis(5);
const RPC_BATCH_LIMIT: usize = 512;
/// Number of contract deployments grouped per JSON-RPC batch; any transactions that spill past one
/// block's gas limit are mined in subsequent blocks by `deploy_batch`.
const DEPLOY_BATCH_LIMIT: usize = 64;

static VERSION_CACHE: VersionCache = VersionCache::new();

/// One read-only query in a JSON-RPC batch (`Node::read_batch`).
pub enum ReadQuery<'a> {
    Call { to: &'a str, data: &'a [u8], value_wei: u64 },
    Storage { address: &'a str, slot: [u8; 32] },
}

/// The response to one [`ReadQuery`], in the same order.
pub enum ReadAnswer {
    Call(Outcome),
    Storage([u8; 32]),
}

/// Execution that failed and left no gas, as a loop without an end, an `INVALID` or a stack error does. It is an error
/// here because it is not a revert; a caller that compares failures can downcast to it.
#[derive(Debug)]
pub struct OutOfGas {
    /// The transaction, unless this was an `eth_call`.
    pub mined: Option<Mined>,
    why: String,
}

impl fmt::Display for OutOfGas {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.why)
    }
}

impl std::error::Error for OutOfGas {}

/// Anvil's names for the ways in which the EVM ends a call and takes all of its gas, besides those that name the gas.
const HALTS: [&str; 8] = [
    "InvalidFEOpcode",
    "OpcodeNotFound",
    "NotActivated",
    "InvalidJump",
    "StackUnderflow",
    "StackOverflow",
    "OutOfOffset",
    "CreateInitCodeSizeLimit",
];

/// A running node. Dropping it kills the process.
pub struct Node {
    child: Child,
    url: String,
    agent: ureq::Agent,
    /// The funded account that deploys and calls.
    from: String,
    /// The gas of each mined call.
    call_gas: u64,
    /// Keeps the port from other nodes of ours, in this process or another (`reserve_port`).
    _claim: Option<TcpListener>,
}

impl Drop for Node {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// What a mined transaction did.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mined {
    pub hash: String,
    /// Receipt status 1.
    pub success: bool,
    /// Gas consumed by the transaction, from the receipt's `gasUsed`.
    pub gas_used: u64,
    /// What the sender paid for that gas, in wei.
    pub fee: u128,
    /// The receipt's logs in emission order. A failed transaction has none.
    pub logs: Vec<Log>,
}

/// One log entry of a receipt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Log {
    /// The emitting contract.
    pub address: Address,
    /// Topic 0, usually the event signature hash, then any indexed fields.
    pub topics: Vec<[u8; 32]>,
    /// The data bytes: the non-indexed fields.
    pub data: Vec<u8>,
}

impl Mined {
    /// Reads the hash, status, gas used and logs of a receipt.
    fn of(receipt: &Value) -> Result<Mined> {
        let hash = receipt["transactionHash"].as_str().with_context(|| format!("receipt has no hash: {receipt}"))?;
        let success = match receipt["status"].as_str() {
            Some("0x1") => true,
            Some("0x0") => false,
            _ => bail!("receipt for {hash} has no status: {receipt}"),
        };
        let gas_used =
            quantity(&receipt["gasUsed"]).with_context(|| format!("receipt for {hash} has no gasUsed: {receipt}"))?;
        let price = quantity(&receipt["effectiveGasPrice"])
            .with_context(|| format!("receipt for {hash} has no effectiveGasPrice: {receipt}"))?;
        let fee = u128::from(gas_used) * u128::from(price);
        let logs = receipt["logs"].as_array().with_context(|| format!("receipt for {hash} has no logs array"))?;
        let logs =
            logs.iter().map(Log::of).collect::<Result<Vec<Log>>>().with_context(|| format!("receipt for {hash}"))?;
        Ok(Mined { hash: hash.to_owned(), success, gas_used, fee, logs })
    }
}

impl Log {
    fn of(v: &Value) -> Result<Log> {
        let address = v["address"].as_str().with_context(|| format!("log has no address: {v}"))?;
        let address = rpc_address(address).context("log address")?;
        let topics = v["topics"].as_array().with_context(|| format!("log has no topics: {v}"))?;
        let topics = topics.iter().map(parse_word).collect::<Result<Vec<_>>>()?;
        Ok(Log { address, topics, data: parse_bytes(&v["data"])? })
    }
}

/// One SSTORE that a transaction executed, from its opcode trace, whether or not it was later reverted.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Store {
    pub slot: [u8; 32],
    pub value: [u8; 32],
}

/// One SSTORE that a transaction committed, with the account whose storage it wrote.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Committed {
    /// The account whose storage the SSTORE wrote, or `None` for the transaction's own target or created
    /// contract, which the trace does not name.
    pub owner: Option<Address>,
    pub store: Store,
}

/// What a mined transaction executed, from its opcode trace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Trace {
    /// Every SSTORE in execution order, including any that a revert rolled back.
    pub stores: Vec<Store>,
    /// Every SSTORE that the transaction committed, in execution order, with the account it wrote (RFC 0018).
    /// A store in a frame that reverted, or in any frame of a failed transaction, is absent.
    pub committed: Vec<Committed>,
    /// Every account that a call offered wei, a contract created or a SELFDESTRUCT named, even in a frame that
    /// reverted. Only these can gain wei from the transaction besides its own target.
    pub payees: BTreeSet<Address>,
    /// Whether it called or created a contract, so that a frame other than the outermost one may have failed.
    pub calls: bool,
    /// Whether execution ended in a revert or other failure.
    pub failed: bool,
    /// The return data, or the revert data of a failed transaction.
    pub output: Vec<u8>,
}

/// What an `eth_call` did.
#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Returned(Vec<u8>),
    Reverted(Vec<u8>),
}

pub fn check_version(anvil: &Path) -> Result<()> {
    VERSION_CACHE.check(anvil, |p| {
        let out =
            Command::new(p).arg("--version").output().with_context(|| format!("could not run {}", p.display()))?;
        let text = String::from_utf8_lossy(&out.stdout);
        let first = text.lines().next().unwrap_or("?");
        if !out.status.success() || !first.contains(&format!("{VERSION}-v{VERSION}")) {
            bail!("{} is not Anvil {VERSION}: {first}", p.display());
        }
        Ok(())
    })
}

/// A free port, and a claim on it. Anvil must bind the port itself, so it is free again until then, and another process
/// can be given it too. Both would then talk to the node that won. The claim is the same port of another loopback
/// address, which Anvil does not use. A system without that address goes without.
fn reserve_port() -> Result<(u16, Option<TcpListener>)> {
    let port = TcpListener::bind("127.0.0.1:0")?.local_addr()?.port();
    Ok((port, claim_port(port)?))
}

fn claim_port(port: u16) -> Result<Option<TcpListener>> {
    match TcpListener::bind(("127.0.0.2", port)) {
        Ok(claim) => Ok(Some(claim)),
        Err(e) if e.kind() == ErrorKind::AddrInUse => Err(e).with_context(|| format!("port {port} is taken")),
        Err(_) => Ok(None),
    }
}

impl Node {
    pub fn start(anvil: &Path) -> Result<Node> {
        Self::start_with(anvil, &["--steps-tracing"])
    }

    /// Like `start`, but time depends on nothing outside the node: the first block has the timestamp `genesis`, and each
    /// later one is a second after the one before it. A snapshot restores the time too. Gas is free, so its price does
    /// not depend on the gas that earlier blocks used.
    pub fn start_at(anvil: &Path, genesis: u64) -> Result<Node> {
        let flags = ["--steps-tracing", "--timestamp", &genesis.to_string(), "--block-base-fee-per-gas", "0"];
        let node = Self::start_with(anvil, &flags)?;
        node.rpc("anvil_setBlockTimestampInterval", json!([1]))?;
        Ok(node)
    }

    /// Starts a node without `--steps-tracing` for pure and word-vector call matrices that never request
    /// opcode traces.
    pub fn start_without_tracing(anvil: &Path) -> Result<Node> {
        Self::start_with(anvil, &[])
    }

    /// Gives each later mined call `gas` instead of `TX_GAS`.
    pub fn set_call_gas(&mut self, gas: u64) {
        self.call_gas = gas;
    }

    /// Returns the loopback JSON-RPC URL (`http://127.0.0.1:<port>`) for this running node.
    pub fn url(&self) -> &str {
        &self.url
    }

    fn start_with(anvil: &Path, flags: &[&str]) -> Result<Node> {
        check_version(anvil)?;
        let mut last = anyhow!("anvil did not start");
        // Another process can take the reserved port before Anvil binds it; then try another port.
        for _ in 0..START_ATTEMPTS {
            match Node::start_once(anvil, flags) {
                Ok(node) => return Ok(node),
                Err(e) => last = e,
            }
        }
        Err(last)
    }

    fn start_once(anvil: &Path, flags: &[&str]) -> Result<Node> {
        let (port, claim) = reserve_port()?;
        let port_str = port.to_string();
        let mut args =
            vec!["--host", "127.0.0.1", "--port", &port_str, "--hardfork", "cancun", "--silent", "--no-mining"];
        // Without `--steps-tracing`, debug_traceTransaction returns no opcode steps and an SSTORE scan sees nothing.
        args.extend(flags);
        let child = Command::new(anvil)
            .args(&args)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .context("could not start anvil")?;
        let agent = ureq::AgentBuilder::new().timeout(Duration::from_secs(30)).build();
        let mut node = Node {
            child,
            url: format!("http://127.0.0.1:{port}"),
            agent,
            from: String::new(),
            call_gas: TX_GAS,
            _claim: claim,
        };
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
            std::thread::sleep(POLL_INTERVAL);
        };
        // The answer must come from our child, not from another server that won the port.
        if node.child.try_wait()?.is_some() || chain_id != CHAIN_ID {
            bail!("another server answered on {} (chain id {chain_id})", node.url);
        }
        node.from = node.rpc("eth_accounts", json!([]))?[0].as_str().context("anvil has no accounts")?.to_owned();
        Ok(node)
    }

    /// Sends the JSON-RPC text `request` and returns the whole response. A trace runs to megabytes, and parsing it from
    /// memory takes a fraction of the time that a reader does.
    fn post(&self, request: &str) -> Result<Vec<u8>> {
        let mut body = vec![];
        let response = self.agent.post(&self.url).set("Content-Type", "application/json").send_string(request)?;
        response.into_reader().read_to_end(&mut body)?;
        Ok(body)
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

    /// Sends a batch of JSON-RPC requests and returns each decoded `result` (or raw `error`) in request order.
    fn rpc_batch<T: for<'de> Deserialize<'de>>(
        &self,
        body: &str,
        count: usize,
    ) -> Result<Vec<std::result::Result<Option<T>, Value>>> {
        let resp = self.agent.post(&self.url).set("Content-Type", "application/json").send_string(body)?;
        let items: Vec<BatchItem<T>> = resp.into_json().context("JSON-RPC batch returned invalid JSON")?;
        if items.len() != count {
            bail!("JSON-RPC batch returned {} responses for {} requests", items.len(), count);
        }
        let mut ordered: Vec<Option<std::result::Result<Option<T>, Value>>> = (0..count).map(|_| None).collect();
        for item in items {
            if item.id >= count {
                bail!("invalid JSON-RPC batch response id {}", item.id);
            }
            let parsed = match item.error {
                Some(e) if !e.is_null() => Err(e),
                _ => Ok(item.result),
            };
            if ordered[item.id].replace(parsed).is_some() {
                bail!("duplicate JSON-RPC batch response id {}", item.id);
            }
        }
        ordered
            .into_iter()
            .enumerate()
            .map(|(id, entry)| entry.with_context(|| format!("missing JSON-RPC batch response for id {id}")))
            .collect()
    }

    fn rpc(&self, method: &str, params: Value) -> Result<Value> {
        self.rpc_raw(method, params)?.map_err(|e| anyhow!("{method} failed: {e}"))
    }

    /// Executes a batch of read-only `eth_call` and `eth_getStorageAt` queries in order using JSON-RPC batching,
    /// bypassing intermediate `serde_json::Value` trees for both requests and responses.
    pub fn read_batch(&self, queries: &[ReadQuery<'_>]) -> Result<Vec<ReadAnswer>> {
        self.read_each(queries)?.into_iter().collect()
    }

    /// Like `read_batch`, but an `eth_call` that ends in anything but a return or a revert fails alone.
    pub fn read_each(&self, queries: &[ReadQuery<'_>]) -> Result<Vec<Result<ReadAnswer>>> {
        if queries.is_empty() {
            return Ok(vec![]);
        }
        let mut out = Vec::with_capacity(queries.len());
        let mut body = String::new();
        for chunk in queries.chunks(RPC_BATCH_LIMIT) {
            body.clear();
            body.push('[');
            for (id, q) in chunk.iter().enumerate() {
                if id > 0 {
                    body.push(',');
                }
                match q {
                    ReadQuery::Call { to, data, value_wei } => {
                        let _ = write!(
                            body,
                            r#"{{"jsonrpc":"2.0","id":{id},"method":"eth_call","params":[{{"from":"{}","to":"{to}","data":"0x{}","value":"0x{value_wei:x}"}},"latest"]}}"#,
                            self.from,
                            hex::encode(data)
                        );
                    }
                    ReadQuery::Storage { address, slot } => {
                        let _ = write!(
                            body,
                            r#"{{"jsonrpc":"2.0","id":{id},"method":"eth_getStorageAt","params":["{address}","0x{}","latest"]}}"#,
                            hex::encode(slot)
                        );
                    }
                }
            }
            body.push(']');
            let responses = self.rpc_batch::<String>(&body, chunk.len())?;
            for (q, resp) in chunk.iter().zip(responses) {
                match q {
                    ReadQuery::Call { .. } => {
                        let outcome = match resp {
                            Ok(Some(s)) => {
                                Ok(Outcome::Returned(parse_bytes_str(&s).context("eth_call returned no data")?))
                            }
                            Ok(None) => bail!("eth_call returned no data"),
                            Err(e) => parse_call_error(e),
                        };
                        out.push(outcome.map(ReadAnswer::Call));
                    }
                    ReadQuery::Storage { .. } => {
                        let s = resp
                            .map_err(|e| anyhow!("eth_getStorageAt failed: {e}"))?
                            .context("eth_getStorageAt returned no data")?;
                        out.push(Ok(ReadAnswer::Storage(parse_word_str(&s)?)));
                    }
                }
            }
        }
        Ok(out)
    }

    /// Executes a batch of `eth_call` queries from the default sender.
    pub fn call_batch(&self, to: &str, calls: &[(&[u8], u64)]) -> Result<Vec<Outcome>> {
        let queries: Vec<ReadQuery<'_>> =
            calls.iter().map(|&(data, value_wei)| ReadQuery::Call { to, data, value_wei }).collect();
        self.read_batch(&queries)?
            .into_iter()
            .map(|a| match a {
                ReadAnswer::Call(o) => Ok(o),
                ReadAnswer::Storage(_) => unreachable!("only call queries were sent"),
            })
            .collect()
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

    /// Deploys multiple creation bytecodes in batched JSON-RPC rounds, returning each contract's
    /// `(address, installed_runtime)` in input order.
    pub fn deploy_batch(&self, creations: &[&[u8]]) -> Result<Vec<(String, Vec<u8>)>> {
        if creations.is_empty() {
            return Ok(vec![]);
        }
        if creations.len() == 1 {
            let (addr, installed) = self.deploy(creations[0])?;
            if installed.is_empty() {
                bail!("deployed contract at {addr} has empty runtime code");
            }
            return Ok(vec![(addr, installed)]);
        }

        let mut next_nonce = quantity(&self.rpc("eth_getTransactionCount", json!([self.from, "pending"]))?)?;
        let mut out = Vec::with_capacity(creations.len());
        let mut body = String::new();

        for chunk in creations.chunks(DEPLOY_BATCH_LIMIT) {
            body.clear();
            body.push('[');
            for (id, creation) in chunk.iter().enumerate() {
                if id > 0 {
                    body.push(',');
                }
                let nonce = next_nonce;
                next_nonce += 1;
                let _ = write!(
                    body,
                    r#"{{"jsonrpc":"2.0","id":{id},"method":"eth_sendTransaction","params":[{{"from":"{}","nonce":"0x{nonce:x}","gas":"0x{CREATE_GAS:x}","data":"0x{}"}}]}}"#,
                    self.from,
                    hex::encode(creation)
                );
            }
            body.push(']');
            let tx_resps = self.rpc_batch::<String>(&body, chunk.len())?;
            let mut hashes = Vec::with_capacity(chunk.len());
            for resp in tx_resps {
                let hash = resp
                    .map_err(|e| anyhow!("eth_sendTransaction failed: {e}"))?
                    .context("eth_sendTransaction returned no hash")?;
                if !is_hex_word(&hash) {
                    bail!("bad transaction hash {hash}");
                }
                hashes.push(hash);
            }

            self.rpc("evm_mine", json!([]))?;

            let mut addresses: Vec<Option<String>> = vec![None; hashes.len()];
            for attempt in 0..=hashes.len() {
                let pending: Vec<usize> =
                    addresses.iter().enumerate().filter_map(|(i, a)| a.is_none().then_some(i)).collect();
                if pending.is_empty() {
                    break;
                }
                if attempt > 0 {
                    self.rpc("evm_mine", json!([]))?;
                }
                body.clear();
                body.push('[');
                for (req_id, &idx) in pending.iter().enumerate() {
                    if req_id > 0 {
                        body.push(',');
                    }
                    let _ = write!(
                        body,
                        r#"{{"jsonrpc":"2.0","id":{req_id},"method":"eth_getTransactionReceipt","params":["{}"]}}"#,
                        hashes[idx]
                    );
                }
                body.push(']');
                let receipt_resps = self.rpc_batch::<Value>(&body, pending.len())?;
                for (&idx, resp) in pending.iter().zip(receipt_resps) {
                    let Some(receipt) = resp.map_err(|e| anyhow!("eth_getTransactionReceipt failed: {e}"))? else {
                        continue;
                    };
                    if receipt.is_null() {
                        continue;
                    }
                    if receipt["status"] != "0x1" {
                        bail!("deployment failed: {receipt}");
                    }
                    let addr = receipt["contractAddress"].as_str().context("no contract address")?.to_owned();
                    addresses[idx] = Some(addr);
                }
            }
            let addresses: Vec<String> = addresses
                .into_iter()
                .zip(&hashes)
                .map(|(a, h)| a.with_context(|| format!("missing deployment receipt for {h}")))
                .collect::<Result<_>>()?;

            body.clear();
            body.push('[');
            for (id, addr) in addresses.iter().enumerate() {
                if id > 0 {
                    body.push(',');
                }
                let _ = write!(
                    body,
                    r#"{{"jsonrpc":"2.0","id":{id},"method":"eth_getCode","params":["{addr}","latest"]}}"#
                );
            }
            body.push(']');
            let code_resps = self.rpc_batch::<String>(&body, addresses.len())?;
            for (addr, resp) in addresses.into_iter().zip(code_resps) {
                let code_hex =
                    resp.map_err(|e| anyhow!("eth_getCode failed: {e}"))?.context("eth_getCode returned no data")?;
                let installed = parse_bytes_str(&code_hex).context("eth_getCode returned invalid hex")?;
                if installed.is_empty() {
                    bail!("deployed contract at {addr} has empty runtime code");
                }
                out.push((addr, installed));
            }
        }
        Ok(out)
    }

    pub fn call(&self, to: &str, data: &[u8], value_wei: u64) -> Result<Outcome> {
        self.eth_call(&self.from, to, data, value_wei)
    }

    /// Simulates a call from `from`. Any RPC error other than a revert is an error, not an outcome.
    fn eth_call(&self, from: &str, to: &str, data: &[u8], value_wei: u64) -> Result<Outcome> {
        let tx = json!({ "from": from, "to": to, "data": format!("0x{}", hex::encode(data)), "value": format!("0x{value_wei:x}") });
        parse_call_outcome(self.rpc_raw("eth_call", json!([tx, "latest"]))?)
    }

    /// Sends one transaction from the funded account with explicit gas, mines exactly it in a new block and
    /// returns its receipt status. A missing receipt, an RPC error or an out-of-gas failure is an error.
    pub fn transact(&self, to: &str, data: &[u8], value_wei: u64) -> Result<Mined> {
        let receipt = self.mine(&self.from, Some(to), data, value_wei)?;
        Mined::of(&receipt)
    }

    /// Sends one transaction from `from` (to `to`, or a creation when `None`) with explicit gas and mines
    /// exactly it in a new block. Returns its receipt. Fails unless the receipt is from that block, the block
    /// holds only it and the transaction left gas unused: an out-of-gas failure is not a revert.
    fn mine(&self, from: &str, to: Option<&str>, data: &[u8], value_wei: u64) -> Result<Value> {
        let block = self.block_number()?;
        let gas = if to.is_some() { self.call_gas } else { CREATE_GAS };
        let mut tx = json!({
            "from": from, "data": format!("0x{}", hex::encode(data)),
            "value": format!("0x{value_wei:x}"), "gas": format!("0x{gas:x}"),
        });
        if let Some(to) = to {
            tx["to"] = to.into();
        }
        let hash = self.rpc("eth_sendTransaction", json!([tx]))?;
        let hash = hash.as_str().filter(|h| is_hex_word(h)).with_context(|| format!("bad transaction hash {hash}"))?;
        self.rpc("evm_mine", json!([]))?;
        let deadline = Instant::now() + RECEIPT_WAIT;
        let receipt = loop {
            let r = self.rpc("eth_getTransactionReceipt", json!([hash]))?;
            if !r.is_null() {
                break r;
            }
            if Instant::now() > deadline {
                bail!("no receipt for {hash} within {RECEIPT_WAIT:?}");
            }
            std::thread::sleep(POLL_INTERVAL);
        };
        if receipt["transactionHash"] != hash || quantity(&receipt["blockNumber"])? != block + 1 {
            bail!("receipt for {hash} is not from the next block: {receipt}");
        }
        let mined = self.rpc("eth_getBlockByNumber", json!([format!("0x{:x}", block + 1), false]))?;
        if mined["transactions"] != json!([hash]) {
            bail!("block {} holds other transactions than {hash}: {}", block + 1, mined["transactions"]);
        }
        if quantity(&receipt["gasUsed"])? >= gas {
            let why = format!("{hash} used all {gas} gas; an out-of-gas failure is not a revert");
            return Err(OutOfGas { mined: Some(Mined::of(&receipt)?), why }.into());
        }
        Ok(receipt)
    }

    /// The opcode trace of a mined transaction. Fails on an empty trace, which would hide every SSTORE.
    pub fn trace(&self, hash: &str) -> Result<Trace> {
        let req = format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"debug_traceTransaction","params":["{hash}",{{"disableMemory":true,"disableStorage":true}}]}}"#
        );
        let body = self.post(&req)?;
        let env: TraceEnvelope = serde_json::from_slice(&body)
            .with_context(|| format!("invalid JSON from debug_traceTransaction for {hash}"))?;
        if let Some(e) = env.error {
            bail!("debug_traceTransaction failed: {e}");
        }
        let t = env.result.with_context(|| format!("no trace result for {hash}"))?;
        if t.struct_logs.is_empty() {
            bail!("no opcode trace for {hash}");
        }
        let output =
            parse_bytes_str(&t.return_value).with_context(|| format!("trace of {hash} has no return value"))?;
        let mut stores = vec![];
        for step in t.struct_logs.iter().filter(|s| s.op == TraceOp::Sstore) {
            // The stack lists the top last: the slot is on top, the value below it.
            let [.., value, slot] = step.stack.as_slice() else { bail!("short SSTORE stack in {hash}") };
            stores.push(Store { slot: *slot, value: *value });
        }
        let committed =
            if t.failed { vec![] } else { committed(&t.struct_logs).with_context(|| format!("trace of {hash}"))? };
        let payees = payees(&t.struct_logs).with_context(|| format!("trace of {hash}"))?;
        let calls = t.struct_logs.iter().any(|s| matches!(s.op, TraceOp::Call | TraceOp::KeepFrame | TraceOp::Create));
        Ok(Trace { stores, committed, payees, calls, failed: t.failed, output })
    }

    /// The raw word in `slot` of `address` at the latest block.
    pub fn storage_at(&self, address: &str, slot: u64) -> Result<[u8; 32]> {
        self.storage_word(address, &abi::word(slot.into()))
    }

    /// The raw word at a full 32-byte `slot`, such as a mapping entry, of `address` at the latest block.
    pub fn storage_word(&self, address: &str, slot: &[u8; 32]) -> Result<[u8; 32]> {
        parse_word(&self.rpc("eth_getStorageAt", json!([address, hex_word(slot), "latest"]))?)
    }

    /// Overwrites `slot` of `address` without a transaction, to seed an isolated test state.
    pub fn set_storage_at(&self, address: &str, slot: u64, word: [u8; 32]) -> Result<()> {
        self.set_storage_word(address, &abi::word(slot.into()), word)
    }

    /// Overwrites the full 32-byte `slot` of `address` without a transaction.
    pub fn set_storage_word(&self, address: &str, slot: &[u8; 32], word: [u8; 32]) -> Result<()> {
        let ok = self.rpc("anvil_setStorageAt", json!([address, hex_word(slot), hex_word(&word)]))?;
        if ok != true {
            bail!("anvil_setStorageAt returned {ok}");
        }
        if self.storage_word(address, slot)? != word {
            bail!("slot {} of {address} does not hold the seeded word", hex_word(slot));
        }
        Ok(())
    }

    fn block_number(&self) -> Result<u64> {
        quantity(&self.rpc("eth_blockNumber", json!([]))?)
    }
}

/// Fetches the deployed runtime bytecode at `address` from `rpc_url` via `eth_getCode(address, "latest")`.
///
/// Validates `address` as a `0x`-prefixed 40-hex EVM address (accepting lowercase or EIP-55 mixed case)
/// before contacting the RPC endpoint.
pub fn eth_get_code(rpc_url: &str, address: &str) -> Result<Vec<u8>> {
    if !address.starts_with("0x") {
        bail!("invalid EVM address `{address}`: must start with `0x`");
    }
    let parsed = rpc_address(address).with_context(|| format!("invalid EVM address `{address}`"))?;
    let canonical_addr = parsed.to_string();
    let agent = ureq::AgentBuilder::new().timeout(Duration::from_secs(15)).build();
    let body = json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "eth_getCode",
        "params": [canonical_addr, "latest"],
    });
    let resp: Value = agent
        .post(rpc_url)
        .send_json(body)
        .with_context(|| format!("JSON-RPC `eth_getCode` request to {rpc_url} failed"))?
        .into_json()
        .with_context(|| format!("invalid JSON response from {rpc_url}"))?;
    if let Some(err) = resp.get("error")
        && !err.is_null()
    {
        bail!("eth_getCode failed on {rpc_url}: {err}");
    }
    let hex_str = resp
        .get("result")
        .and_then(Value::as_str)
        .with_context(|| format!("eth_getCode on {rpc_url} returned no hex string: {resp}"))?;
    let body_hex = hex_str
        .strip_prefix("0x")
        .with_context(|| format!("eth_getCode on {rpc_url} returned unprefixed hex `{hex_str}`"))?;
    hex::decode(body_hex).with_context(|| format!("eth_getCode on {rpc_url} returned invalid hex `{hex_str}`"))
}

/// A call frame of a trace: whose storage it writes, and the stores it and its returned children made.
struct Frame {
    owner: Owner,
    /// Whether a CREATE or CREATE2 started it.
    creation: bool,
    stores: Vec<(Owner, Store)>,
}

/// Whose storage a frame writes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Owner {
    Top,
    Account(Address),
    /// The contract that a running CREATE or CREATE2 makes, whose address the trace gives only at its end.
    Created,
}

struct BatchItem<T> {
    id: usize,
    result: Option<T>,
    error: Option<Value>,
}

impl<'de, T: Deserialize<'de>> Deserialize<'de> for BatchItem<T> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
        enum Field {
            Id,
            Result,
            Error,
            Ignore,
        }
        impl<'de> Deserialize<'de> for Field {
            fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
                struct FV;
                impl Visitor<'_> for FV {
                    type Value = Field;
                    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                        f.write_str("a field name")
                    }
                    fn visit_str<E: de::Error>(self, v: &str) -> std::result::Result<Field, E> {
                        Ok(match v {
                            "id" => Field::Id,
                            "result" => Field::Result,
                            "error" => Field::Error,
                            _ => Field::Ignore,
                        })
                    }
                }
                d.deserialize_identifier(FV)
            }
        }
        struct V<T>(PhantomData<T>);
        impl<'de, T: Deserialize<'de>> Visitor<'de> for V<T> {
            type Value = BatchItem<T>;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a JSON-RPC batch response object")
            }
            fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> std::result::Result<BatchItem<T>, M::Error> {
                let (mut id, mut result, mut error) = (None, None, None);
                while let Some(key) = map.next_key::<Field>()? {
                    match key {
                        Field::Id => id = Some(map.next_value()?),
                        Field::Result => result = map.next_value()?,
                        Field::Error => error = map.next_value()?,
                        Field::Ignore => {
                            let _: IgnoredAny = map.next_value()?;
                        }
                    }
                }
                Ok(BatchItem { id: id.ok_or_else(|| de::Error::missing_field("id"))?, result, error })
            }
        }
        deserializer.deserialize_map(V(PhantomData))
    }
}

struct TraceEnvelope {
    result: Option<RawTrace>,
    error: Option<Value>,
}

impl<'de> Deserialize<'de> for TraceEnvelope {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
        enum Field {
            Result,
            Error,
            Ignore,
        }
        impl<'de> Deserialize<'de> for Field {
            fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
                struct FV;
                impl Visitor<'_> for FV {
                    type Value = Field;
                    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                        f.write_str("a field name")
                    }
                    fn visit_str<E: de::Error>(self, v: &str) -> std::result::Result<Field, E> {
                        Ok(match v {
                            "result" => Field::Result,
                            "error" => Field::Error,
                            _ => Field::Ignore,
                        })
                    }
                }
                d.deserialize_identifier(FV)
            }
        }
        struct V;
        impl<'de> Visitor<'de> for V {
            type Value = TraceEnvelope;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a JSON-RPC trace response")
            }
            fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> std::result::Result<TraceEnvelope, M::Error> {
                let (mut result, mut error) = (None, None);
                while let Some(key) = map.next_key::<Field>()? {
                    match key {
                        Field::Result => result = map.next_value()?,
                        Field::Error => error = map.next_value()?,
                        Field::Ignore => {
                            let _: IgnoredAny = map.next_value()?;
                        }
                    }
                }
                Ok(TraceEnvelope { result, error })
            }
        }
        deserializer.deserialize_map(V)
    }
}

struct RawTrace {
    failed: bool,
    return_value: String,
    struct_logs: Vec<RawStep>,
}

impl<'de> Deserialize<'de> for RawTrace {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
        enum Field {
            Failed,
            ReturnValue,
            StructLogs,
            Ignore,
        }
        impl<'de> Deserialize<'de> for Field {
            fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
                struct FV;
                impl Visitor<'_> for FV {
                    type Value = Field;
                    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                        f.write_str("a field name")
                    }
                    fn visit_str<E: de::Error>(self, v: &str) -> std::result::Result<Field, E> {
                        Ok(match v {
                            "failed" => Field::Failed,
                            "returnValue" => Field::ReturnValue,
                            "structLogs" => Field::StructLogs,
                            _ => Field::Ignore,
                        })
                    }
                }
                d.deserialize_identifier(FV)
            }
        }
        struct V;
        impl<'de> Visitor<'de> for V {
            type Value = RawTrace;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a debug_traceTransaction result")
            }
            fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> std::result::Result<RawTrace, M::Error> {
                let (mut failed, mut return_value, mut struct_logs) = (None, None, None);
                while let Some(key) = map.next_key::<Field>()? {
                    match key {
                        Field::Failed => failed = Some(map.next_value()?),
                        Field::ReturnValue => return_value = Some(map.next_value()?),
                        Field::StructLogs => struct_logs = Some(map.next_value()?),
                        Field::Ignore => {
                            let _: IgnoredAny = map.next_value()?;
                        }
                    }
                }
                Ok(RawTrace {
                    failed: failed.ok_or_else(|| de::Error::missing_field("failed"))?,
                    return_value: return_value.ok_or_else(|| de::Error::missing_field("returnValue"))?,
                    struct_logs: struct_logs.ok_or_else(|| de::Error::missing_field("structLogs"))?,
                })
            }
        }
        deserializer.deserialize_map(V)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TraceOp {
    Sstore,
    Call,
    KeepFrame,
    Create,
    SelfDestruct,
    Other,
}

impl TraceOp {
    fn parse(s: &str) -> Self {
        match s {
            "SSTORE" => Self::Sstore,
            "CALL" => Self::Call,
            "CALLCODE" | "DELEGATECALL" | "STATICCALL" => Self::KeepFrame,
            "CREATE" | "CREATE2" => Self::Create,
            "SELFDESTRUCT" => Self::SelfDestruct,
            _ => Self::Other,
        }
    }
}

impl<'de> Deserialize<'de> for TraceOp {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
        struct V;
        impl Visitor<'_> for V {
            type Value = TraceOp;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("an opcode string")
            }
            fn visit_str<E: de::Error>(self, v: &str) -> std::result::Result<TraceOp, E> {
                Ok(TraceOp::parse(v))
            }
        }
        deserializer.deserialize_str(V)
    }
}

struct StackWord([u8; 32]);

impl<'de> Deserialize<'de> for StackWord {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
        struct V;
        impl Visitor<'_> for V {
            type Value = StackWord;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a hex EVM stack word")
            }
            fn visit_str<E: de::Error>(self, v: &str) -> std::result::Result<StackWord, E> {
                parse_word_str(v).map(StackWord).map_err(de::Error::custom)
            }
        }
        deserializer.deserialize_str(V)
    }
}

struct RawStep {
    op: TraceOp,
    depth: u64,
    stack: Vec<[u8; 32]>,
}

impl<'de> Deserialize<'de> for RawStep {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
        struct StackVec(Vec<[u8; 32]>);
        impl<'de> Deserialize<'de> for StackVec {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
                struct V;
                impl<'de> Visitor<'de> for V {
                    type Value = StackVec;
                    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                        f.write_str("an EVM stack array")
                    }
                    fn visit_seq<S: SeqAccess<'de>>(self, mut seq: S) -> std::result::Result<StackVec, S::Error> {
                        let mut out = Vec::with_capacity(seq.size_hint().unwrap_or(0));
                        while let Some(StackWord(w)) = seq.next_element()? {
                            out.push(w);
                        }
                        Ok(StackVec(out))
                    }
                }
                deserializer.deserialize_seq(V)
            }
        }
        enum Field {
            Op,
            Depth,
            Stack,
            Ignore,
        }
        impl<'de> Deserialize<'de> for Field {
            fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
                struct FV;
                impl Visitor<'_> for FV {
                    type Value = Field;
                    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                        f.write_str("a field name")
                    }
                    fn visit_str<E: de::Error>(self, v: &str) -> std::result::Result<Field, E> {
                        Ok(match v {
                            "op" => Field::Op,
                            "depth" => Field::Depth,
                            "stack" => Field::Stack,
                            _ => Field::Ignore,
                        })
                    }
                }
                d.deserialize_identifier(FV)
            }
        }
        struct V;
        impl<'de> Visitor<'de> for V {
            type Value = RawStep;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a structLog step")
            }
            fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> std::result::Result<RawStep, M::Error> {
                let (mut op, mut depth, mut stack) = (None, None, None);
                while let Some(key) = map.next_key::<Field>()? {
                    match key {
                        Field::Op => op = Some(map.next_value()?),
                        Field::Depth => depth = Some(map.next_value()?),
                        Field::Stack => stack = Some(map.next_value::<StackVec>()?.0),
                        Field::Ignore => {
                            let _: IgnoredAny = map.next_value()?;
                        }
                    }
                }
                Ok(RawStep {
                    op: op.unwrap_or(TraceOp::Other),
                    depth: depth.ok_or_else(|| de::Error::missing_field("depth"))?,
                    stack: stack.ok_or_else(|| de::Error::missing_field("stack"))?,
                })
            }
        }
        deserializer.deserialize_map(V)
    }
}

/// The SSTOREs of a successful transaction's opcode trace that no revert undid, each with the account whose
/// storage it wrote. Frames are told apart by the `depth` field: a CALL writes its callee's storage, a
/// CALLCODE or DELEGATECALL the caller's, and a STATICCALL nothing. When a frame returns, the word its call
/// pushed, on top of the next step's stack, says whether it succeeded; a frame that failed keeps nothing. A
/// call to an account without code runs no steps and opens no frame. A creation pushes the new account's address,
/// or zero if it failed, which names the owner of the stores that its constructor made.
fn committed(steps: &[RawStep]) -> Result<Vec<Committed>> {
    let frame = |owner, creation| Frame { owner, creation, stores: vec![] };
    let mut frames = vec![frame(Owner::Top, false)];
    let mut pending: Option<Frame> = None;
    for (i, step) in steps.iter().enumerate() {
        let depth = step.depth as usize;
        let stack = &step.stack;
        if depth > frames.len() {
            let entered = pending.take().with_context(|| format!("step {i} enters a frame without a call"))?;
            if depth != frames.len() + 1 {
                bail!("step {i} enters depth {depth} from {}", frames.len());
            }
            frames.push(entered);
        } else {
            pending = None;
        }
        while depth < frames.len() {
            let child = frames.pop().expect("a child frame");
            let returned = stack.last().with_context(|| format!("step {i}: no call result"))?;
            let parent = &mut frames.last_mut().expect("a parent frame").stores;
            if child.creation {
                if returned.iter().any(|b| *b != 0) {
                    let created = Owner::Account(Address(returned[12..].try_into().expect("20 bytes")));
                    let named = |(o, s)| (if o == Owner::Created { created } else { o }, s);
                    parent.extend(child.stores.into_iter().map(named));
                }
            } else if returned[31] == 1 && returned[..31].iter().all(|b| *b == 0) {
                parent.extend(child.stores);
            }
        }
        let current = frames.last().expect("a frame").owner;
        let target = |at: usize| -> Result<Owner> {
            let word = stack.len().checked_sub(at).and_then(|k| stack.get(k)).context("a short call stack")?;
            Ok(Owner::Account(Address(word[12..].try_into().expect("20 bytes"))))
        };
        match step.op {
            TraceOp::Sstore => {
                let [.., value, slot] = stack.as_slice() else { bail!("step {i}: short SSTORE stack") };
                let store = Store { slot: *slot, value: *value };
                frames.last_mut().expect("a frame").stores.push((current, store));
            }
            // The callee is the second word from the top, under the gas.
            TraceOp::Call => pending = Some(frame(target(2)?, false)),
            TraceOp::KeepFrame => pending = Some(frame(current, false)),
            TraceOp::Create => pending = Some(frame(Owner::Created, true)),
            TraceOp::SelfDestruct | TraceOp::Other => {}
        }
    }
    if frames.len() != 1 {
        bail!("the trace ends inside a call at depth {}", frames.len());
    }
    let named = |(owner, store)| {
        let owner = match owner {
            Owner::Top => None,
            Owner::Account(a) => Some(a),
            Owner::Created => unreachable!("a creation's stores are named when its frame returns"),
        };
        Committed { owner, store }
    };
    Ok(frames.pop().expect("the top frame").stores.into_iter().map(named).collect())
}

/// Every account that the steps of a trace may have given wei: `Trace::payees`.
fn payees(steps: &[RawStep]) -> Result<BTreeSet<Address>> {
    let mut out = BTreeSet::new();
    let zero = |w: &[u8; 32]| w.iter().all(|b| *b == 0);
    let mut add = |w: &[u8; 32]| out.insert(Address(w[12..].try_into().expect("20 bytes")));
    for (i, step) in steps.iter().enumerate() {
        match (step.op, step.stack.as_slice()) {
            (TraceOp::Call, [.., value, to, _gas]) => {
                if !zero(value) {
                    add(to);
                }
            }
            (TraceOp::SelfDestruct, [.., to]) => {
                add(to);
            }
            (TraceOp::Create, _) => {
                // The creating frame's next step holds the new account, or zero if there is none. A frame that ends
                // before it has a next step undoes the creation.
                let next = steps[i + 1..].iter().find(|s| s.depth <= step.depth).filter(|s| s.depth == step.depth);
                if let Some(created) = next.and_then(|s| s.stack.last()).filter(|w| !zero(w)) {
                    add(created);
                }
            }
            (TraceOp::Call | TraceOp::SelfDestruct, _) => bail!("step {i}: a short stack"),
            _ => {}
        }
    }
    Ok(out)
}

/// An address as a node reports it, in any letter case.
fn rpc_address(s: &str) -> Result<Address> {
    Address::parse(&s.to_ascii_lowercase())
}

/// A word as a JSON-RPC data string with all 64 digits.
fn hex_word(w: &[u8; 32]) -> String {
    format!("0x{}", hex::encode(w))
}

fn is_hex_word(s: &str) -> bool {
    s.len() == 66 && s.starts_with("0x") && s[2..].bytes().all(|b| b.is_ascii_hexdigit())
}

/// A JSON-RPC quantity such as `"0x1a"`.
fn quantity(v: &Value) -> Result<u64> {
    let s = v.as_str().and_then(|s| s.strip_prefix("0x")).with_context(|| format!("not a quantity: {v}"))?;
    u64::from_str_radix(s, 16).with_context(|| format!("not a quantity: {v}"))
}

/// Hex bytes, with or without a `0x` prefix. Fails on anything but a string.
fn parse_bytes(v: &Value) -> Result<Vec<u8>> {
    let s = v.as_str().with_context(|| format!("not hex data: {v}"))?;
    parse_bytes_str(s)
}

fn parse_bytes_str(s: &str) -> Result<Vec<u8>> {
    hex::decode(s.strip_prefix("0x").unwrap_or(s)).with_context(|| format!("not hex data: {s}"))
}

/// Interprets one JSON-RPC error from `eth_call` as a revert, or fails for any other error.
fn parse_call_error(e: Value) -> Result<Outcome> {
    let message = e["message"].as_str().unwrap_or_default();
    if !message.contains("execution reverted") {
        let why = format!("eth_call failed for a reason other than a revert: {e}");
        let halt = message.strip_prefix("EVM error ").unwrap_or_default();
        if halt.contains("OutOfGas") || halt.contains("OOG") || HALTS.contains(&halt) {
            return Err(OutOfGas { mined: None, why }.into());
        }
        bail!(why);
    }
    // Anvil 1.5.1 sends `"data":"0x"` for an empty revert; accept an omitted field as empty too.
    let data = match &e["data"] {
        Value::Null => vec![],
        d => parse_bytes(d).with_context(|| format!("eth_call reverted with unreadable data: {e}"))?,
    };
    Ok(Outcome::Reverted(data))
}

/// Interprets one raw `eth_call` JSON-RPC result as a returned byte string or revert.
fn parse_call_outcome(resp: std::result::Result<Value, Value>) -> Result<Outcome> {
    match resp {
        Ok(v) => Ok(Outcome::Returned(parse_bytes(&v).context("eth_call returned no data")?)),
        Err(e) => parse_call_error(e),
    }
}

/// A word in hex, with or without leading zeros.
fn parse_word(v: &Value) -> Result<[u8; 32]> {
    let s = v.as_str().with_context(|| format!("not a hex word: {v}"))?;
    parse_word_str(s)
}

fn parse_word_str(s: &str) -> Result<[u8; 32]> {
    let s = s.strip_prefix("0x").with_context(|| format!("not a hex word: {s}"))?;
    if s.is_empty() || s.len() > 64 {
        bail!("not a hex word: 0x{s}");
    }
    let mut padded = [b'0'; 64];
    padded[64 - s.len()..].copy_from_slice(s.as_bytes());
    let mut out = [0u8; 32];
    // A trace holds millions of words and most are short, so the bytes that only padding fills are left at zero.
    let first = (64 - s.len()) / 2;
    hex::decode_to_slice(&padded[2 * first..], &mut out[first..]).with_context(|| format!("not a hex word: 0x{s}"))?;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two processes that were given one port must not both start a node there.
    #[test]
    fn a_port_has_one_owner() {
        let (port, claim) = reserve_port().unwrap();
        if claim.is_some() {
            assert!(claim_port(port).is_err());
            drop(claim);
            assert!(claim_port(port).unwrap().is_some());
        }
    }

    /// One opcode step at `depth` with `stack`, top last.
    fn step(depth: u64, op: &str, stack: &[&str]) -> RawStep {
        RawStep { depth, op: TraceOp::parse(op), stack: stack.iter().map(|s| parse_word_str(s).unwrap()).collect() }
    }

    /// A store in a reverted child is dropped, a DELEGATECALL writes its caller's storage, a call to an account
    /// without code opens no frame, and the transaction's own stores have no named owner.
    #[test]
    fn committed_stores_follow_the_frames() {
        const AA: &str = "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        const BB: &str = "0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
        const CC: &str = "0xcccccccccccccccccccccccccccccccccccccccc";
        // CALL's stack, top last: retLength, retOffset, argsLength, argsOffset, value, address, gas.
        let call = |to| step(1, "CALL", &["0x0", "0x0", "0x0", "0x0", "0x0", to, "0xffff"]);
        let steps = vec![
            step(1, "SSTORE", &["0x5", "0x1"]),
            call(AA),
            step(2, "SSTORE", &["0x7", "0x2"]),
            step(2, "REVERT", &["0x0", "0x0"]),
            step(1, "POP", &["0x0"]),
            call(BB),
            step(2, "DELEGATECALL", &["0x0", "0x0", "0x0", "0x0", "0xdd", "0xffff"]),
            step(3, "SSTORE", &["0x9", "0x3"]),
            step(3, "STOP", &[]),
            step(2, "POP", &["0x1"]),
            step(2, "STOP", &[]),
            step(1, "POP", &["0x1"]),
            call(CC),
            step(1, "POP", &["0x1"]),
            step(1, "STOP", &[]),
        ];
        let got: Vec<(Option<Address>, u8)> =
            committed(&steps).unwrap().into_iter().map(|c| (c.owner, c.store.slot[31])).collect();
        assert_eq!(got, [(None, 1), (Some(Address([0xbb; 20])), 3)]);
    }

    /// A constructor's stores belong to the address that CREATE pushes, also through a DELEGATECALL, and a failed
    /// creation keeps nothing.
    #[test]
    fn a_creation_names_its_stores_when_it_returns() {
        const AA: &str = "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let steps = |created| {
            [
                step(1, "CREATE", &["0x0", "0x0", "0x0"]),
                step(2, "SSTORE", &["0x5", "0x1"]),
                step(2, "DELEGATECALL", &["0x0", "0x0", "0x0", "0x0", "0xdd", "0xffff"]),
                step(3, "SSTORE", &["0x6", "0x2"]),
                step(3, "STOP", &[]),
                step(2, "RETURN", &["0x1"]),
                step(1, "POP", &[created]),
                step(1, "SSTORE", &["0x8", "0x4"]),
            ]
        };
        let owners = |created| -> Vec<(Option<Address>, u8)> {
            committed(&steps(created)).unwrap().into_iter().map(|c| (c.owner, c.store.slot[31])).collect()
        };
        let child = Some(Address([0xaa; 20]));
        assert_eq!(owners(AA), [(child, 1), (child, 2), (None, 4)]);
        assert_eq!(owners("0x0"), [(None, 4)]);
    }

    #[test]
    fn payees_are_paid_created_or_named_by_a_selfdestruct() {
        const PAID: &str = "0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        const UNPAID: &str = "0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
        const MADE: &str = "0xcccccccccccccccccccccccccccccccccccccccc";
        const HEIR: &str = "0xdddddddddddddddddddddddddddddddddddddddd";
        let call = |value, to| step(1, "CALL", &["0x0", "0x0", "0x0", "0x0", value, to, "0xffff"]);
        let steps = [
            call("0x5", PAID),
            call("0x0", UNPAID),
            step(1, "CREATE", &["0x0", "0x0", "0x5"]),
            step(2, "STOP", &["0x99"]),
            step(1, "CREATE", &["0x0", "0x0", "0x5", MADE]),
            step(1, "SELFDESTRUCT", &["0x0", HEIR]),
        ];
        let want = [0xaa, 0xcc, 0xdd].map(|b| Address([b; 20]));
        assert_eq!(payees(&steps).unwrap(), BTreeSet::from(want));
    }

    #[test]
    fn trace_envelope_skips_unneeded_fields_and_parses_stack_words() {
        let json = r#"{
            "jsonrpc": "2.0",
            "id": 1,
            "result": {
                "gas": 50000,
                "failed": false,
                "returnValue": "0x01",
                "structLogs": [
                    {"pc": 0, "op": "PUSH1", "gas": 29000, "gasCost": 3, "depth": 1, "stack": ["0x1"], "memory": ["00"]},
                    {"pc": 4, "op": "SSTORE", "gas": 28000, "gasCost": 20000, "depth": 1, "stack": ["0x2a", "0x5"], "storage": {"0x5": "0x2a"}},
                    {"pc": 5, "op": "STOP", "gas": 8000, "gasCost": 0, "depth": 1, "stack": []}
                ]
            }
        }"#;
        let env: TraceEnvelope = serde_json::from_str(json).unwrap();
        let raw = env.result.unwrap();
        assert_eq!(raw.struct_logs.len(), 3);
        let stores = committed(&raw.struct_logs).unwrap();
        assert_eq!(stores.len(), 1);
        assert_eq!(stores[0].store.slot[31], 0x5);
        assert_eq!(stores[0].store.value[31], 0x2a);
    }

    #[test]
    fn an_exceptional_halt_is_told_from_a_revert_and_a_node_failure() {
        let error = |message: &str| parse_call_error(json!({ "code": -32603, "message": message }));
        assert_eq!(error("execution reverted").unwrap(), Outcome::Reverted(vec![]));
        for halt in ["OutOfGas", "MemoryLimitOOG", "InvalidFEOpcode", "StackUnderflow"] {
            let e = error(&format!("EVM error {halt}")).unwrap_err();
            assert!(e.downcast_ref::<OutOfGas>().is_some_and(|o| o.mined.is_none()), "{halt}: {e}");
        }
        for failure in ["EVM error OutOfFunds", "Insufficient funds for gas * price + value"] {
            assert!(error(failure).unwrap_err().downcast_ref::<OutOfGas>().is_none(), "{failure}");
        }
    }

    #[test]
    fn batch_item_handles_strings_values_and_nulls() {
        let string_batch = r#"[
            {"jsonrpc":"2.0","id":0,"result":"0x01","error":null},
            {"jsonrpc":"2.0","id":1,"result":null},
            {"jsonrpc":"2.0","id":2,"error":{"code":-32000,"message":"execution reverted"}}
        ]"#;
        let items: Vec<BatchItem<String>> = serde_json::from_str(string_batch).unwrap();
        assert_eq!(items[0].id, 0);
        assert_eq!(items[0].result.as_deref(), Some("0x01"));
        assert!(items[0].error.is_none());
        assert!(items[1].result.is_none());
        assert!(items[2].error.is_some());

        let value_batch = r#"[
            {"jsonrpc":"2.0","id":0,"result":null,"error":null},
            {"jsonrpc":"2.0","id":1,"result":{"status":"0x1","contractAddress":"0xabc"}}
        ]"#;
        let v_items: Vec<BatchItem<Value>> = serde_json::from_str(value_batch).unwrap();
        assert!(v_items[0].error.is_none());
        assert!(v_items[0].result.is_none());
        assert_eq!(v_items[1].result.as_ref().unwrap()["status"], "0x1");
    }
}
