//! A disposable, loopback-only Anvil node.

use std::net::TcpListener;
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

use anyhow::{Context, Result, anyhow, bail};
use serde_json::{Value, json};

use crate::address::Address;
use crate::codegen::abi;

mod caller;
mod tx;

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

/// What a mined transaction did.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mined {
    pub hash: String,
    /// Receipt status 1.
    pub success: bool,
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
    /// Reads the hash, status and logs of a receipt.
    fn of(receipt: &Value) -> Result<Mined> {
        let hash = receipt["transactionHash"].as_str().with_context(|| format!("receipt has no hash: {receipt}"))?;
        let success = match receipt["status"].as_str() {
            Some("0x1") => true,
            Some("0x0") => false,
            _ => bail!("receipt for {hash} has no status: {receipt}"),
        };
        let logs = receipt["logs"].as_array().with_context(|| format!("receipt for {hash} has no logs array"))?;
        let logs =
            logs.iter().map(Log::of).collect::<Result<Vec<Log>>>().with_context(|| format!("receipt for {hash}"))?;
        Ok(Mined { hash: hash.to_owned(), success, logs })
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
                // Without it, debug_traceTransaction returns no opcode steps and an SSTORE scan sees nothing.
                "--steps-tracing",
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
        self.eth_call(&self.from, to, data, value_wei)
    }

    /// Simulates a call from `from`. Any RPC error other than a revert is an error, not an outcome.
    fn eth_call(&self, from: &str, to: &str, data: &[u8], value_wei: u64) -> Result<Outcome> {
        let tx = json!({ "from": from, "to": to, "data": format!("0x{}", hex::encode(data)), "value": format!("0x{value_wei:x}") });
        Ok(match self.rpc_raw("eth_call", json!([tx, "latest"]))? {
            Ok(v) => Outcome::Returned(parse_bytes(&v).context("eth_call returned no data")?),
            Err(e) => {
                let message = e["message"].as_str().unwrap_or_default();
                if !message.contains("execution reverted") {
                    bail!("eth_call failed for a reason other than a revert: {e}");
                }
                // Anvil 1.5.1 sends `"data":"0x"` for an empty revert; accept an omitted field as empty too.
                let data = match &e["data"] {
                    Value::Null => vec![],
                    d => parse_bytes(d).with_context(|| format!("eth_call reverted with unreadable data: {e}"))?,
                };
                Outcome::Reverted(data)
            }
        })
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
        let gas = if to.is_some() { TX_GAS } else { CREATE_GAS };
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
            std::thread::sleep(Duration::from_millis(100));
        };
        if receipt["transactionHash"] != hash || quantity(&receipt["blockNumber"])? != block + 1 {
            bail!("receipt for {hash} is not from the next block: {receipt}");
        }
        let mined = self.rpc("eth_getBlockByNumber", json!([format!("0x{:x}", block + 1), false]))?;
        if mined["transactions"] != json!([hash]) {
            bail!("block {} holds other transactions than {hash}: {}", block + 1, mined["transactions"]);
        }
        if quantity(&receipt["gasUsed"])? >= gas {
            bail!("{hash} used all {gas} gas; an out-of-gas failure is not a revert");
        }
        Ok(receipt)
    }

    /// The opcode trace of a mined transaction. Fails on an empty trace, which would hide every SSTORE.
    pub fn trace(&self, hash: &str) -> Result<Trace> {
        let t = self.rpc("debug_traceTransaction", json!([hash, {}]))?;
        let steps = t["structLogs"]
            .as_array()
            .filter(|s| !s.is_empty())
            .with_context(|| format!("no opcode trace for {hash}"))?;
        let failed = t["failed"].as_bool().with_context(|| format!("trace of {hash} has no `failed` flag"))?;
        let output = parse_bytes(&t["returnValue"]).with_context(|| format!("trace of {hash} has no return value"))?;
        let mut stores = vec![];
        for step in steps.iter().filter(|s| s["op"] == "SSTORE") {
            let stack = step["stack"].as_array().context("SSTORE without a stack")?;
            // The stack lists the top last: the slot is on top, the value below it.
            let [.., value, slot] = stack.as_slice() else { bail!("short SSTORE stack in {hash}") };
            stores.push(Store { slot: parse_word(slot)?, value: parse_word(value)? });
        }
        let committed = if failed { vec![] } else { committed(steps).with_context(|| format!("trace of {hash}"))? };
        Ok(Trace { stores, committed, failed, output })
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

/// A call frame of a trace: whose storage it writes, and the stores it and its returned children made.
struct Frame {
    owner: Owner,
    stores: Vec<Committed>,
}

/// Whose storage a frame writes.
#[derive(Clone, Copy)]
enum Owner {
    Top,
    Account(Address),
    /// A frame that a CREATE or CREATE2 started, whose address the trace does not give.
    Created,
}

/// The SSTOREs of a successful transaction's opcode trace that no revert undid, each with the account whose
/// storage it wrote. Frames are told apart by the `depth` field: a CALL writes its callee's storage, a
/// CALLCODE or DELEGATECALL the caller's, and a STATICCALL nothing. When a frame returns, the word its call
/// pushed, on top of the next step's stack, says whether it succeeded; a frame that failed keeps nothing. A
/// call to an account without code runs no steps and opens no frame. A store inside a creation is an error.
fn committed(steps: &[Value]) -> Result<Vec<Committed>> {
    let mut frames = vec![Frame { owner: Owner::Top, stores: vec![] }];
    let mut pending: Option<Owner> = None;
    for (i, step) in steps.iter().enumerate() {
        let depth = step["depth"].as_u64().with_context(|| format!("step {i} has no depth"))? as usize;
        let stack = step["stack"].as_array().with_context(|| format!("step {i} has no stack"))?;
        if depth > frames.len() {
            let owner = pending.take().with_context(|| format!("step {i} enters a frame without a call"))?;
            if depth != frames.len() + 1 {
                bail!("step {i} enters depth {depth} from {}", frames.len());
            }
            frames.push(Frame { owner, stores: vec![] });
        } else {
            pending = None;
        }
        while depth < frames.len() {
            let child = frames.pop().expect("a child frame");
            let returned =
                stack.last().map(parse_word).transpose()?.with_context(|| format!("step {i}: no call result"))?;
            if returned[31] == 1 && returned[..31].iter().all(|b| *b == 0) {
                frames.last_mut().expect("a parent frame").stores.extend(child.stores);
            }
        }
        let current = frames.last().expect("a frame").owner;
        let target = |at: usize| -> Result<Owner> {
            let word = stack.len().checked_sub(at).and_then(|k| stack.get(k)).context("a short call stack")?;
            Ok(Owner::Account(Address(parse_word(word)?[12..].try_into().expect("20 bytes"))))
        };
        match step["op"].as_str().unwrap_or_default() {
            "SSTORE" => {
                let [.., value, slot] = stack.as_slice() else { bail!("step {i}: short SSTORE stack") };
                let owner = match current {
                    Owner::Top => None,
                    Owner::Account(a) => Some(a),
                    Owner::Created => bail!("step {i}: a store inside a creation, whose address the trace omits"),
                };
                let store = Store { slot: parse_word(slot)?, value: parse_word(value)? };
                frames.last_mut().expect("a frame").stores.push(Committed { owner, store });
            }
            // The callee is the second word from the top, under the gas.
            "CALL" => pending = Some(target(2)?),
            "CALLCODE" | "DELEGATECALL" | "STATICCALL" => pending = Some(current),
            "CREATE" | "CREATE2" => pending = Some(Owner::Created),
            _ => {}
        }
    }
    if frames.len() != 1 {
        bail!("the trace ends inside a call at depth {}", frames.len());
    }
    Ok(frames.pop().expect("the top frame").stores)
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
    hex::decode(s.strip_prefix("0x").unwrap_or(s)).with_context(|| format!("not hex data: {v}"))
}

/// A word in hex, with or without leading zeros.
fn parse_word(v: &Value) -> Result<[u8; 32]> {
    let s = v.as_str().and_then(|s| s.strip_prefix("0x")).with_context(|| format!("not a hex word: {v}"))?;
    if s.is_empty() || s.len() > 64 {
        bail!("not a hex word: {v}");
    }
    let bytes = hex::decode(format!("{s:0>64}")).with_context(|| format!("not a hex word: {v}"))?;
    Ok(bytes.try_into().expect("64 hex digits are 32 bytes"))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One opcode step at `depth` with `stack`, top last.
    fn step(depth: u64, op: &str, stack: &[&str]) -> Value {
        json!({ "depth": depth, "op": op, "stack": stack })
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
        let created = [step(1, "CREATE", &["0x0", "0x0", "0x0"]), step(2, "SSTORE", &["0x1", "0x1"])];
        assert!(committed(&created).is_err(), "a store inside a creation has no known owner");
    }
}
