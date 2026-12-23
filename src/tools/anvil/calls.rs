//! What the frames inside a transaction or an `eth_call` did that its outcome does not show (RFC 0029): the calls that took
//! all of their gas, the contracts created, and the logs and state changes of an `eth_call`.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use super::{Log, Node, RPC_BATCH_LIMIT, parse_bytes_str, parse_word_str, quantity, rpc_address};
use crate::address::Address;

/// Anvil's names for a frame that ended without taking its gas.
const KEEPS_GAS: [&str; 3] = ["execution reverted", "insufficient balance for transfer", "max call depth exceeded"];

/// What to look into.
pub enum Executed<'a> {
    /// The mined transaction with this hash.
    Transaction(&'a str),
    /// An `eth_call` on the latest block.
    Call { from: &'a Address, to: &'a Address, data: &'a [u8], value_wei: u64 },
    /// The same from the node's own account, but as Solidity calls a `view` function: by `STATICCALL`. A call that
    /// changes any state halts.
    Static { to: &'a Address, data: &'a [u8] },
}

/// What happened inside.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Inside {
    /// In the order in which the frames started.
    pub halts: Vec<Halt>,
    /// Every contract that a frame created and no revert undid, in the same order.
    pub creations: Vec<Creation>,
    /// Every log that no revert undid, in the order of emission.
    pub logs: Vec<Log>,
    /// Every contract that ran a `SELFDESTRUCT` that no revert undid. One created in the same transaction is gone after it.
    pub destroyed: BTreeSet<Address>,
}

/// A contract that another one created.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Creation {
    pub creator: Address,
    /// Whether it has any code after the transaction: its constructor returned some, and it did not destroy itself.
    pub has_code: bool,
}

/// What an `eth_call` would change if it were sent.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Changes {
    /// The new word of each slot that changes, by its account.
    pub storage: BTreeMap<(Address, [u8; 32]), [u8; 32]>,
    /// The new wei of each account whose balance changes.
    pub balances: BTreeMap<Address, u128>,
}

/// A frame, not the outermost one, that failed other than by a revert and took all of its gas: a loop without an end, an
/// `INVALID`, a stack error, a write in a static call or a failed precompile.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Halt {
    /// Whose code failed. A precompile counts for its caller and a constructor for its creator.
    pub contract: Address,
    /// Anvil's name for the failure.
    pub why: String,
}

/// The fields of a JSON object that describe a frame or one of its logs. Every other object leaves them out.
#[derive(Default)]
struct Frame {
    /// The index of the object that holds this one.
    parent: Option<usize>,
    kind: Option<String>,
    from: Option<String>,
    to: Option<String>,
    gas: Option<String>,
    used: Option<String>,
    error: Option<String>,
    output: Option<String>,
    /// A log's emitter, topics, data and place among all logs of the transaction.
    address: Option<String>,
    topics: Vec<String>,
    data: Option<String>,
    index: Option<String>,
}

impl Node {
    /// What happened inside each of `runs`.
    pub fn inside(&self, runs: &[Executed]) -> Result<Vec<Inside>> {
        let tracer = json!({ "tracer": "callTracer", "tracerConfig": { "withLog": true } });
        let sender = self.default_sender();
        // A run traces hundreds of thousands of calls, so each request is written out once: `json!` would copy every
        // part of it again at each level.
        let request = |(id, run): (usize, &Executed)| {
            let (method, params) = match run {
                Executed::Transaction(hash) => ("debug_traceTransaction", format!(r#""{hash}",{tracer}"#)),
                Executed::Call { from, to, data, value_wei } => {
                    ("debug_traceCall", format!(r#"{},"latest",{tracer}"#, message(from, to, data, *value_wei)))
                }
                Executed::Static { to, data } => {
                    // The sender gets code that passes its calldata on by `STATICCALL`, so the callee sees the same
                    // sender: CALLDATACOPY(0, 0, size), STATICCALL(gas, to, 0, size, 0, 0), STOP.
                    let code = format!("0x365f5f375f5f365f73{}5afa00", hex::encode(to.0));
                    let mut options = tracer.clone();
                    options["stateOverrides"][sender.to_string()] = json!({ "code": code });
                    ("debug_traceCall", format!(r#"{},"latest",{options}"#, message(&sender, &sender, data, 0)))
                }
            };
            format!(r#"{{"jsonrpc":"2.0","id":{id},"method":"{method}","params":[{params}]}}"#)
        };
        let mut out = vec![];
        for chunk in runs.chunks(RPC_BATCH_LIMIT) {
            let requests: Vec<String> = chunk.iter().enumerate().map(request).collect();
            let body = self.post(&format!("[{}]", requests.join(",")))?;
            out.extend(parse(&body, chunk.len()).context("the call trace")?);
        }
        Ok(out)
    }

    /// What an `eth_call` with these fields changes.
    pub fn changes(&self, from: &Address, to: &Address, data: &[u8], value_wei: u64) -> Result<Changes> {
        let tracer = json!({ "tracer": "prestateTracer", "tracerConfig": { "diffMode": true } });
        let diff = self.rpc("debug_traceCall", json!([message(from, to, data, value_wei), "latest", tracer]))?;
        Changes::of(&diff).with_context(|| format!("the state changes {diff}"))
    }
}

/// The transaction object of a call.
fn message(from: &Address, to: &Address, data: &[u8], value_wei: u64) -> Value {
    let (data, value) = (format!("0x{}", hex::encode(data)), format!("0x{value_wei:x}"));
    json!({ "from": from.to_string(), "to": to.to_string(), "data": data, "value": value })
}

impl Changes {
    /// Reads a `prestateTracer` diff: `pre` and `post` hold each account that changes, with what changes in it. A slot
    /// that becomes zero is only in `pre`, and so is an account that no longer exists.
    fn of(diff: &Value) -> Result<Changes> {
        let mut out = Changes::default();
        let side = |name: &str| diff[name].as_object().with_context(|| format!("no `{name}`"));
        let (pre, post) = (side("pre")?, side("post")?);
        for (account, was) in pre.iter().chain(post) {
            let (at, now) = (rpc_address(account)?, post.get(account));
            for slot in was["storage"].as_object().into_iter().flatten().map(|(slot, _)| slot) {
                let word = now.and_then(|n| n["storage"][slot].as_str()).map_or(Ok([0; 32]), parse_word_str)?;
                out.storage.insert((at, parse_word_str(slot)?), word);
            }
            let wei = match now {
                None => Some("0x0"),
                Some(now) => now["balance"].as_str(),
            };
            if let Some(wei) = wei {
                let digits = wei.strip_prefix("0x").context("a balance without `0x`")?;
                out.balances.insert(at, u128::from_str_radix(digits, 16)?);
            }
        }
        Ok(out)
    }
}

/// What each response of a batch of `count` call traces shows. Calls nest up to 1,024 deep, which is more than
/// `serde_json` reads, so this walks the text with a stack of its own.
fn parse(body: &[u8], count: usize) -> Result<Vec<Inside>> {
    let mut out: Vec<Option<Inside>> = vec![None; count];
    let (mut frames, mut open): (Vec<Frame>, Vec<usize>) = (vec![], vec![]);
    let (mut id, mut key) = (None, "");
    let mut at = 0;
    while at < body.len() {
        let start = at;
        at += 1;
        match body[start] {
            b'{' => {
                ensure!(open.len() != 1 || key == "result", "the node answered {}", String::from_utf8_lossy(body));
                let parent = open.last().copied();
                open.push(frames.len());
                frames.push(Frame { parent, ..Frame::default() });
                key = "";
            }
            b'}' => {
                open.pop().context("an unopened object")?;
                if open.is_empty() {
                    let id: usize = id.take().context("a response without an ID")?;
                    let slot = out.get_mut(id).with_context(|| format!("an unknown ID {id}"))?;
                    ensure!(slot.replace(inside(&frames)?).is_none(), "the ID {id} twice");
                    frames.clear();
                }
            }
            b'0'..=b'9' if open.len() == 1 && key == "id" => {
                while body.get(at).is_some_and(u8::is_ascii_digit) {
                    at += 1;
                }
                id = Some(std::str::from_utf8(&body[start..at])?.parse()?);
            }
            b'"' => {
                while *body.get(at).context("an unclosed string")? != b'"' {
                    at += if body[at] == b'\\' { 2 } else { 1 };
                }
                let text = std::str::from_utf8(&body[start + 1..at])?;
                at += 1;
                if body[at..].iter().find(|b| !b.is_ascii_whitespace()) == Some(&b':') {
                    key = text;
                } else if let Some(frame) = open.last().map(|i| &mut frames[*i]) {
                    let field = match key {
                        "topics" => {
                            frame.topics.push(text.to_owned());
                            continue;
                        }
                        "type" => &mut frame.kind,
                        "output" => &mut frame.output,
                        "address" => &mut frame.address,
                        "data" => &mut frame.data,
                        "index" => &mut frame.index,
                        "from" => &mut frame.from,
                        "to" => &mut frame.to,
                        "gas" => &mut frame.gas,
                        "gasUsed" => &mut frame.used,
                        "error" => &mut frame.error,
                        _ => continue,
                    };
                    *field = Some(text.to_owned());
                }
            }
            _ => {}
        }
    }
    ensure!(open.is_empty(), "an unclosed object");
    out.into_iter().enumerate().map(|(id, h)| h.with_context(|| format!("no response {id}"))).collect()
}

/// What the objects of one response show, the response itself first and the outermost frame second.
fn inside(objects: &[Frame]) -> Result<Inside> {
    ensure!(objects.len() > 1, "a response without a frame");
    let mut out = Inside::default();
    let mut logs: BTreeMap<u64, Log> = BTreeMap::new();
    // Whether a revert or a halt of each object, or of one around it, undid what it did.
    let mut undone: Vec<bool> = vec![];
    let mut created: Vec<Address> = vec![];
    for (i, f) in objects.iter().enumerate() {
        let gone = f.error.is_some() || f.parent.is_some_and(|p| undone[p]);
        undone.push(gone);
        if i > 1 {
            out.halts.extend(f.halt()?);
            match f.kind.as_deref() {
                Some("CREATE" | "CREATE2") if !gone => {
                    let creator = rpc_address(f.from.as_deref().context("a creation without its creator")?)?;
                    let has_code = f.output.as_deref().is_some_and(|o| o != "0x");
                    out.creations.push(Creation { creator, has_code });
                    created.push(rpc_address(f.to.as_deref().context("a creation without its address")?)?);
                }
                Some("SELFDESTRUCT") if !gone => {
                    let from = f.from.as_deref().context("a destruction without its contract")?;
                    out.destroyed.insert(rpc_address(from)?);
                }
                _ => {}
            }
        }
        if let (false, Some(emitter)) = (gone, &f.address) {
            let index = quantity(&f.index.clone().context("a log without its index")?.into())?;
            let topics = f.topics.iter().map(|t| parse_word_str(t)).collect::<Result<_>>()?;
            let data = parse_bytes_str(f.data.as_deref().unwrap_or("0x"))?;
            let twice = logs.insert(index, Log { address: rpc_address(emitter)?, topics, data });
            ensure!(twice.is_none(), "two logs at {index}");
        }
    }
    out.logs = logs.into_values().collect();
    for (creation, address) in out.creations.iter_mut().zip(&created) {
        creation.has_code &= !out.destroyed.contains(address);
    }
    Ok(out)
}

impl Frame {
    fn halt(&self) -> Result<Option<Halt>> {
        let Some(why) = &self.error else { return Ok(None) };
        let gas = |v: &Option<String>| quantity(&v.clone().context("a frame without its gas")?.into());
        let (given, used) = (gas(&self.gas)?, gas(&self.used)?);
        if KEEPS_GAS.contains(&why.as_str()) || used < given {
            return Ok(None);
        }
        let code = self.to.as_deref().map(rpc_address).transpose()?;
        let contract = match code.filter(|a| !is_precompile(a)) {
            Some(code) => code,
            None => rpc_address(self.from.as_deref().context("a frame without its caller")?)?,
        };
        Ok(Some(Halt { contract, why: why.clone() }))
    }
}

/// Whether `a` is in the range that the EVM keeps for precompiled contracts.
fn is_precompile(a: &Address) -> bool {
    a.0[..19].iter().all(|b| *b == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn frame(to: u8, error: Option<&str>, used: &str, calls: Vec<Value>) -> Value {
        let address = |b: u8| if b < 16 { format!("0x{b:040x}") } else { Address([b; 20]).to_string() };
        let mut v = json!({ "from": address(0xaa), "gas": "0x64", "gasUsed": used, "to": address(to), "input": "0x" });
        if let Some(e) = error {
            v["error"] = e.into();
            // Text that a revert chooses is no structure.
            v["revertReason"] = "}\"{\\".into();
        }
        v["calls"] = calls.into();
        v
    }

    fn halts(responses: &Value, count: usize) -> Result<Vec<Vec<(u8, String)>>> {
        let found = parse(responses.to_string().as_bytes(), count)?;
        Ok(found.into_iter().map(|h| h.halts.into_iter().map(|h| (h.contract.0[0], h.why)).collect()).collect())
    }

    #[test]
    fn a_halt_is_an_inner_frame_that_took_its_gas() {
        let mut constructor = frame(0xbb, Some("invalid opcode: INVALID"), "0x64", vec![]);
        constructor.as_object_mut().unwrap().remove("to");
        let calls = vec![
            frame(0xbb, Some("execution reverted"), "0x64", vec![frame(0xcc, Some("out of gas"), "0x64", vec![])]),
            frame(0xdd, None, "0x64", vec![]),
            frame(0xdd, Some("insufficient balance for transfer"), "0x0", vec![]),
            frame(8, Some("precompiled failed"), "0x64", vec![]),
            constructor,
        ];
        let first = json!({ "jsonrpc": "2.0", "id": 1, "result": frame(0xee, Some("out of gas"), "0x64", calls) });
        let second = json!({ "jsonrpc": "2.0", "id": 0, "result": frame(0xee, None, "0x1", vec![]) });
        let want = [(0xcc, "out of gas"), (0xaa, "precompiled failed"), (0xaa, "invalid opcode: INVALID")];
        let want = want.map(|(b, why)| (b, why.to_owned())).to_vec();
        assert_eq!(halts(&json!([first, second]), 2).unwrap(), [vec![], want]);
    }

    #[test]
    fn calls_may_nest_as_deep_as_the_evm_allows() {
        let mut text = r#"{"gas":"0x1","gasUsed":"0x1","error":"out of gas","from":"0x","to":"0x"#.to_owned();
        text = text.replace(r#""from":"0x","#, r#""from":"0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","#);
        text += &format!("{}\"}}", "bb".repeat(20));
        for _ in 0..1023 {
            text = format!(r#"{{"calls":[{text}]}}"#);
        }
        let found = parse(format!(r#"[{{"id":0,"result":{text}}}]"#).as_bytes(), 1).unwrap();
        assert_eq!(found[0].halts, [Halt { contract: Address([0xbb; 20]), why: "out of gas".to_owned() }]);
    }

    #[test]
    fn a_revert_undoes_the_logs_and_creations_inside_it() {
        let log = |index: u8, data: &str| {
            let topic = format!("0x{index:064x}");
            json!({ "address": Address([index; 20]).to_string(), "topics": [topic], "data": data, "index": format!("0x{index:x}") })
        };
        let create = |from: u8, output: Option<&str>, logs: Vec<Value>| {
            let mut v = frame(0xbb, None, "0x1", vec![]);
            v["type"] = "CREATE2".into();
            v["from"] = Address([from; 20]).to_string().into();
            v["logs"] = logs.into();
            if let Some(code) = output {
                v["output"] = code.into();
            }
            v
        };
        let undone = vec![create(1, Some("0x00"), vec![log(2, "0x")])];
        let mut reverted = frame(0xcc, Some("execution reverted"), "0x1", undone);
        reverted["logs"] = json!([log(1, "0x")]);
        let mut top = frame(
            0xee,
            None,
            "0x1",
            vec![create(3, None, vec![log(3, "0xab")]), reverted, create(4, Some("0x00"), vec![])],
        );
        // A frame lists its logs apart from its calls, so only the index gives their order.
        top["logs"] = json!([log(4, "0x")]);
        let found = parse(json!([{ "id": 0, "result": top }]).to_string().as_bytes(), 1).unwrap().remove(0);
        let emitters: Vec<_> =
            found.logs.iter().map(|l| (l.address.0[0], l.topics[0][31], l.data.as_slice())).collect();
        assert_eq!(emitters, [(3, 3, &[0xab][..]), (4, 4, &[])]);
        let made: Vec<_> = found.creations.iter().map(|c| (c.creator.0[0], c.has_code)).collect();
        assert_eq!(made, [(3, false), (4, true)]);
    }

    #[test]
    fn a_contract_that_destroys_itself_leaves_no_code() {
        let framed = |kind: &str, from: u8, to: u8, error: Option<&str>, calls: Vec<Value>| {
            let mut v = frame(to, error, "0x1", calls);
            (v["type"], v["from"], v["output"]) = (kind.into(), Address([from; 20]).to_string().into(), "0x00".into());
            v
        };
        let end = |of: u8| framed("SELFDESTRUCT", of, 0x99, None, vec![]);
        let calls = vec![
            framed("CREATE", 0xee, 0xb1, None, vec![]),
            framed("CREATE", 0xee, 0xb2, None, vec![]),
            framed("CALL", 0xee, 0xb1, None, vec![end(0xb1)]),
            framed("CALL", 0xee, 0xb2, Some("execution reverted"), vec![end(0xb2)]),
        ];
        let response = json!([{ "id": 0, "result": frame(0xee, None, "0x1", calls) }]);
        let found = parse(response.to_string().as_bytes(), 1).unwrap().remove(0);
        assert_eq!(found.creations.iter().map(|c| c.has_code).collect::<Vec<_>>(), [false, true]);
        assert_eq!(found.destroyed, BTreeSet::from([Address([0xb1; 20])]));
    }

    #[test]
    fn a_change_to_nothing_is_a_change() {
        let at = |b: u8| Address([b; 20]).to_string();
        let slot = |b: u8| format!("0x{b:064x}");
        let diff = json!({
            "pre": { at(1): { "balance": "0x5", "storage": { slot(1): slot(9), slot(2): slot(9) } }, at(2): { "balance": "0x7" } },
            "post": { at(1): { "storage": { slot(2): slot(8), slot(3): slot(7) } }, at(3): { "balance": "0x7" } },
        });
        let word = |b: u8| parse_word_str(&slot(b)).unwrap();
        let a = Address([1; 20]);
        let want = Changes {
            storage: BTreeMap::from([((a, word(1)), word(0)), ((a, word(2)), word(8)), ((a, word(3)), word(7))]),
            balances: BTreeMap::from([(Address([2; 20]), 0), (Address([3; 20]), 7)]),
        };
        assert_eq!(Changes::of(&diff).unwrap(), want);
    }

    #[test]
    fn an_incomplete_answer_is_an_error() {
        let whole = json!({ "id": 0, "result": frame(0xee, None, "0x1", vec![]) });
        for (responses, why) in [
            (json!([{ "id": 0, "error": { "code": 1, "message": "no" } }]), "the node answered"),
            (json!([{ "id": 0, "result": null }]), "without a frame"),
            (json!([whole, whole]), "the ID 0 twice"),
            (json!([]), "no response 0"),
        ] {
            let e = halts(&responses, 1).unwrap_err().to_string();
            assert!(e.contains(why), "{responses}: {e}");
        }
    }
}
