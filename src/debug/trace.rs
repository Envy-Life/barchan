//! An execution as a tree of call frames, read from `forge test --debug --dump` or from
//! `debug_traceTransaction`.
//!
//! Forge writes the steps of all frames in execution order, cut where one frame hands over to another, and says
//! nothing about depth. The EVM does: a frame starts at pc 0, and its caller resumes right after the call.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt;
use std::time::Duration;

use anyhow::{Context, Result, bail, ensure};
use serde::de::{Error, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer};
use serde_json::{Value, json};

use super::op::{self, is_call, is_create, mnemonic, opcode};
use super::word::small;
use crate::address::Address;
use crate::codegen::abi::selector;
use crate::tools::anvil::{eth_get_code, rpc_read, rpc_result};

/// How long a node may take to trace a transaction. One that burns a block's gas has millions of steps.
const TRACING: Duration = Duration::from_secs(600);

/// A word of the stack, big-endian.
pub type Word = [u8; 32];

/// The address of Foundry's cheatcodes.
const CHEATCODES: &str = "0x7109709ecfa91a80626ff3989d68f67f5b1dd12d";
/// Those after which Forge turns a revert into a success.
const EXPECT_REVERT: &[&str] = &[
    "expectRevert()",
    "expectRevert(bytes4)",
    "expectRevert(bytes)",
    "expectRevert(address)",
    "expectRevert(bytes4,address)",
    "expectRevert(bytes,address)",
    "expectRevert(uint64)",
    "expectRevert(bytes4,uint64)",
    "expectRevert(bytes,uint64)",
    "expectRevert(address,uint64)",
    "expectRevert(bytes4,address,uint64)",
    "expectRevert(bytes,address,uint64)",
    "expectPartialRevert(bytes4)",
    "expectPartialRevert(bytes4,address)",
    "_expectCheatcodeRevert()",
    "_expectCheatcodeRevert(bytes4)",
    "_expectCheatcodeRevert(bytes)",
];

/// The most memory that Foundry and Anvil let a frame have, unless they are told otherwise.
pub const MEMORY: usize = 1 << 27;
/// How many bytes of calls' data are kept in all. Passing the same memory on again costs a frame almost no gas.
const KEPT: usize = 1 << 28;

/// How many words `CALL` takes from the stack.
const CALL_WORDS: usize = 7;

/// One executed instruction, before it ran.
#[derive(Debug, Clone)]
pub struct Step {
    /// Where in the code it is.
    pub pc: usize,
    /// Its opcode.
    pub op: u8,
    /// What a `PUSH` pushes, if the trace tells.
    pub push: Option<Vec<u8>>,
    /// The top last. Only a call keeps more than the top `CALL_WORDS`.
    pub stack: Vec<Word>,
    /// The memory that a call sends, a creation runs, or a `RETURN` or `REVERT` ends with, if the trace has memory.
    pub data: Option<Data>,
    /// What a call left where it was to put its reply.
    pub output: Option<Data>,
}

/// A range of memory. An instruction can name one that it has not paid for, and halts then. So only the bytes that the
/// memory had are kept. The rest are zero.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Data {
    touched: Vec<u8>,
    size: usize,
}

impl Data {
    /// `memory[offset..offset + size]`, as the two stack words name it.
    fn of(memory: &[u8], offset: Option<&Word>, size: Option<&Word>) -> Option<Data> {
        let size = small(size?)?;
        // An empty range has no place.
        let offset = if size == 0 { 0 } else { small(offset?)? };
        let touched = memory.get(offset..).unwrap_or_default();
        Some(Data { touched: touched[..size.min(touched.len())].to_vec(), size })
    }

    /// The size of the range.
    pub fn len(&self) -> usize {
        self.size
    }

    /// Whether the range has no bytes.
    pub fn is_empty(&self) -> bool {
        self.size == 0
    }

    /// The bytes, with the zeros past what is kept.
    pub fn iter(&self) -> impl Iterator<Item = u8> {
        self.touched.iter().copied().chain(std::iter::repeat_n(0, self.size - self.touched.len()))
    }

    /// All the bytes, unless they are more than a node lets a frame have.
    fn whole(&self) -> Option<Vec<u8>> {
        (self.size <= MEMORY).then(|| self.iter().collect())
    }
}

/// Where in the stack a call has the offset of its reply. The size is below that.
fn output_of(op: u8) -> Option<usize> {
    match op {
        op::CALL | op::CALLCODE => Some(5),
        op::DELEGATECALL | op::STATICCALL => Some(4),
        _ => None,
    }
}

impl Step {
    /// Takes what the instruction reads of `memory`, if `data` keeps it.
    fn read_data(&mut self, memory: &[u8]) {
        let offset = match self.op {
            op::REVERT | op::RETURN => 0,
            op if is_create(op) => 1,
            op => match output_of(op) {
                Some(output) => output - 2,
                None => return,
            },
        };
        self.data = Data::of(memory, self.top(offset), self.top(offset + 1));
    }

    /// Takes the reply from the `memory` that the call left.
    fn read_output(&mut self, memory: &[u8]) {
        if let Some(offset) = output_of(self.op) {
            self.output = Data::of(memory, self.top(offset), self.top(offset + 1));
        }
    }

    /// The `i`th stack word from the top.
    pub fn top(&self, i: usize) -> Option<&Word> {
        self.stack.iter().rev().nth(i)
    }

    /// The memory that the instruction writes, as its offset and size, and where `MCOPY` takes it from.
    fn writes(&self) -> Option<(usize, usize, Option<usize>)> {
        let at = |i: usize| small(self.top(i)?);
        match self.op {
            op::MSTORE => Some((at(0)?, 32, None)),
            op::MSTORE8 => Some((at(0)?, 1, None)),
            op::MCOPY => Some((at(0)?, at(2)?, at(1))),
            op::CALLDATACOPY | op::CODECOPY | op::RETURNDATACOPY => Some((at(0)?, at(2)?, None)),
            op::EXTCODECOPY => Some((at(1)?, at(3)?, None)),
            op => output_of(op).and_then(|i| Some((at(i)?, at(i + 1)?, None))),
        }
    }
}

/// How a frame ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    /// It succeeded.
    Returned,
    /// It executed `REVERT`.
    Reverted,
    /// Ran out of gas, or executed what the EVM forbids.
    Halted,
    /// A creation ran to its end, and its code was not stored: gas for that was short, or the EVM forbids such code.
    NotStored,
}

/// What a cheatcode of Forge gave a caller in place of what the call itself gave.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Replaced {
    /// `vm.expectRevert` made a success of a failure, with these bytes for a reply.
    Expected(Vec<u8>),
    /// A failure with an error of Forge's own.
    Error(Vec<u8>),
}

/// One run of an account's code: a call or a creation.
#[derive(Debug, Clone)]
pub struct Frame {
    /// The account whose code ran, in lower-case hex, which a `DELEGATECALL` runs for another.
    pub code_address: String,
    /// The opcode that started it. A transaction starts as `CALL` or `CREATE`.
    pub kind: u8,
    /// `None` for a creation.
    pub calldata: Option<Vec<u8>>,
    /// The ether sent, if the trace tells.
    pub value: Option<Word>,
    /// What a creation ran, constructor arguments included.
    pub init: Option<Vec<u8>>,
    /// What it executed. Never empty once the trace is read.
    pub steps: Vec<Step>,
    /// The most memory it had before a step, in bytes, if the trace tells.
    pub memory: Option<usize>,
    /// Each frame this one started, by the index of the step that did.
    pub children: Vec<(usize, usize)>,
    /// How it ended, by its own steps and what its caller found.
    pub outcome: Outcome,
    /// What the caller got if not that.
    pub replaced: Option<Replaced>,
}

impl Frame {
    fn new(code_address: String, kind: u8, calldata: Option<Vec<u8>>) -> Frame {
        Frame {
            code_address,
            kind,
            calldata,
            value: None,
            init: None,
            steps: vec![],
            memory: None,
            children: vec![],
            outcome: Outcome::Halted,
            replaced: None,
        }
    }

    /// Whether it failed, whatever its caller saw.
    pub fn failed(&self) -> bool {
        self.outcome != Outcome::Returned
    }

    /// Whether the frame failed and its caller saw a failure.
    pub fn failure_was_seen(&self) -> bool {
        self.failed() && !matches!(self.replaced, Some(Replaced::Expected(_)))
    }

    /// Settles how the frame ended, once no step of it is left.
    fn finish(&mut self) {
        self.outcome = self.end();
    }

    /// How the frame ended, if its last step is the last one.
    fn end(&self) -> Outcome {
        match self.steps.last().map(|s| s.op) {
            Some(op::STOP | op::RETURN | op::SELFDESTRUCT) => Outcome::Returned,
            Some(op::REVERT) => Outcome::Reverted,
            _ => Outcome::Halted,
        }
    }

    /// Notes what the caller found when it went on: whether the call succeeded, and the reply if the trace tells.
    /// `expecting` is whether the caller had asked Forge for a revert. An error if no call can end so.
    fn settle(&mut self, success: bool, given: Option<Vec<u8>>, expecting: bool) -> Result<()> {
        (self.outcome, self.replaced) = self.settled(success, given, expecting).with_context(|| {
            format!("a {} that {:?} has an unknown result for its caller", mnemonic(self.kind), self.end())
        })?;
        Ok(())
    }

    fn settled(&self, success: bool, given: Option<Vec<u8>>, expecting: bool) -> Option<(Outcome, Option<Replaced>)> {
        let end = self.end();
        let some = given.as_ref().is_some_and(|g| !g.is_empty());
        match (end, success) {
            (Outcome::Returned, true) => Some((end, None)),
            (_, true) => expecting.then(|| (end, Some(Replaced::Expected(given.unwrap_or_default())))),
            // No frame gives a failure more than its own revert data.
            (Outcome::Returned, false) if some => Some((end, given.map(Replaced::Error))),
            (Outcome::Returned, false) if is_create(self.kind) => Some((Outcome::NotStored, None)),
            // Its last instruction had too little gas.
            (Outcome::Returned, false) => {
                self.steps.last().is_some_and(|s| s.op != op::STOP).then_some((Outcome::Halted, None))
            }
            (_, false) => {
                let own = if end == Outcome::Reverted { self.revert_data() } else { Some(vec![]) };
                match (own, given) {
                    (Some(own), Some(given)) if own != given => {
                        Some(if some { (end, Some(Replaced::Error(given))) } else { (Outcome::Halted, None) })
                    }
                    _ => Some((end, None)),
                }
            }
        }
    }

    /// Whether the frame has asked Forge to expect a revert.
    fn expects_revert(&self) -> bool {
        self.steps.iter().filter(|s| is_call(s.op) && s.top(1).is_some_and(|a| address(a) == CHEATCODES)).any(|s| {
            let id: Vec<u8> = s.data.iter().flat_map(Data::iter).take(4).collect();
            EXPECT_REVERT.iter().any(|signature| selector(signature)[..] == id)
        })
    }

    /// Adds a step, before which the frame had `memory`. `kept` counts what all frames keep of theirs.
    fn push(&mut self, mut step: Step, memory: Option<&[u8]>, kept: &mut usize) {
        if let Some(memory) = memory.filter(|_| *kept < KEPT) {
            step.read_data(memory);
            if let Some(last) = self.steps.last_mut() {
                last.read_output(memory);
                *kept += last.output.as_ref().map_or(0, |d| d.touched.len());
            }
            *kept += step.data.as_ref().map_or(0, |d| d.touched.len());
        }
        // A trace can have millions of steps. No instruction takes more of the stack than a call does.
        if let Some(below) = step.stack.len().checked_sub(CALL_WORDS).filter(|n| *n > 0 && !is_call(step.op)) {
            step.stack = step.stack.split_off(below);
        }
        self.steps.push(step);
    }

    /// Whether the frame waits for a call. Another frame that it started may have ended by now.
    fn calls(&self) -> bool {
        self.steps.last().is_some_and(|s| is_call(s.op))
    }

    /// The frame that the call at step `at` started.
    pub fn child(&self, at: usize) -> Option<usize> {
        self.children.iter().find(|(step, _)| *step == at).map(|(_, id)| *id)
    }

    /// The last call, if it started a frame.
    pub fn last_call(&self) -> Option<(usize, usize)> {
        let at = self.steps.iter().rposition(|s| is_call(s.op))?;
        Some((at, self.child(at)?))
    }

    /// Whether the memory that the frame reverted with is what its last call, at step `at`, returned: nothing has
    /// written it but a copy of the reply. A frame that builds an equal error of its own does not pass one on.
    pub fn passes_on(&self, at: usize) -> bool {
        let last = self.steps.last().expect("a frame has steps");
        let region = || Some((small(last.top(0)?)?, small(last.top(1)?)?));
        let Some((mut start, size)) = region().filter(|(_, size)| last.op == op::REVERT && *size > 0) else {
            return false;
        };
        for step in self.steps[at..self.steps.len() - 1].iter().rev() {
            let Some((to, length, from)) = step.writes() else { continue };
            if to + length <= start || start + size <= to {
                continue;
            }
            let covers = to <= start && start + size <= to + length;
            match from {
                Some(from) if covers => start = from + (start - to),
                _ => return covers && (step.op == op::RETURNDATACOPY || is_call(step.op)),
            }
        }
        false
    }

    /// What the frame's caller got, if the trace tells: what the frame returned or reverted with, or what Forge put in
    /// its place. A creation that succeeds gives nothing.
    pub fn reply(&self) -> Option<Vec<u8>> {
        match (&self.replaced, self.outcome) {
            (Some(Replaced::Expected(data) | Replaced::Error(data)), _) => Some(data.clone()),
            (None, Outcome::Halted | Outcome::NotStored) => Some(vec![]),
            (None, Outcome::Returned) if is_create(self.kind) => Some(vec![]),
            (None, Outcome::Returned | Outcome::Reverted) => match self.steps.last() {
                Some(end) if matches!(end.op, op::RETURN | op::REVERT) => end.data.as_ref()?.whole(),
                _ => Some(vec![]),
            },
        }
    }

    /// What the frame reverted with, if the trace tells.
    pub fn revert_data(&self) -> Option<Vec<u8>> {
        self.steps.last().filter(|s| s.op == op::REVERT)?.data.as_ref()?.whole()
    }

    /// The first four bytes of the call's data. Every dispatcher loads them, so the steps show them too.
    pub fn selector(&self) -> Option<[u8; 4]> {
        if let Some(data) = &self.calldata {
            return data.get(..4)?.try_into().ok();
        }
        let at = self.steps.iter().position(|s| s.op == op::CALLDATALOAD && s.top(0) == Some(&[0; 32]))?;
        self.steps.get(at + 1)?.top(0)?[..4].try_into().ok()
    }
}

/// An execution.
#[derive(Debug, Default)]
pub struct Trace {
    /// In the order in which they started.
    pub frames: Vec<Frame>,
    /// The frames nothing in the trace called.
    pub roots: Vec<usize>,
    /// The runtime of each account that was there before, if the trace shows it whole. Executed steps never do.
    pub code: HashMap<String, Vec<u8>>,
}

impl Trace {
    /// The frame that the last step of `parent` starts. `created` is the account that a creation makes.
    fn child(&mut self, parent: usize, kind: u8, created: String) -> Result<usize> {
        let id = self.frames.len();
        let at = self.frames[parent].steps.len() - 1;
        let call = &self.frames[parent].steps[at];
        let mut frame = if is_create(kind) {
            // Only an instruction of the caller's gives the code. A cheatcode finds it elsewhere.
            let init = call.data.as_ref().filter(|_| is_create(call.op)).and_then(Data::whole);
            Frame { init, ..Frame::new(created, kind, None) }
        } else {
            let to = address(call.top(1).context("a call with a short stack")?);
            Frame::new(to, call.op, call.data.as_ref().and_then(Data::whole))
        };
        frame.value = match call.op {
            op::CALL | op::CALLCODE => call.top(2).copied(),
            op::STATICCALL => Some([0; 32]),
            // `finish` gives it that of its parent, which may not be known yet.
            op::DELEGATECALL => None,
            _ => call.top(0).copied(),
        };
        self.frames.push(frame);
        self.frames[parent].children.push((at, id));
        Ok(id)
    }

    /// Settles what only the whole tree tells. The frames in `open` ended with the trace.
    fn finish(&mut self, open: impl IntoIterator<Item = usize>) {
        for id in open {
            self.frames[id].finish();
        }
        for id in 0..self.frames.len() {
            let value = self.frames[id].value;
            for (_, child) in self.frames[id].children.clone() {
                if self.frames[child].kind == op::DELEGATECALL {
                    self.frames[child].value = value;
                }
            }
        }
    }
}

/// The address in the low 20 bytes of `word`.
pub fn address(word: &Word) -> String {
    format!("0x{}", hex::encode(&word[12..]))
}

/// The account that the creation `tx` makes.
fn created_address(tx: &Value) -> Result<String> {
    let sender = bytes(tx["from"].as_str().context("the transaction has no sender")?)?;
    let sender = sender.try_into().map_err(|_| anyhow::anyhow!("the transaction's sender is no address"))?;
    let nonce = tx["nonce"].as_str().context("the transaction has no nonce")?;
    let nonce = u64::from_str_radix(nonce.trim_start_matches("0x"), 16).context("the transaction's nonce")?;
    Ok(Address(sender).created(nonce).to_string())
}

fn bytes(text: &str) -> Result<Vec<u8>> {
    hex::decode(text.trim_start_matches("0x")).with_context(|| format!("invalid hex `{text:.40}`"))
}

/// Reads a word written without leading zeros.
fn word(text: &str) -> Result<Word> {
    let digits = text.trim_start_matches("0x");
    ensure!(digits.len() <= 64, "invalid stack word `{text:.80}`");
    let mut out = [0; 32];
    hex::decode_to_slice(format!("{digits:0>64}"), &mut out).with_context(|| format!("invalid stack word `{text}`"))?;
    Ok(out)
}

/// A part of Forge's dump: the arena alone. `solidity` reads the rest.
#[derive(Deserialize)]
pub struct ForgeChunk {
    address: String,
    kind: String,
    calldata: String,
    steps: Vec<ForgeStep>,
}

#[derive(Deserialize)]
struct ForgeStep {
    pc: usize,
    op: u8,
    stack: Option<Vec<String>>,
    memory: Option<String>,
    immediate_bytes: Option<String>,
    /// What the last call gave, as this frame sees it.
    returndata: Option<String>,
    /// How the frame ended, at its last step.
    status: Option<Value>,
}

impl ForgeStep {
    /// The frame's memory before the step.
    fn memory(&self) -> Result<Option<Vec<u8>>> {
        self.memory.as_deref().map(bytes).transpose()
    }

    fn step(&self) -> Result<Step> {
        let stack = self.stack.as_ref().context("the dump has no stacks")?;
        Ok(Step {
            pc: self.pc,
            op: self.op,
            push: self.immediate_bytes.as_deref().map(bytes).transpose()?,
            stack: stack.iter().map(|w| word(w)).collect::<Result<_>>()?,
            data: None,
            output: None,
        })
    }
}

/// A frame of a dump that has not ended.
struct Open {
    id: usize,
    /// The address Forge names it by: a `DELEGATECALL` runs as its caller.
    address: String,
    /// The memory before its last step.
    memory: Option<Vec<u8>>,
    /// Whether Forge says that the last step was the frame's last.
    ended: bool,
}

/// The call tree of a dump, as far as its chunks are read.
#[derive(Default)]
struct Chunks {
    trace: Trace,
    /// The frames that have not ended, outermost first.
    open: Vec<Open>,
    /// How much of the frames' memory is kept.
    kept: usize,
}

/// Rebuilds the call tree of a dump's `debug_arena`.
pub fn from_forge(arena: &[ForgeChunk]) -> Result<Trace> {
    let mut tree = Chunks::default();
    for (n, chunk) in arena.iter().filter(|c| !c.steps.is_empty()).enumerate() {
        tree.add(chunk).with_context(|| format!("chunk {n}"))?;
    }
    let Chunks { mut trace, open, .. } = tree;
    trace.finish(open.iter().map(|o| o.id));
    ensure!(!trace.frames.is_empty(), "the trace has no steps");
    Ok(trace)
}

impl Chunks {
    fn frame(&mut self, open: &Open) -> &mut Frame {
        &mut self.trace.frames[open.id]
    }

    /// Adds a chunk that has steps.
    fn add(&mut self, chunk: &ForgeChunk) -> Result<()> {
        // A frame that ended leaves its caller on top, which must have called to be interrupted.
        while let Some(ended) = self.open.pop_if(|o| !self.trace.frames[o.id].calls()) {
            self.frame(&ended).finish();
        }
        if chunk.steps[0].pc == 0 {
            self.start(chunk)?
        } else {
            self.resume(chunk)?
        }
        let now = self.open.last_mut().expect("just found");
        let frame = &mut self.trace.frames[now.id];
        for step in &chunk.steps {
            now.memory = step.memory()?;
            frame.memory = frame.memory.max(now.memory.as_ref().map(Vec::len));
            frame.push(step.step()?, now.memory.as_deref(), &mut self.kept);
        }
        now.ended = chunk.steps.last().is_some_and(|s| s.status.is_some());
        Ok(())
    }

    /// Opens the frame that `chunk` begins.
    fn start(&mut self, chunk: &ForgeChunk) -> Result<()> {
        let kind = opcode(&chunk.kind).with_context(|| format!("it has the kind `{}`", chunk.kind))?;
        let address = chunk.address.to_lowercase();
        let id = match self.open.last() {
            Some(parent) => {
                let call = self.trace.frames[parent.id].steps.last().expect("it called");
                // `vm.deployCode` creates a contract, though the test only calls the cheatcode.
                let deploys =
                    is_create(kind) && is_call(call.op) && call.top(1).is_some_and(|a| self::address(a) == CHEATCODES);
                ensure!(call.op == kind || deploys, "it is a {} but {} started it", chunk.kind, mnemonic(call.op));
                self.trace.child(parent.id, kind, address)?
            }
            None => {
                self.trace.frames.push(Frame::new(address, kind, None));
                self.trace.roots.push(self.trace.frames.len() - 1);
                self.trace.frames.len() - 1
            }
        };
        if !is_create(kind) {
            self.trace.frames[id].calldata = Some(bytes(&chunk.calldata)?);
        }
        self.open.push(Open { id, address: chunk.address.clone(), memory: None, ended: false });
        Ok(())
    }

    /// Closes what ended before `chunk`, so that the frame it goes on with is the innermost.
    fn resume(&mut self, chunk: &ForgeChunk) -> Result<()> {
        const LOST: &str = "it goes on with a frame that never started, or not where that one's call left it";
        let [first, ..] = chunk.steps.as_slice() else { bail!("it has no steps") };
        let (next, memory) = (first.step()?, first.memory()?);
        let given = first.returndata.as_deref().map(bytes).transpose()?;
        let success = next.top(0).is_some_and(|w| *w != [0; 32]);
        let fits = |o: &Open| self.resumes(o, chunk, &next, memory.as_deref());
        let frame = |o: &Open| &self.trace.frames[o.id];

        // Each frame below the innermost started another, so it goes on once that ends.
        let top = self.open.last().context(LOST)?;
        let mut ended = frame(top).child(frame(top).steps.len() - 1);
        if ended.is_none() {
            // Its call had no code to run, or it halted there and its caller goes on.
            let caller = self.open.iter().nth_back(1).filter(|caller| {
                let expecting = frame(caller).expects_revert();
                fits(caller) && frame(top).settled(success, given.clone(), expecting).is_some()
            });
            let (own, callers) = (fits(top), caller.is_some());
            ensure!(
                !(own && callers),
                "it goes on at pc {} in {}, and the dump does not tell in which of two calls. Debug the same call as a \
                 transaction, whose trace has depths",
                next.pc,
                chunk.address
            );
            ensure!(own || callers, LOST);
            if callers {
                ended = self.open.pop().map(|o| o.id);
            }
        }
        let top = self.open.last().context(LOST)?;
        ensure!(self.resumes(top, chunk, &next, memory.as_deref()), LOST);
        if let Some(ended) = ended {
            let expecting = self.trace.frames[top.id].expects_revert();
            self.trace.frames[ended].settle(success, given, expecting)?;
        }
        Ok(())
    }

    /// Whether `open`, which waits for a call, can go on as `chunk` does, whose first step is `next`: at the instruction
    /// after the call, with the stack and memory that the call left.
    fn resumes(&self, open: &Open, chunk: &ForgeChunk, next: &Step, memory: Option<&[u8]>) -> bool {
        let call = self.trace.frames[open.id].steps.last().expect("it waits for a call");
        if open.ended || call.pc.checked_add(1) != Some(next.pc) || open.address != chunk.address {
            return false;
        }
        let taken = match call.op {
            op::CREATE => 3,
            op::CREATE2 => 4,
            op => output_of(op).map_or(0, |i| i + 2),
        };
        let below = call.stack.len().checked_sub(taken).map(|n| &call.stack[..n]);
        let kept = match (&open.memory, memory) {
            (Some(before), Some(after)) => {
                let (to, size, _) = call.writes().unwrap_or_default();
                before.len() <= after.len()
                    && (0..before.len()).all(|i| before[i] == after[i] || (to..to + size).contains(&i))
            }
            _ => true,
        };
        kept && next.stack.split_last().is_some_and(|(_, rest)| below == Some(rest))
    }
}

/// Reads the trace of the mined transaction `hash` from `rpc_url`, and the code of each account it ran.
pub fn from_rpc(rpc_url: &str, hash: &str) -> Result<Trace> {
    let tx = rpc_result(rpc_url, "eth_getTransactionByHash", json!([hash]))?;
    ensure!(!tx.is_null(), "{rpc_url} has no transaction {hash}");
    let receipt = rpc_result(rpc_url, "eth_getTransactionReceipt", json!([hash]))?;
    let options = json!({ "disableStorage": true, "enableMemory": true });
    let traced = rpc_read(rpc_url, "debug_traceTransaction", json!([hash, options]), TRACING)?;
    let mut trace = from_struct_logs(&tx, &receipt, traced.context("the node has no trace")?)?;
    let block = receipt["blockNumber"].as_str().with_context(|| format!("{hash} is not mined"))?;
    // An account that the transaction created shows its creation instead.
    let created: HashSet<&str> =
        trace.frames.iter().filter(|f| is_create(f.kind) && !f.failed()).map(|f| f.code_address.as_str()).collect();
    let ran = trace.frames.iter().filter(|f| !is_create(f.kind)).map(|f| f.code_address.as_str());
    let accounts: BTreeSet<String> = ran.filter(|a| !created.contains(a)).map(str::to_owned).collect();
    for account in accounts {
        let code = eth_get_code(rpc_url, &account, block)?;
        trace.code.insert(account, code);
    }
    Ok(trace)
}

/// What `debug_traceTransaction` answers.
#[derive(Deserialize)]
struct Traced {
    #[serde(rename = "structLogs")]
    logs: Tree,
}

/// One entry of `structLogs`.
#[derive(Deserialize)]
struct Log {
    pc: usize,
    op: String,
    depth: usize,
    stack: Option<Vec<String>>,
    /// One string for each word, without which a call's data stays unknown.
    memory: Option<Vec<String>>,
}

/// The call tree of `structLogs`, whose steps carry their depth. It grows as the steps are read, since those of one
/// block's gas are more than a gigabyte of text.
struct Tree {
    /// The first frame is the transaction's.
    trace: Trace,
    open: Vec<usize>,
    /// The depth of the first step.
    base: Option<usize>,
    /// How much of the frames' memory is kept.
    kept: usize,
}

impl<'de> Deserialize<'de> for Tree {
    fn deserialize<D: Deserializer<'de>>(from: D) -> std::result::Result<Tree, D::Error> {
        struct Logs;
        impl<'de> Visitor<'de> for Logs {
            type Value = Tree;

            fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                f.write_str("the steps of a transaction")
            }

            fn visit_seq<A: SeqAccess<'de>>(self, mut logs: A) -> std::result::Result<Tree, A::Error> {
                let top = Frame::new(String::new(), op::CALL, None);
                let trace = Trace { frames: vec![top], roots: vec![0], ..Trace::default() };
                let mut tree = Tree { trace, open: vec![0], base: None, kept: 0 };
                while let Some(log) = logs.next_element()? {
                    tree.add(log).map_err(|e| A::Error::custom(format!("{e:#}")))?;
                }
                Ok(tree)
            }
        }
        from.deserialize_seq(Logs)
    }
}

impl Tree {
    fn add(&mut self, log: Log) -> Result<()> {
        let Tree { trace, open, base, kept } = self;
        let depth = log.depth.checked_sub(*base.get_or_insert(log.depth)).context("a step is above the first")? + 1;
        let step = Step {
            pc: log.pc,
            op: opcode(&log.op).with_context(|| format!("unknown opcode `{}`", log.op))?,
            push: None,
            stack: log.stack.context("a step has no stack")?.iter().map(|w| word(w)).collect::<Result<_>>()?,
            data: None,
            output: None,
        };
        while open.len() > depth {
            let ended = open.pop().expect("deeper than one");
            trace.frames[ended].finish();
            let success = step.top(0).is_some_and(|w| *w != [0; 32]);
            // Several frames can end at once only if those inside the outermost halted.
            if open.len() == depth {
                trace.frames[ended].settle(success, None, false)?;
            }
            if is_create(trace.frames[ended].kind) {
                // The new account's address, or zero if the creation failed, is what the caller finds.
                trace.frames[ended].code_address = step.top(0).map(address).unwrap_or_default();
            }
        }
        if open.len() < depth {
            let parent = *open.last().expect("the transaction's frame");
            ensure!(trace.frames[parent].calls(), "depth {depth} starts without a call");
            ensure!(open.len() + 1 == depth, "the trace skips a depth");
            let kind = trace.frames[parent].steps.last().context("a deeper step without a call")?.op;
            open.push(trace.child(parent, kind, String::new())?);
        }
        let frame = &mut trace.frames[*open.last().expect("just opened")];
        // Only the stack after a `PUSH` tells what it pushed.
        if let (Some(last), Some(pushed)) = (frame.steps.last_mut(), step.top(0))
            && (op::PUSH1..=op::PUSH32).contains(&last.op)
        {
            last.push = Some(pushed[32 - usize::from(last.op - op::PUSH1 + 1)..].to_vec());
        }
        frame.memory = frame.memory.max(log.memory.as_ref().map(|words| 32 * words.len()));
        // Few steps use what is in it.
        let used = frame.calls() || is_call(step.op) || matches!(step.op, op::RETURN | op::REVERT);
        let memory = log.memory.filter(|_| used).map(|words| {
            let text: String = words.iter().map(|w| w.trim_start_matches("0x")).collect();
            bytes(&text)
        });
        frame.push(step, memory.transpose()?.as_deref(), kept);
        Ok(())
    }
}

/// The call tree of the transaction `tx`.
fn from_struct_logs(tx: &Value, receipt: &Value, traced: Traced) -> Result<Trace> {
    let Tree { mut trace, open, base, .. } = traced.logs;
    ensure!(
        base.is_some(),
        "the node gave no steps of the transaction: it ran no code, or the node records none, as Anvil does unless it was \
         started with `--steps-tracing`"
    );
    let input = bytes(tx["input"].as_str().context("the transaction has no input")?)?;
    let top = &mut trace.frames[0];
    top.value = tx["value"].as_str().map(word).transpose()?;
    match tx["to"].as_str() {
        Some(to) => (top.code_address, top.calldata) = (to.to_lowercase(), Some(input)),
        None => {
            // A receipt of a failed creation has no address, but the account was still the sender's next.
            top.code_address = match receipt["contractAddress"].as_str() {
                Some(made) => made.to_lowercase(),
                None => created_address(tx)?,
            };
            (top.kind, top.init) = (op::CREATE, Some(input));
        }
    }
    trace.finish(open);
    let failed = receipt["status"] == "0x0";
    if failed != trace.frames[0].failed() && !receipt["status"].is_null() {
        trace.frames[0].settle(!failed, None, false)?;
    }
    Ok(trace)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `(address, kind, [(pc, op, stack)])`
    type Chunk<'a> = (&'a str, &'a str, &'a [(usize, u8, &'a [&'a str])]);

    fn arena(chunks: &[Chunk]) -> Result<Trace> {
        let chunks: Vec<Value> = chunks
            .iter()
            .map(|(address, kind, steps)| {
                let steps: Vec<Value> = steps
                    .iter()
                    .map(|(pc, op, stack)| json!({ "pc": pc, "op": op, "stack": stack, "memory": "0x0102", "immediate_bytes": null }))
                    .collect();
                json!({ "address": address, "kind": kind, "calldata": "0x01020304", "steps": steps })
            })
            .collect();
        from_forge(&serde_json::from_value::<Vec<ForgeChunk>>(json!(chunks)).unwrap())
    }

    /// The operands of a `CALL` of `0xbb` and of a `DELEGATECALL`, above a word that stays.
    const CALL: &[&str] = &["0x7", "0x0", "0x0", "0x0", "0x0", "0x0", "0xbb", "0xffff"];
    const DELEGATE: &[&str] = &["0x7", "0x0", "0x0", "0x0", "0x0", "0xbb", "0xffff"];

    #[test]
    fn a_dump_without_depths_becomes_a_tree() {
        let t = arena(&[
            ("0xaa", "CALL", &[(0, 0x5f, &[]), (1, op::CALL, CALL)]),
            ("0xbb", "CALL", &[(0, 0x5f, &[]), (1, op::STOP, &[])]),
            // The caller goes on, calls an account without code, and calls again.
            ("0xaa", "CALL", &[(2, 0x50, &["0x7", "0x1"]), (3, op::CALL, CALL), (4, op::DELEGATECALL, DELEGATE)]),
            // Forge names the caller here. The code is what the call named.
            ("0xaa", "DELEGATECALL", &[(0, op::REVERT, &["0x2", "0x1"])]),
            ("0xaa", "CALL", &[(5, 0x50, &["0x7", "0x0"]), (6, op::REVERT, &["0x0", "0x0"])]),
        ])
        .unwrap();
        assert_eq!(t.roots, [0]);
        assert_eq!(t.frames[0].children, [(1, 1), (4, 2)]);
        assert_eq!(t.frames[0].steps.len(), 7);
        let outcomes: Vec<Outcome> = t.frames.iter().map(|f| f.outcome).collect();
        assert_eq!(outcomes, [Outcome::Reverted, Outcome::Returned, Outcome::Reverted]);
        assert_eq!(t.frames[2].code_address, format!("0x{:0>40}", "bb"));
        // `memory[1..3]`, zero past what was touched.
        assert_eq!(t.frames[2].revert_data(), Some(vec![2, 0]));
    }

    #[test]
    fn a_frame_that_ends_anywhere_else_halted() {
        let t = arena(&[
            ("0xaa", "CALL", &[(0, op::CALL, CALL)]),
            ("0xbb", "CALL", &[(0, op::CALL, CALL)]),
            // Both callers wait before pc 1. This frame runs out of gas, so the inner one goes on, and does too.
            ("0xcc", "CALL", &[(0, 0x5b, &[])]),
            ("0xbb", "CALL", &[(1, 0x5b, &["0x7", "0x0"])]),
            ("0xaa", "CALL", &[(1, op::STOP, &["0x7", "0x0"])]),
        ]);
        let outcomes: Vec<Outcome> = t.unwrap().frames.iter().map(|f| f.outcome).collect();
        assert_eq!(outcomes, [Outcome::Returned, Outcome::Halted, Outcome::Halted]);
    }

    /// A function calls itself, and the second call halts at a `CALL` of its own, which had too little gas to start.
    #[test]
    fn of_two_calls_of_one_function_the_one_that_fits_goes_on() {
        let call = |n: &'static str| [n, "0x0", "0x0", "0x0", "0x0", "0x0", "0xaa", "0xffff"];
        let goes_on = |stack: &[&str], n: &'static str| {
            let t = arena(&[
                ("0xaa", "CALL", &[(0, op::CALL, &call("0x7"))]),
                ("0xaa", "CALL", &[(0, op::CALL, &call(n))]),
                ("0xaa", "CALL", &[(1, op::STOP, stack)]),
            ])?;
            Ok::<_, anyhow::Error>(t.frames.iter().map(|f| f.outcome).collect::<Vec<_>>())
        };
        // The stacks tell them apart. A success is the inner one's, whose call ran no code.
        assert_eq!(goes_on(&["0x7", "0x0"], "0x8").unwrap(), [Outcome::Returned, Outcome::Halted]);
        assert_eq!(goes_on(&["0x8", "0x0"], "0x8").unwrap(), [Outcome::Halted, Outcome::Returned]);
        assert_eq!(goes_on(&["0x7", "0x1"], "0x7").unwrap(), [Outcome::Halted, Outcome::Returned]);
        let both = format!("{:#}", goes_on(&["0x7", "0x0"], "0x7").unwrap_err());
        assert!(both.contains("in which of two calls"), "{both}");
    }

    #[test]
    fn a_trace_that_does_not_fit_together_is_refused() {
        assert!(arena(&[("0xaa", "CALL", &[(usize::MAX, op::CALL, CALL), (0, op::STOP, &[])])]).is_err());
        let past = arena(&[
            ("0xaa", "CALL", &[(0, 0x5b, &[]), (usize::MAX, op::CALL, CALL)]),
            ("0xaa", "CALL", &[(1, 0, &[])]),
        ]);
        assert!(past.is_err());
        assert!(arena(&[("0xaa", "CALL", &[(5, op::STOP, &[])])]).is_err());
        assert!(arena(&[]).is_err());
        let odd = arena(&[("0xaa", "CALL", &[(0, op::CALL, CALL)]), ("0xbb", "STATICCALL", &[(0, op::STOP, &[])])]);
        assert!(format!("{:#}", odd.unwrap_err()).contains("CALL started it"));
    }

    #[test]
    fn struct_logs_carry_depth_and_pushes_are_read_off_the_stack() {
        let log = |pc: u64, op: &str, depth: u64, stack: &[&str]| json!({ "pc": pc, "op": op, "depth": depth, "stack": stack });
        let logs = json!({ "structLogs": [
            log(0, "PUSH2", 1, &[]),
            log(3, "CALL", 1, &["0x0", "0x0", "0xbb", "0x1234"]),
            log(0, "PUSH0", 2, &[]),
            log(1, "REVERT", 2, &["0x0", "0x0"]),
            log(4, "POP", 1, &["0x0"]),
            log(5, "DELEGATECALL", 1, &["0x0", "0x0", "0x0", "0x0", "0xbb", "0x1234"]),
            log(0, "STOP", 2, &[]),
            log(6, "STOP", 1, &["0x1"]),
        ]});
        let traced = |logs: &Value| serde_json::from_value::<Traced>(logs.clone());
        let t = from_struct_logs(
            &json!({ "to": "0xAA", "input": "0x01020304ff", "value": "0x5" }),
            &json!({}),
            traced(&logs).unwrap(),
        )
        .unwrap();
        assert_eq!(t.frames[0].steps[0].push.as_deref(), Some(&[0x12, 0x34][..]));
        assert_eq!(t.frames[0].selector(), Some([1, 2, 3, 4]));
        assert_eq!(t.frames[0].children, [(1, 1), (3, 2)]);
        assert_eq!(t.frames[1].outcome, Outcome::Reverted);
        // The code of a `DELEGATECALL` sees its caller's value.
        assert_eq!(t.frames[2].value, Some(word("0x5").unwrap()));
        assert_eq!(t.frames[1].code_address, format!("0x{:0>40}", "bb"));
        // `cast compute-address` gives these for Anvil's first account.
        for (nonce, want) in [
            ("0x0", "0x5fbdb2315678afecb367f032d93f642f64180aa3"),
            ("0x12c", "0x9338ca7d556248055f5751d85cda7ad6ef254433"),
        ] {
            let tx = json!({ "from": "0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266", "nonce": nonce, "input": "0x00" });
            let failed = json!({ "structLogs": [log(0, "INVALID", 1, &[])] });
            let t = from_struct_logs(&tx, &json!({ "contractAddress": null }), traced(&failed).unwrap()).unwrap();
            assert_eq!(t.frames[0].code_address, want);
            assert_eq!(t.frames[0].init.as_deref(), Some(&[0][..]));
        }
        let unknown = json!({ "structLogs": [log(0, "NOPE", 1, &[])] });
        assert!(traced(&unknown).err().unwrap().to_string().contains("unknown opcode"));
        let empty = traced(&json!({ "structLogs": [] })).unwrap();
        assert!(from_struct_logs(&json!({ "to": "0xaa", "input": "0x" }), &json!({}), empty).is_err());
    }

    /// A frame can call with a range that it has not paid for, and so can many frames of one transaction.
    #[test]
    fn a_call_keeps_only_the_memory_that_was_there() {
        let data = Data::of(&[1, 2, 3], Some(&word("0x1").unwrap()), Some(&word("0xffffffff").unwrap())).unwrap();
        assert_eq!((data.touched.as_slice(), data.len()), (&[2, 3][..], 0xffff_ffff));
        assert_eq!((data.iter().take(4).collect::<Vec<_>>(), data.whole()), (vec![2, 3, 0, 0], None));

        // Each step passes the same memory on.
        let mut frame = Frame::new(String::new(), op::CALL, None);
        let memory = vec![1; 1 << 20];
        let mut kept = 0;
        for _ in 0..600 {
            let stack = ["0x0", "0x0", "0x100000", "0x0", "0x0", "0xbb", "0xffff"].map(|w| word(w).unwrap()).to_vec();
            let step = Step { pc: 0, op: op::CALL, push: None, stack, data: None, output: None };
            frame.push(step, Some(&memory), &mut kept);
        }
        let held: usize = frame.steps.iter().filter_map(|s| s.data.as_ref()).map(|d| d.touched.len()).sum();
        assert_eq!(held, KEPT);
        assert_eq!(frame.steps.last().unwrap().data, None, "what is not kept is unknown, not empty");
    }

    /// How a frame of `kind` that ends with `last` is settled by a caller that sees `success` and `given`.
    fn settled(
        kind: u8,
        last: u8,
        success: bool,
        given: Option<&[u8]>,
        expecting: bool,
    ) -> Option<(Outcome, Option<Replaced>)> {
        let mut frame = Frame::new(String::new(), kind, None);
        let stack = vec![word("0x2").unwrap(), word("0x0").unwrap()];
        let step = Step { pc: 0, op: last, push: None, stack, data: None, output: None };
        frame.push(step, Some(&[7, 8]), &mut 0);
        frame.settled(success, given.map(<[u8]>::to_vec), expecting)
    }

    #[test]
    fn what_the_caller_found_settles_how_a_call_ended() {
        let own: Option<&[u8]> = Some(&[7, 8]);
        let ended = |outcome| Some((outcome, None));
        assert_eq!(settled(op::CALL, op::REVERT, false, own, false), ended(Outcome::Reverted));
        assert_eq!(settled(op::CALL, op::REVERT, false, None, false), ended(Outcome::Reverted));
        assert_eq!(settled(op::CALL, op::RETURN, true, own, false), ended(Outcome::Returned));
        // Gas for the last instruction's memory was short.
        assert_eq!(settled(op::CALL, op::REVERT, false, Some(&[]), false), ended(Outcome::Halted));
        assert_eq!(settled(op::CALL, op::RETURN, false, None, false), ended(Outcome::Halted));
        assert_eq!(settled(op::CREATE, op::RETURN, false, None, false), ended(Outcome::NotStored));
        // Only `vm.expectRevert` makes a success of a failure.
        let expected = Some((Outcome::Reverted, Some(Replaced::Expected(vec![0]))));
        assert_eq!(settled(op::CALL, op::REVERT, true, Some(&[0]), true), expected);
        assert_eq!(settled(op::CALL, op::REVERT, true, Some(&[0]), false), None);
        assert_eq!(settled(op::CALL, op::JUMP, true, Some(&[0]), false), None);
        assert_eq!(settled(op::CALL, op::STOP, false, None, false), None);
        // Another error than the call's own is Forge's.
        let forged = |outcome| Some((outcome, Some(Replaced::Error(vec![9]))));
        assert_eq!(settled(op::CALL, op::REVERT, false, Some(&[9]), true), forged(Outcome::Reverted));
        assert_eq!(settled(op::CALL, op::RETURN, false, Some(&[9]), true), forged(Outcome::Returned));
    }
}
