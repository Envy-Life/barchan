//! Runs the generated Yul of a contract again as a frame of a trace ran it, to see which statement ended it.
//!
//! solc's optimizer merges and moves code, so an instruction of the optimized code may be that of several places. The Yul
//! that solc compiled has one statement for each. Run with the same call data, storage and replies, it ends as the
//! compiled code did, at one statement and below one chain of calls. That is the answer in both profiles.
//!
//! **What it is given.** The trace shows what each instruction read from outside the frame. The optimizer drops a read
//! only if it knows the value or nothing depends on it. The first is known here too, by the frame's own writes. The
//! second leaves a value unknown.
//!
//! **What it does not know.** A branch on an unknown value is taken each way in turn. An end counts only if it agrees with
//! the trace: the same calls with the same data, the same writes of storage and the same revert data. So the ends that
//! are left are all that can have been it, and more than one is an honest doubt.

use std::collections::{BTreeMap, HashMap, HashSet};

use super::op::{self, is_call, is_create};
use super::trace::{Data, Frame, Outcome, Step, Trace, Word};
use super::word::{self, ZERO, small};
use super::yul::{Block, Call, Callee, Expr, Kind, Statement};
use crate::codegen::abi::keccak256;

// What a replay may use. A run that meets a limit is not known to be wrong. So it rules no place out, and what is found
// with one is never certain.

/// Bytes of memory.
const MEMORY: usize = 1 << 24;
/// Calls inside the contract that have not returned.
const DEPTH: usize = 1024;
/// How many ways the unknown branches may be taken.
const WAYS: usize = 256;

/// A comparison that decided a branch, `iszero` stripped.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Compared {
    /// `LT`, `GT`, `SLT`, `SGT` or `EQ`.
    pub op: u8,
    /// The operands, with the names of those that are plain variables.
    pub operands: [(Option<String>, Word); 2],
}

/// A call inside the contract that has not returned.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Open {
    /// The mark of the call, and the name of its function.
    pub mark: Option<usize>,
    pub function: String,
    /// The innermost `if` of the function whose body runs, and what it compared if that is all it did.
    pub branch: Option<Option<Compared>>,
}

/// A statement or call at which the frame may have ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct End {
    /// What its code was written for.
    pub mark: Option<usize>,
    /// The code outside all functions first, which nothing called.
    pub open: Vec<Open>,
    /// The step of the call whose reply is all that the frame reverted with.
    pub passes_on: Option<usize>,
}

/// Where a frame that halted may have been.
#[derive(Debug, Default)]
pub struct Halt {
    /// Where the instruction that halted can have run, with its operands.
    pub at: Vec<End>,
    /// Every place that ran something after the last call and write that the trace shows, until the next call.
    pub around: HashSet<usize>,
    /// Whether a run met a limit. `at` may then lack a place. `around` has all, unless the optimizer left out most of
    /// what the generated code does.
    pub limited: bool,
}

/// What a replay is made from.
pub struct Setting<'a> {
    /// The generated Yul of what the frame ran.
    pub block: &'a Block,
    /// The trace that holds the frame.
    pub trace: &'a Trace,
    /// The frame to run again.
    pub frame: &'a Frame,
    /// The bytes that the frame ran.
    pub code: &'a [u8],
    /// The bytes of the object with this name, which the contract holds.
    pub object: &'a (dyn Fn(&str) -> Option<&'a [u8]> + Sync),
    /// Whether the code at a mark is a helper that several places call.
    pub shared: &'a (dyn Fn(usize) -> bool + Sync),
    /// The immutables that are known, by name.
    pub immutables: &'a HashMap<String, Word>,
}

/// Where `s.frame`, which reverted, can have ended. `None` if that cannot be told.
pub fn reverts(s: &Setting) -> Option<Vec<End>> {
    let mut found: Vec<End> = vec![];
    let whole = ways(s, &mut |machine, stop| {
        let Stop::Reverted { ends, data } = stop else { return !matches!(stop, Stop::Unknown | Stop::Limit) };
        let own = s.frame.revert_data();
        let same = own.is_none_or(|own| own.len() == data.len() && data.iter().zip(own).all(|(b, o)| b.is(o)));
        for end in ends.into_iter().filter(|_| same && machine.is_through()) {
            if !found.contains(&end) {
                found.push(end);
            }
        }
        true
    });
    whole.then_some(found)
}

/// Where `s.frame`, which halted, can have been. `None` if that cannot be told.
pub fn halts(s: &Setting) -> Option<Halt> {
    let mut found = Halt::default();
    let whole = ways(s, &mut |machine, stop| {
        let limited = matches!(stop, Stop::Limit);
        // After its last call and write, nothing says when it stopped.
        if machine.is_through() {
            for end in machine.halt.at.drain(..) {
                if !found.at.contains(&end) {
                    found.at.push(end);
                }
            }
            found.around.extend(machine.halt.around.drain());
        } else if limited {
            return false;
        }
        found.limited |= limited;
        // A frame that had more memory than a run may use can have gone on where the run did not.
        !matches!(stop, Stop::Unknown) && !(limited && s.frame.memory.is_none_or(|had| had >= MEMORY))
    });
    whole.then_some(found)
}

/// Takes each way through the unknown branches and gives its end to `each`, until that says that it cannot be used.
/// Whether all ways were taken.
fn ways(s: &Setting, each: &mut (dyn FnMut(&mut Machine, Stop) -> bool + Send)) -> bool {
    let seen = Seen::new(s);
    let mut run = || {
        let mut choices: Vec<(usize, usize)> = vec![];
        // A statement or call of the Yul takes some instructions, unless the optimizer computed it. Each way gets
        // enough for itself, since the one that ran may come after one that never ends.
        let each_way = 40 * s.frame.steps.len() + 20_000;
        let mut fuel = 8 * each_way + 4_000_000;
        for _ in 0..WAYS {
            let given = each_way.min(fuel);
            let mut machine = Machine::new(s, &seen, std::mem::take(&mut choices), given);
            let stop = machine.run();
            fuel -= given - machine.fuel;
            if fuel == 0 {
                return false;
            }
            choices = std::mem::take(&mut machine.choices);
            if !each(&mut machine, stop) {
                return false;
            }
            while choices.last().is_some_and(|(taken, count)| taken + 1 == *count) {
                choices.pop();
            }
            match choices.last_mut() {
                Some((taken, _)) => *taken += 1,
                None => return true,
            }
        }
        false
    };
    // A chain of calls inside a contract can be longer than a thread's usual stack takes.
    std::thread::scope(|scope| {
        let thread = std::thread::Builder::new().stack_size(1 << 28).spawn_scoped(scope, &mut run);
        thread.expect("the system starts a thread").join().unwrap_or_else(|e| std::panic::resume_unwind(e))
    })
}

/// What a call returned, if it is known.
struct Reply {
    success: Option<Word>,
    data: Option<Vec<u8>>,
}

/// What the trace shows of the world around a frame.
struct Seen<'a> {
    /// The steps that call, and what came back.
    calls: Vec<(usize, &'a Step, Reply)>,
    /// The instruction, slot and value of each write. The optimizer drops one that nothing can see, and moves none.
    writes: Vec<(u8, Word, Word)>,
    /// What an instruction with these operands gave, by how often what it reads may have changed before.
    reads: HashMap<(u8, Vec<Word>, usize), Word>,
}

/// How many operands of a read tell its result.
fn operands(code: u8) -> Option<usize> {
    match code {
        op::SLOAD | op::TLOAD | op::BALANCE | op::EXTCODESIZE | op::EXTCODEHASH | op::CALLDATALOAD => Some(1),
        op::BLOCKHASH | op::BLOBHASH => Some(1),
        // Of the frame.
        op::ADDRESS | op::CALLER | op::CALLVALUE | op::CALLDATASIZE | op::CODESIZE | op::RETURNDATASIZE => Some(0),
        op::SELFBALANCE => Some(0),
        // Of the transaction and the block.
        op::ORIGIN | op::GASPRICE | op::COINBASE..=op::CHAINID | op::BASEFEE | op::BLOBBASEFEE => Some(0),
        _ => None,
    }
}

/// Which count of calls an instruction's result depends on: those that may write storage, all, or none.
fn age(code: u8, writers: usize, calls: usize) -> usize {
    match code {
        op::SLOAD | op::TLOAD => writers,
        op::BALANCE | op::SELFBALANCE | op::EXTCODESIZE | op::EXTCODEHASH | op::RETURNDATASIZE => calls,
        _ => 0,
    }
}

impl<'a> Seen<'a> {
    fn new(s: &Setting<'a>) -> Seen<'a> {
        let steps = &s.frame.steps;
        let mut out = Seen { calls: vec![], writes: vec![], reads: HashMap::new() };
        let mut written: HashSet<(u8, Word, usize)> = HashSet::new();
        let mut writers = 0;
        for (i, step) in steps.iter().enumerate() {
            let result = steps.get(i + 1).and_then(|n| n.top(0));
            if is_call(step.op) {
                let child = s.frame.child(i).map(|c| &s.trace.frames[c]);
                let data = match child {
                    Some(c) if is_create(step.op) && c.outcome == Outcome::Returned => Some(vec![]),
                    Some(c) if matches!(c.steps.last().map(|s| s.op), Some(op::RETURN | op::REVERT)) => c.reply(),
                    Some(_) => Some(vec![]),
                    None => None,
                };
                out.calls.push((i, step, Reply { success: result.copied(), data }));
                writers += usize::from(child.is_some() && step.op != op::STATICCALL);
            } else if matches!(step.op, op::SSTORE | op::TSTORE) {
                if let (Some(slot), Some(value)) = (step.top(0), step.top(1)) {
                    written.insert((step.op - 1, *slot, writers));
                    // One that halted wrote nothing.
                    if i + 1 < steps.len() {
                        out.writes.push((step.op, *slot, *value));
                    }
                }
            } else if let (Some(count), Some(result)) = (operands(step.op), result)
                && let Some(args) = (0..count).map(|i| step.top(i).copied()).collect::<Option<Vec<Word>>>()
                // What the frame itself wrote is not what was there before.
                && !(count == 1 && written.contains(&(step.op, args[0], writers)))
            {
                let key = (step.op, args, age(step.op, writers, out.calls.len()));
                out.reads.entry(key).or_insert(*result);
            }
        }
        out
    }
}

/// A word, if it is known.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Value {
    word: Word,
    known: bool,
    /// The call whose reply this is part of, unchanged.
    reply: Option<u32>,
}

impl Value {
    const UNKNOWN: Value = Value { word: ZERO, known: false, reply: None };

    fn new(word: Word) -> Value {
        Value { word, known: true, reply: None }
    }

    fn get(&self) -> Option<Word> {
        self.known.then_some(self.word)
    }

    fn small(&self) -> Option<usize> {
        small(&self.get()?)
    }
}

impl From<Option<Word>> for Value {
    fn from(word: Option<Word>) -> Value {
        word.map_or(Value::UNKNOWN, Value::new)
    }
}

/// A byte of memory.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Byte {
    value: u8,
    known: bool,
    reply: Option<u32>,
}

impl Byte {
    fn is(&self, value: u8) -> bool {
        !self.known || self.value == value
    }
}

/// Why a run ended.
enum Stop {
    Reverted {
        /// More than one if several operands fail alike.
        ends: Vec<End>,
        data: Vec<Byte>,
    },
    /// It returned, or did what the trace did not.
    Differs,
    /// It ran past where the trace stops.
    Past,
    /// It needs a value that the trace does not tell.
    Unknown,
    /// It would take more than a replay may use.
    Limit,
}

enum Flow {
    Next,
    Break,
    Continue,
    Leave,
}

struct Machine<'s, 'a> {
    block: &'a Block,
    frame: &'a Frame,
    code: &'a [u8],
    seen: &'s Seen<'a>,
    object: &'a (dyn Fn(&str) -> Option<&'a [u8]> + Sync),
    shared: &'a (dyn Fn(usize) -> bool + Sync),
    immutables: &'a HashMap<String, Word>,
    /// The way taken at each unknown branch, of how many. The first ones are given.
    choices: Vec<(usize, usize)>,
    chosen: usize,
    fuel: usize,
    memory: Vec<Byte>,
    /// The frame's own writes since the last call that may write too, by the instruction that reads them.
    written: BTreeMap<(u8, Word), Value>,
    /// Whether a write went to a slot that is not known.
    blurred: bool,
    /// How many of the trace's calls and writes were made, and how many calls may have written.
    calls: usize,
    writes: usize,
    writers: usize,
    open: Vec<Open>,
    compared: Option<(u8, [Value; 2])>,
    /// The instruction that halted, and where it can have been.
    halted: Option<&'a Step>,
    halt: Halt,
}

type Ran<T> = Result<T, Stop>;

impl<'s, 'a> Machine<'s, 'a> {
    fn new(s: &Setting<'a>, seen: &'s Seen<'a>, choices: Vec<(usize, usize)>, fuel: usize) -> Machine<'s, 'a> {
        Machine {
            block: s.block,
            frame: s.frame,
            code: s.code,
            seen,
            object: s.object,
            shared: s.shared,
            immutables: s.immutables,
            choices,
            chosen: 0,
            fuel,
            memory: vec![],
            written: BTreeMap::new(),
            blurred: false,
            calls: 0,
            writes: 0,
            writers: 0,
            open: vec![],
            compared: None,
            halted: s.frame.steps.last().filter(|_| s.frame.outcome == Outcome::Halted),
            halt: Halt::default(),
        }
    }

    fn run(&mut self) -> Stop {
        match self.enter(None, 0, vec![]) {
            Ok(_) => Stop::Differs,
            Err(stop) => stop,
        }
    }

    /// Whether all that the trace shows the frame do has happened.
    fn is_through(&self) -> bool {
        self.calls == self.seen.calls.len() && self.writes == self.seen.writes.len()
    }

    /// Runs function `index`, called at `mark`.
    fn enter(&mut self, mark: Option<usize>, index: usize, args: Vec<Value>) -> Ran<Vec<Value>> {
        let block = self.block;
        let f = &block.functions[index];
        if self.open.len() >= DEPTH {
            return Err(Stop::Limit);
        }
        self.open.push(Open { mark, function: f.name.clone(), branch: None });
        let mut variables = vec![Value::new(ZERO); f.variables.len()];
        for (to, value) in f.params.iter().zip(args) {
            variables[*to] = value;
        }
        self.body(&f.body, &mut variables, index)?;
        self.open.pop();
        Ok(f.results.iter().map(|r| variables[*r]).collect())
    }

    fn body(&mut self, body: &'a [Statement], variables: &mut [Value], function: usize) -> Ran<Flow> {
        for s in body {
            self.visit(s.mark)?;
            let flow = match &s.kind {
                Kind::Block(b) => self.body(b, variables, function)?,
                Kind::If(condition, b) => {
                    let mut plain = condition;
                    while let Expr::Call(Call { callee: Callee::Instruction(op::ISZERO), args, .. }) = plain {
                        plain = &args[0];
                    }
                    let value = self.expression(condition, variables)?;
                    let compared = self.comparison(plain, variables, function);
                    if self.truth(value) {
                        let outer = self.open.last_mut().expect("it runs").branch.replace(compared);
                        let flow = self.body(b, variables, function)?;
                        self.open.last_mut().expect("it runs").branch = outer;
                        flow
                    } else {
                        Flow::Next
                    }
                }
                Kind::Switch { on, cases, default } => {
                    let value = self.expression(on, variables)?;
                    let taken = match value.get() {
                        Some(w) => cases.iter().position(|(label, _)| *label == w).unwrap_or(cases.len()),
                        None => self.choose(cases.len() + 1),
                    };
                    let body = cases.get(taken).map_or(default, |(_, b)| b);
                    self.body(body, variables, function)?
                }
                Kind::For { init, condition, post, body } => {
                    self.body(init, variables, function)?;
                    loop {
                        self.visit(s.mark)?;
                        let value = self.expression(condition, variables)?;
                        if !self.truth(value) {
                            break Flow::Next;
                        }
                        match self.body(body, variables, function)? {
                            Flow::Break => break Flow::Next,
                            Flow::Leave => break Flow::Leave,
                            Flow::Next | Flow::Continue => self.body(post, variables, function)?,
                        };
                    }
                }
                Kind::Assign(to, None) => {
                    to.iter().for_each(|v| variables[*v] = Value::new(ZERO));
                    Flow::Next
                }
                Kind::Assign(to, Some(e)) => {
                    let values = self.values(e, variables)?;
                    to.iter().zip(values).for_each(|(v, value)| variables[*v] = value);
                    Flow::Next
                }
                Kind::Do(e) => {
                    self.values(e, variables)?;
                    Flow::Next
                }
                Kind::Break => Flow::Break,
                Kind::Continue => Flow::Continue,
                Kind::Leave => Flow::Leave,
            };
            if !matches!(flow, Flow::Next) {
                return Ok(flow);
            }
        }
        Ok(Flow::Next)
    }

    /// Notes that the code at `mark` runs.
    fn visit(&mut self, mark: Option<usize>) -> Ran<()> {
        self.fuel = self.fuel.checked_sub(1).ok_or(Stop::Limit)?;
        if self.halted.is_some() && self.is_through() {
            // For a helper, the place that called it.
            let callers = self.open.iter().rev().map(|o| o.mark);
            let place = std::iter::once(mark).chain(callers).flatten().find(|m| !(self.shared)(*m));
            self.halt.around.extend(place);
        }
        Ok(())
    }

    fn choose(&mut self, count: usize) -> usize {
        if self.chosen == self.choices.len() {
            self.choices.push((0, count));
        }
        self.chosen += 1;
        self.choices[self.chosen - 1].0
    }

    fn truth(&mut self, value: Value) -> bool {
        match value.get() {
            Some(w) => w != ZERO,
            None => self.choose(2) == 1,
        }
    }

    /// What `condition`, which was just computed, compared.
    fn comparison(&self, condition: &Expr, variables: &[Value], function: usize) -> Option<Compared> {
        let Expr::Call(Call { callee: Callee::Instruction(code), args, .. }) = condition else { return None };
        let (compared, values) = self.compared.as_ref()?;
        if compared != code {
            return None;
        }
        debug_assert!(variables.len() == self.block.functions[function].variables.len());
        let operand = |i: usize| {
            let name = match &args[i] {
                Expr::Variable(v) => Some(self.block.functions[function].variables[*v].clone()),
                _ => None,
            };
            Some((name, values[i].get()?))
        };
        matches!(*code, op::LT..=op::EQ).then_some(())?;
        Some(Compared { op: *code, operands: [operand(0)?, operand(1)?] })
    }

    fn expression(&mut self, e: &'a Expr, variables: &[Value]) -> Ran<Value> {
        match e {
            Expr::Variable(v) => Ok(variables[*v]),
            Expr::Literal(w) => Ok(Value::new(*w)),
            Expr::Call(_) => Ok(self.values(e, variables)?.first().copied().unwrap_or(Value::UNKNOWN)),
            Expr::Text(_) => Ok(Value::UNKNOWN),
        }
    }

    fn values(&mut self, e: &'a Expr, variables: &[Value]) -> Ran<Vec<Value>> {
        let Expr::Call(call) = e else { return Ok(vec![self.expression(e, variables)?]) };
        if let (Callee::DataSize | Callee::DataOffset, [Expr::Text(name)]) = (call.callee, call.args.as_slice()) {
            // The optimizer leaves out an object that no way through the code needs.
            let found = (self.object)(name).and_then(|bytes| match call.callee {
                Callee::DataSize => Some(bytes.len()),
                _ => self.code.windows(bytes.len().max(1)).position(|w| w == bytes),
            });
            return Ok(vec![found.map(word::of).into()]);
        }
        if let (Callee::LoadImmutable, [Expr::Text(name)]) = (call.callee, call.args.as_slice()) {
            return Ok(vec![self.immutables.get(name).copied().into()]);
        }
        let mut args = vec![Value::UNKNOWN; call.args.len()];
        for i in (0..args.len()).rev() {
            let depth = self.open.len();
            args[i] = match self.expression(&call.args[i], variables) {
                Err(Stop::Reverted { mut ends, data }) => {
                    // The generators let the last operand go first where nobody can tell. So if one before it fails
                    // with the same data, it is that one by the order of the language, and this one in the code.
                    for a in &call.args[..i] {
                        self.open.truncate(depth);
                        let before = (self.calls, self.writes);
                        if let Err(Stop::Reverted { ends: others, data: same }) = self.expression(a, variables)
                            && same == data
                            && before == (self.calls, self.writes)
                        {
                            ends.extend(others);
                        }
                    }
                    return Err(Stop::Reverted { ends, data });
                }
                value => value?,
            };
        }
        self.visit(call.mark)?;
        match call.callee {
            Callee::Function(index) => self.enter(call.mark, index, args),
            Callee::Instruction(code) => Ok(self.instruction(call.mark, code, &args)?.into_iter().collect()),
            Callee::MemoryGuard => Ok(args),
            Callee::DataCopy => {
                self.copy(&args[0], &args[1], &args[2], self.code)?;
                Ok(vec![])
            }
            // It changes only the copy of the runtime, which the creation then returns.
            Callee::SetImmutable => Ok(vec![]),
            Callee::DataSize | Callee::DataOffset | Callee::LoadImmutable => Err(Stop::Unknown),
        }
    }

    /// The end of the frame at `mark`.
    fn end(&self, mark: Option<usize>, passes_on: Option<usize>) -> End {
        End { mark, open: self.open.clone(), passes_on }
    }

    fn instruction(&mut self, mark: Option<usize>, code: u8, args: &[Value]) -> Ran<Option<Value>> {
        if self.is_through()
            && let Some(step) = self.halted.filter(|s| s.op == code)
            && same_operands(step, args)
        {
            let end = self.end(mark, None);
            if !self.halt.at.contains(&end) {
                self.halt.at.push(end);
            }
        }
        if is_call(code) {
            return self.call(mark, code, args).map(Some);
        }
        let words: Option<Vec<Word>> = args.iter().map(Value::get).collect();
        if let Some(count) = operands(code) {
            return Ok(Some(self.read(code, args, count)));
        }
        Ok(Some(match code {
            op::GAS | op::MSIZE => Value::UNKNOWN,
            op::LT..=op::EQ => {
                self.compared = Some((code, [args[0], args[1]]));
                words.and_then(|w| word::compute(code, &w)).into()
            }
            // Zero settles these whatever the other operand is.
            op::AND | op::MUL if args.iter().any(|a| a.get() == Some(ZERO)) => Value::new(ZERO),
            op::KECCAK256 => {
                let data = self.load(&args[0], &args[1])?;
                let known = data.iter().all(|b| b.known);
                let bytes: Vec<u8> = data.iter().map(|b| b.value).collect();
                known.then(|| keccak256(&bytes)).into()
            }
            op::MLOAD => {
                let bytes = self.load(&args[0], &Value::new(word::of(32)))?;
                let reply = bytes[0].reply.filter(|_| bytes.iter().all(|b| b.reply == bytes[0].reply));
                let known = bytes.iter().all(|b| b.known);
                Value { word: std::array::from_fn(|i| if known { bytes[i].value } else { 0 }), known, reply }
            }
            _ => {
                self.effect(mark, code, args)?;
                if let Some(result) = words.and_then(|w| word::compute(code, &w)) {
                    return Ok(Some(Value::new(result)));
                }
                // An unknown operand leaves the result unknown. What gives nothing gives it to nobody.
                return Ok(Some(Value::UNKNOWN));
            }
        }))
    }

    /// What the instruction does besides giving a value.
    fn effect(&mut self, mark: Option<usize>, code: u8, args: &[Value]) -> Ran<()> {
        match code {
            op::MSTORE => {
                let Value { word, known, reply } = args[1];
                let bytes = word.map(|value| Byte { value, known, reply });
                self.store(&args[0], &bytes)?;
            }
            op::MSTORE8 => {
                self.store(&args[0], &[Byte { value: args[1].word[31], known: args[1].known, reply: None }])?;
            }
            op::MCOPY => {
                let bytes = self.load(&args[1], &args[2])?;
                self.store(&args[0], &bytes)?;
            }
            op::CALLDATACOPY => {
                let frame = self.frame;
                self.copy(&args[0], &args[1], &args[2], frame.calldata.as_deref().ok_or(Stop::Unknown)?)?;
            }
            op::CODECOPY => self.copy(&args[0], &args[1], &args[2], self.code)?,
            op::EXTCODECOPY => {
                let size = self.size(&args[3])?;
                self.store(&args[1], &vec![Byte { value: 0, known: false, reply: None }; size])?;
            }
            op::RETURNDATACOPY => {
                let size = self.size(&args[2])?;
                let from = args[1].small().ok_or(Stop::Unknown)?;
                let last = self.calls.checked_sub(1);
                let reply = last.map(|i| i as u32);
                let data = last.map_or(Some([].as_slice()), |i| self.seen.calls[i].2.data.as_deref());
                let bytes: Vec<Byte> = match data {
                    Some(data) => {
                        // Past the end the EVM halts.
                        let part = data.get(from..from + size).ok_or(Stop::Differs)?;
                        part.iter().map(|b| Byte { value: *b, known: true, reply }).collect()
                    }
                    None => vec![Byte { value: 0, known: false, reply }; size],
                };
                self.store(&args[0], &bytes)?;
            }
            op::SSTORE | op::TSTORE => {
                let next = self.seen.writes.get(self.writes);
                let same = |(op, slot, value): &(u8, Word, Word)| {
                    let is = |a: &Value, w: &Word| a.get().is_none_or(|a| a == *w);
                    *op == code && is(&args[0], slot) && is(&args[1], value)
                };
                self.writes += usize::from(next.is_some_and(same));
                match args[0].get() {
                    Some(slot) => {
                        self.written.insert((code - 1, slot), args[1]);
                    }
                    None => self.blurred = true,
                }
            }
            op::REVERT => {
                let data = self.load(&args[0], &args[1])?;
                let reply = data.first().and_then(|b| b.reply).filter(|r| data.iter().all(|b| b.reply == Some(*r)));
                // Part of a reply is not that reply.
                let calls = &self.seen.calls;
                let whole = |i: &usize| calls[*i].2.data.as_ref().is_none_or(|d| d.len() == data.len());
                let passes_on = reply.map(|r| r as usize).filter(whole).map(|i| calls[i].0);
                return Err(Stop::Reverted { ends: vec![self.end(mark, passes_on)], data });
            }
            op::STOP | op::RETURN | op::INVALID | op::SELFDESTRUCT => return Err(Stop::Differs),
            _ => {}
        }
        Ok(())
    }

    fn read(&self, code: u8, args: &[Value], count: usize) -> Value {
        let frame = self.frame;
        let sized = |bytes: Option<usize>| bytes.map(word::of);
        // What the frame was given is known even if no instruction read it.
        let given = match code {
            op::CALLDATASIZE => sized(frame.calldata.as_ref().map(Vec::len)),
            op::CALLDATALOAD => frame.calldata.as_ref().zip(args[0].get()).map(|(data, at)| {
                let at = small(&at).unwrap_or(usize::MAX);
                std::array::from_fn(|i| at.checked_add(i).and_then(|i| data.get(i)).copied().unwrap_or(0))
            }),
            op::CODESIZE => Some(word::of(self.code.len())),
            op::CALLVALUE => frame.value,
            op::RETURNDATASIZE => match self.calls.checked_sub(1) {
                Some(last) => sized(self.seen.calls[last].2.data.as_ref().map(Vec::len)),
                None => Some(ZERO),
            },
            _ => None,
        };
        if given.is_some() {
            return given.into();
        }
        let Some(words) = args[..count].iter().map(Value::get).collect::<Option<Vec<Word>>>() else {
            return Value::UNKNOWN;
        };
        if matches!(code, op::SLOAD | op::TLOAD) {
            if self.blurred {
                return Value::UNKNOWN;
            }
            if let Some(value) = self.written.get(&(code, words[0])) {
                return *value;
            }
        }
        self.seen.reads.get(&(code, words, age(code, self.writers, self.calls))).copied().into()
    }

    /// A call of another contract, or a creation.
    fn call(&mut self, mark: Option<usize>, code: u8, args: &[Value]) -> Ran<Value> {
        let seen = self.seen;
        let Some((at, step, reply)) = seen.calls.get(self.calls) else { return Err(Stop::Past) };
        let input = if is_create(code) {
            1
        } else if matches!(code, op::CALL | op::CALLCODE) {
            3
        } else {
            2
        };
        let data = self.load(&args[input], &args[input + 1])?;
        let same = |b: &Data| b.len() == data.len() && b.iter().zip(&data).all(|(b, d)| d.is(b));
        if step.op != code || !same_operands(step, args) || !step.data.as_ref().is_none_or(same) {
            return Err(Stop::Differs);
        }
        self.calls += 1;
        if *at + 1 == self.frame.steps.len() {
            // The frame halted here.
            self.halt.at = vec![self.end(mark, None)];
            return Err(Stop::Past);
        }
        if self.frame.child(*at).is_some() && code != op::STATICCALL {
            self.writers += 1;
            self.written.clear();
            self.blurred = false;
        }
        if !is_create(code) {
            let size = self.size(&args[input + 3])?;
            let known = |value: u8| Byte { value, known: true, reply: None };
            let left: Vec<Byte> = match (&reply.data, &step.output) {
                (Some(data), _) => data.iter().copied().take(size).map(known).collect(),
                (None, Some(output)) => output.iter().map(known).collect(),
                (None, None) => vec![Byte { value: 0, known: false, reply: None }; size],
            };
            self.store(&args[input + 2], &left)?;
        }
        Ok(reply.success.into())
    }

    /// A size or offset in memory. No gas pays for one that is not `small`, so the frame halts there.
    fn size(&self, size: &Value) -> Ran<usize> {
        match small(&size.get().ok_or(Stop::Unknown)?) {
            Some(n) if n <= MEMORY => Ok(n),
            Some(_) => Err(Stop::Limit),
            None => Err(if self.halted.is_some() { Stop::Past } else { Stop::Differs }),
        }
    }

    /// Makes room for `size` bytes at `at`, and returns where that is.
    fn reach(&mut self, at: &Value, size: usize) -> Ran<usize> {
        if size == 0 {
            return Ok(0);
        }
        let at = self.size(at)?;
        let end = at + size;
        if end > MEMORY {
            return Err(Stop::Limit);
        }
        if self.memory.len() < end {
            self.memory.resize(end.next_multiple_of(32), Byte { value: 0, known: true, reply: None });
        }
        Ok(at)
    }

    fn load(&mut self, at: &Value, size: &Value) -> Ran<Vec<Byte>> {
        let size = self.size(size)?;
        let at = self.reach(at, size)?;
        Ok(self.memory[at..at + size].to_vec())
    }

    fn store(&mut self, at: &Value, bytes: &[Byte]) -> Ran<()> {
        let at = self.reach(at, bytes.len())?;
        self.memory[at..at + bytes.len()].copy_from_slice(bytes);
        Ok(())
    }

    /// Copies from `data`, which reads as zero past its end. From an unknown place it copies unknown bytes.
    fn copy(&mut self, to: &Value, from: &Value, size: &Value, data: &[u8]) -> Ran<()> {
        let size = self.size(size)?;
        let from = from.get().map(|w| small(&w).unwrap_or(usize::MAX));
        let at = |i: usize| match from {
            Some(from) => from.checked_add(i).and_then(|i| data.get(i)).copied().unwrap_or(0),
            None => 0,
        };
        let bytes: Vec<Byte> = (0..size).map(|i| Byte { value: at(i), known: from.is_some(), reply: None }).collect();
        self.store(to, &bytes)
    }
}

/// Whether `args` can be the operands of `step` that mean the same in both runs. Offsets in memory do not: the optimizer
/// lays it out in its own way.
fn same_operands(step: &Step, args: &[Value]) -> bool {
    let compared: &[usize] = match step.op {
        op::SSTORE | op::TSTORE => &[0, 1],
        op::SLOAD | op::TLOAD | op::BALANCE | op::EXTCODESIZE | op::EXTCODEHASH | op::EXTCODECOPY | op::CREATE => &[0],
        op::KECCAK256 => &[1],
        op::LOG0..=op::LOG4 => &[1, 2, 3, 4, 5],
        op::CALL | op::CALLCODE => &[1, 2],
        op::DELEGATECALL | op::STATICCALL => &[1],
        op::CREATE2 => &[0, 3],
        // The optimizer may compute the rest elsewhere, and another way.
        _ => return false,
    };
    compared.iter().filter(|i| **i < args.len()).all(|i| match (step.top(*i), args[*i].get()) {
        (Some(there), Some(here)) => *there == here,
        _ => true,
    })
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::super::trace::{ForgeChunk, from_forge};
    use super::super::yul::parse;
    use super::*;

    /// Gives `ask` a frame that ran `code` with `steps`: each instruction and its stack.
    fn ran<T>(code: &str, steps: &[(u8, &[&str])], memory: usize, ask: fn(&Setting) -> T) -> T {
        let yul = format!(
            "/// @use-src 0:\"a\"\nobject \"A\" {{ code {{ }}\n/// @use-src 0:\"a\"\nobject \"Runtime\" {{ code {{ {code} }} }} }}"
        );
        let [_, block] = parse(&yul).unwrap();
        let steps: Vec<_> = (steps.iter().enumerate())
            .map(|(pc, (op, stack))| json!({ "pc": pc, "op": op, "stack": stack, "memory": "0x", "immediate_bytes": null }))
            .collect();
        let chunk = json!([{ "address": "0xaa", "kind": "CALL", "calldata": "0x", "steps": steps }]);
        let mut trace = from_forge(&serde_json::from_value::<Vec<ForgeChunk>>(chunk).unwrap()).unwrap();
        trace.frames[0].memory = Some(memory);
        let frame = &trace.frames[0];
        ask(&Setting {
            block: &block,
            trace: &trace,
            frame,
            code: &[],
            object: &|_| None,
            shared: &|_| false,
            immutables: &HashMap::new(),
        })
    }

    /// The marks at which `code` can have reverted without data, after `steps`.
    fn ends(code: &str, steps: &[(u8, &[&str])]) -> Option<Vec<Option<usize>>> {
        let end: (u8, &[&str]) = (op::REVERT, &["0x0", "0x0"]);
        let found = ran(code, &[steps, &[end]].concat(), 0, reverts)?;
        Some(found.iter().map(|e| e.mark).collect())
    }

    #[test]
    fn what_the_trace_shows_decides_and_what_it_does_not_stays_open() {
        let code = "if sload(7) { /** @src 0:1:2 */ revert(0, 0) } /** @src 0:3:4 */ revert(0, 0)";
        assert_eq!(ends(code, &[(op::SLOAD, &["0x7"]), (op::POP, &["0x1"])]), Some(vec![Some(1)]));
        assert_eq!(ends(code, &[(op::SLOAD, &["0x7"]), (op::POP, &["0x0"])]), Some(vec![Some(3)]));
        // Another slot says nothing of this one.
        let mut both = ends(code, &[(op::SLOAD, &["0x8"]), (op::POP, &["0x1"])]).unwrap();
        both.sort_unstable();
        assert_eq!(both, [Some(1), Some(3)]);
        // A write that the trace shows happened before the end.
        let code = "if sload(7) { /** @src 0:1:2 */ revert(0, 0) } sstore(1, 2) /** @src 0:3:4 */ revert(0, 0)";
        assert_eq!(ends(code, &[(op::SSTORE, &["0x2", "0x1"])]), Some(vec![Some(3)]));
        assert_eq!(ends(code, &[(op::SSTORE, &["0x3", "0x1"])]), Some(vec![]));
    }

    #[test]
    fn too_many_ways_give_no_answer() {
        let code: String = (0..9).map(|i| format!("if sload({i}) {{ mstore({i}, 1) }} ")).collect();
        assert_eq!(ends(&format!("{code} /** @src 0:1:2 */ revert(0, 0)"), &[]), None);
    }

    /// An optimizer that drops the first read and keeps the second leaves the value before the write unknown.
    #[test]
    fn what_a_frame_wrote_is_not_what_was_there_before() {
        let code = "let old := sload(7) sstore(7, 5) if eq(old, 5) { /** @src 0:1:2 */ revert(0, 0) } \
                    /** @src 0:3:4 */ revert(0, 0)";
        let write: (u8, &[&str]) = (op::SSTORE, &["0x5", "0x7"]);
        let mut both = ends(code, &[write, (op::SLOAD, &["0x7"]), (op::POP, &["0x5"])]).unwrap();
        both.sort_unstable();
        assert_eq!(both, [Some(1), Some(3)]);
        // The same value, read before the write.
        assert_eq!(ends(code, &[(op::SLOAD, &["0x7"]), (op::POP, &["0x5"]), write]), Some(vec![Some(1)]));
    }

    #[test]
    fn a_way_that_meets_a_limit_is_not_ruled_out() {
        let end = "/** @src 0:3:4 */ revert(0, 0)";
        assert_eq!(ends(&format!("if gas() {{ return(0, 0) }} {end}"), &[]), Some(vec![Some(3)]));
        for way in ["for { } 1 { } { }", "deep()", "mstore(0x1000000, 1)", "mstore(0x2000000, 1)"] {
            let code = format!("if gas() {{ {way} revert(0, 0) }} {end} function deep() {{ deep() }}");
            assert_eq!(ends(&code, &[]), None, "{way}");
        }

        // Two loops, of which a frame that ran out of gas was in one.
        let hash = "{ pop(keccak256(0, 32)) }";
        let code = format!(
            "if gas() {{ /** @src 0:1:2 */ for {{ }} 1 {{ }} {hash} }} /** @src 0:3:4 */ for {{ }} 1 {{ }} {hash}"
        );
        let halt = ran(&code, &[(op::KECCAK256, &["0x20", "0x0"])], 0, halts).unwrap();
        assert!(halt.limited && halt.around.is_superset(&HashSet::from([1, 3])), "{halt:?}");

        // A run stops where the frame could not pay for the memory, unless the frame had as much.
        let code = "/** @src 0:1:2 */ mstore(0x1000000, 1) /** @src 0:3:4 */ for { } 1 { } { }";
        let steps: &[(u8, &[&str])] = &[(op::MSTORE, &["0x1", "0x1000000"])];
        let halt = ran(code, steps, 64, halts).unwrap();
        assert!(halt.limited && halt.around.contains(&1), "{halt:?}");
        assert!(ran(code, steps, MEMORY, halts).is_none());
    }
}
