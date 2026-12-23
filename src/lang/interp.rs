//! Runs a checked program on the host, for tests and for comparison with the compiled bytecode.
//!
//! It follows `docs/language.md` on exact values (`value`) and turns them into words only for calldata, results,
//! storage and logs. It shares no lowering or arithmetic with `yul`.
//!
//! An `Outcome` is what a node would report: the call returned or reverted. Reaching one of the interpreter's own
//! limits is a `RunError` instead, so a test can't mistake a call that was cut short for one that finished.

#[cfg(test)]
mod tests;
mod value;

use std::collections::{BTreeMap, HashMap};
use std::fmt;

use anyhow::{Result, bail};
use num_bigint::{BigInt, BigUint};

use super::ir::{BinOp, Expr, ExprKind, FnId, Function, Place, Program, Projection, Stmt, StmtKind, Ty, panic};
use crate::address::Address;
use crate::codegen::abi::keccak256;
use crate::mir::export::Export;
use crate::mir::interp::interpret_all;
use crate::mir::validate::validate_export;
use value::{Panic, Value, binary, convert, decode, unary, word_of};

pub use value::Word;

/// Storage by slot. A slot that is absent holds zero, and no entry is zero.
pub type Storage = BTreeMap<Word, Word>;

/// The default `Machine::fuel`.
pub const FUEL: u64 = 10_000_000;
/// The default `Machine::call_depth`. The EVM stack has 1,024 slots and every active call keeps a return address on
/// it, so deployed code fails before it gets this deep.
pub const CALL_DEPTH: usize = 1024;

/// Nested calls, blocks and expressions that a run may use on the caller's own stack. A deeper run starts again on a
/// thread.
const SHALLOW: usize = 32;
/// The most nested calls, blocks and expressions, whatever the call depth.
const NESTING: usize = 1 << 14;
/// Stack for one nesting level. An unoptimized build takes several KiB. The system commits pages only when used.
const LEVEL_STACK: usize = 32 << 10;

/// A log without its address, which is always the machine's.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Log {
    /// The event's signature hash, then its indexed fields.
    pub topics: Vec<Word>,
    /// The other fields.
    pub data: Vec<u8>,
}

/// What a transaction would do.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Returned {
        data: Vec<u8>,
        logs: Vec<Log>,
        /// Every store in order, including those that change nothing.
        writes: Vec<(Word, Word)>,
    },
    /// Storage is as before the call.
    Reverted { data: Vec<u8> },
}

/// The interpreter could not finish, so the program has no result here.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RunError {
    /// The run needs more than `limit` steps (`Machine::fuel`).
    OutOfSteps { limit: u64 },
    /// The run needs more than `limit` active calls (`Machine::call_depth`).
    CallDepth { limit: usize },
    /// The run nests more than `limit` calls, blocks and expressions.
    Nesting { limit: usize },
    /// The run needs a deeper stack than its caller's, and the system refused the thread for it.
    NoThread { reason: String },
    /// The program has no such function. The checker keeps only reachable ones.
    UnknownFunction(String),
    /// The arguments given to `call_function` or `construct` are not values of the parameters' types.
    Arguments(String),
}

impl fmt::Display for RunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RunError::OutOfSteps { limit } => write!(f, "the interpreter reached its limit of {limit} steps"),
            RunError::CallDepth { limit } => write!(f, "the interpreter reached its limit of {limit} active calls"),
            RunError::Nesting { limit } => write!(f, "the interpreter reached its limit of {limit} nested evaluations"),
            RunError::NoThread { reason } => write!(f, "the interpreter could not start a thread: {reason}"),
            RunError::UnknownFunction(name) => write!(f, "the program has no function `{name}`"),
            RunError::Arguments(what) => f.write_str(what),
        }
    }
}

impl std::error::Error for RunError {}

/// One deployed contract and its storage.
#[derive(Debug, Clone)]
pub struct Machine<'p> {
    program: &'p Program,
    items: Option<&'p Export>,
    selectors: BTreeMap<[u8; 4], FnId>,
    storage: Storage,
    /// The contract's own address, which `this` reads.
    pub address: Address,
    /// The most steps one call may take. Each statement that starts is a step, and so is each loop iteration whose
    /// body starts.
    pub fuel: u64,
    /// The most calls that may be active at once, the entry point included.
    pub call_depth: usize,
    /// The stack of a deep run's thread, in bytes. Only tests change it.
    deep_stack: usize,
    /// The threads started so far.
    #[cfg(test)]
    threads: usize,
}

impl<'p> Machine<'p> {
    /// A machine with empty storage. `items` holds the Rattle functions behind `program.items`, and may be `None`
    /// when the program declares none.
    pub fn new(program: &'p Program, items: Option<&'p Export>, address: Address) -> Result<Machine<'p>> {
        check_items(program, items)?;
        let mut selectors = BTreeMap::new();
        for entry in &program.entries {
            let hash = keccak256(program.signature(entry).as_bytes());
            let selector = [hash[0], hash[1], hash[2], hash[3]];
            if selectors.insert(selector, entry.function).is_some() {
                bail!("two entry points have the selector 0x{}", hex::encode(selector));
            }
        }
        let storage = Storage::new();
        Ok(Machine {
            program,
            items,
            selectors,
            storage,
            address,
            fuel: FUEL,
            call_depth: CALL_DEPTH,
            deep_stack: NESTING * LEVEL_STACK,
            #[cfg(test)]
            threads: 0,
        })
    }

    pub fn storage(&self) -> &Storage {
        &self.storage
    }

    /// Overwrites one slot from outside the program, e.g. with a word that no program would store.
    pub fn set_storage(&mut self, slot: Word, word: Word) {
        store(&mut self.storage, slot, word);
    }

    /// Runs the creation code. Each argument is one ABI word, canonical or not.
    pub fn construct(&mut self, caller: Address, args: &[BigUint]) -> Result<Outcome, RunError> {
        let mut words = vec![];
        for arg in args {
            words.extend(argument_word(arg)?);
        }
        match self.program.constructor {
            Some(f) => self.enter(caller, f, &words),
            None => Ok(Outcome::Returned { data: vec![], logs: vec![], writes: vec![] }),
        }
    }

    /// Calls the deployed contract with raw calldata and no value.
    pub fn call(&mut self, caller: Address, calldata: &[u8]) -> Result<Outcome, RunError> {
        let entry =
            calldata.split_first_chunk().and_then(|(selector, args)| Some((*self.selectors.get(selector)?, args)));
        match entry {
            Some((f, args)) => self.enter(caller, f, args),
            None => Ok(Outcome::Reverted { data: vec![] }),
        }
    }

    /// Runs one function by its qualified name, whatever its visibility. A compound parameter takes its words in
    /// order, and so does the result. Unlike calldata, the words must be exactly the parameters'.
    pub fn call_function(&mut self, caller: Address, name: &str, args: &[BigUint]) -> Result<Outcome, RunError> {
        let functions = &self.program.functions;
        let id =
            functions.iter().position(|f| f.name == name).ok_or_else(|| RunError::UnknownFunction(name.to_owned()))?;
        let f = &functions[id];
        let types = || f.params.iter().map(|p| &f.locals[*p].ty);
        let expected: usize = types().map(|ty| self.program.words(ty)).sum();
        if args.len() != expected {
            return Err(RunError::Arguments(format!("`{name}` takes {expected} words, not {}", args.len())));
        }
        let words = args.iter().map(argument_word).collect::<Result<Vec<_>, _>>()?;
        let mut words = words.into_iter();
        let mut values = vec![];
        for ty in types() {
            let value = assemble(self.program, ty, &mut words);
            values.push(value.ok_or_else(|| RunError::Arguments(format!("noncanonical argument of `{name}`")))?);
        }
        self.run(caller, id, values)
    }

    /// Decodes the arguments as the ABI does, then runs `f`.
    fn enter(&mut self, caller: Address, id: FnId, args: &[u8]) -> Result<Outcome, RunError> {
        let f = &self.program.functions[id];
        let mut values = vec![];
        for (i, param) in f.params.iter().enumerate() {
            let word = args.get(32 * i..32 * (i + 1)).map(|w| w.try_into().expect("32 bytes"));
            match word.and_then(|word| decode(self.program, &f.locals[*param].ty, &word)) {
                Some(value) => values.push(value),
                None => return Ok(Outcome::Reverted { data: vec![] }),
            }
        }
        self.run(caller, id, values)
    }

    /// Runs `f`, and stores what it wrote only when it returns.
    ///
    /// The first attempt uses the caller's stack. If the run nests too deeply for that, the attempt is dropped whole
    /// and the run starts again on one thread whose stack holds every level that `NESTING` admits. An attempt only
    /// reads the machine, so nothing of a dropped one survives.
    fn run(&mut self, caller: Address, f: FnId, args: Vec<Value>) -> Result<Outcome, RunError> {
        let mut result = self.attempt(caller, f, args.clone(), SHALLOW);
        if matches!(result, Err(Stop::NeedsDeepStack)) {
            result = self.attempt_on_thread(caller, f, args)?;
            #[cfg(test)]
            {
                self.threads += 1;
            }
        }
        match result {
            Ok((result, logs, writes)) => {
                let mut data = vec![];
                flatten(&result, &mut data);
                for (slot, word) in &writes {
                    store(&mut self.storage, *slot, *word);
                }
                Ok(Outcome::Returned { data, logs, writes })
            }
            Err(Stop::Revert(data)) => Ok(Outcome::Reverted { data }),
            Err(Stop::Error(e)) => Err(e),
            Err(Stop::NeedsDeepStack) => unreachable!("the thread's stack holds every admitted level"),
        }
    }

    /// Runs `f` once from the machine's state, with at most `levels` nested calls, blocks and expressions.
    fn attempt(&self, caller: Address, f: FnId, args: Vec<Value>, levels: usize) -> Result<Finished, Stop> {
        let mut run = Run {
            program: self.program,
            items: self.items,
            this: self.address,
            caller,
            storage: &self.storage,
            written: HashMap::new(),
            logs: vec![],
            writes: vec![],
            fuel: self.fuel,
            steps_left: self.fuel,
            call_depth: self.call_depth,
            calls: 0,
            levels,
            nesting: 0,
        };
        let result = run.call(f, args)?;
        Ok((result, run.logs, run.writes))
    }

    /// `attempt` with every level that `NESTING` admits, on a thread with the stack for them.
    fn attempt_on_thread(
        &self,
        caller: Address,
        f: FnId,
        args: Vec<Value>,
    ) -> Result<Result<Finished, Stop>, RunError> {
        std::thread::scope(|scope| {
            let thread = std::thread::Builder::new()
                .stack_size(self.deep_stack)
                .spawn_scoped(scope, || self.attempt(caller, f, args, NESTING))
                .map_err(|e| RunError::NoThread { reason: e.to_string() })?;
            Ok(thread.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
        })
    }
}

/// Fails unless every declared item is a validated function of the export with the declared word layout.
fn check_items(program: &Program, items: Option<&Export>) -> Result<()> {
    if let Some(export) = items {
        validate_export(export)?;
    }
    for item in &program.items {
        let Some(f) = items.and_then(|export| export.function(&item.name)) else {
            bail!("the export has no function `{}`", item.name);
        };
        let scalars = |types: &[Ty]| types.iter().map(limb_count).sum::<usize>();
        if f.params.len() != scalars(&item.params) || f.result.scalars() != scalars(&item.results) {
            bail!("the exported `{}` does not have the declared parameters and results", item.name);
        }
    }
    Ok(())
}

/// A `uint256` is two `u128` limbs, and a `uint64` or `bool` one scalar.
fn limb_count(ty: &Ty) -> usize {
    if *ty == Ty::Uint(256) { 2 } else { 1 }
}

fn argument_word(arg: &BigUint) -> Result<Word, RunError> {
    word_of(arg).ok_or_else(|| RunError::Arguments(format!("argument {arg} is not below 2^256")))
}

/// Reads a value from its words in order. `None` when one is not canonical.
fn assemble(program: &Program, ty: &Ty, words: &mut std::vec::IntoIter<Word>) -> Option<Value> {
    let parts: Vec<&Ty> = match ty {
        Ty::Struct(i) => program.structs[*i].fields.iter().map(|(_, ty)| ty).collect(),
        Ty::Array(ty, n) => vec![&**ty; *n],
        _ => return decode(program, ty, &words.next().expect("the caller counted the words")),
    };
    parts.into_iter().map(|ty| assemble(program, ty, words)).collect::<Option<_>>().map(Value::Parts)
}

/// Appends the value's words in order.
fn flatten(value: &Value, out: &mut Vec<u8>) {
    match value {
        Value::Parts(parts) => parts.iter().for_each(|part| flatten(part, out)),
        word => out.extend(word.encode()),
    }
}

fn store(storage: &mut Storage, slot: Word, word: Word) {
    if word == [0; 32] {
        storage.remove(&slot);
    } else {
        storage.insert(slot, word);
    }
}

/// The result of a run that returned, its logs and its stores in order.
type Finished = (Value, Vec<Log>, Vec<(Word, Word)>);

/// Why a run ended without a result.
enum Stop {
    Revert(Vec<u8>),
    Error(RunError),
    /// The run nests more than `Run::levels`, which is less than `NESTING`.
    NeedsDeepStack,
}

const EMPTY_REVERT: Stop = Stop::Revert(vec![]);

impl From<Panic> for Stop {
    fn from(Panic(code): Panic) -> Stop {
        let mut data = panic::SELECTOR.to_vec();
        data.extend([0; 31]);
        data.push(code);
        Stop::Revert(data)
    }
}

impl From<RunError> for Stop {
    fn from(e: RunError) -> Stop {
        Stop::Error(e)
    }
}

/// How a statement ended.
enum Flow {
    Next,
    Break,
    Continue,
    Return(Value),
}

/// One active call.
struct Frame<'p> {
    f: &'p Function,
    /// One per local. A local is empty until its binding runs.
    locals: Vec<Option<Value>>,
}

/// A place whose indexes and keys are evaluated and checked.
struct Target<'p> {
    ty: &'p Ty,
    at: At,
}

enum At {
    Local { local: usize, path: Vec<usize> },
    Slot(Word),
}

/// One transaction in progress.
struct Run<'p> {
    program: &'p Program,
    items: Option<&'p Export>,
    this: Address,
    caller: Address,
    /// Storage before the transaction.
    storage: &'p Storage,
    /// The last word stored in each slot since then, which may be zero.
    written: HashMap<Word, Word>,
    logs: Vec<Log>,
    writes: Vec<(Word, Word)>,
    fuel: u64,
    steps_left: u64,
    call_depth: usize,
    calls: usize,
    /// The most nested calls, blocks and expressions that the current stack holds.
    levels: usize,
    nesting: usize,
}

impl<'p> Run<'p> {
    fn step(&mut self) -> Result<(), Stop> {
        self.steps_left = self.steps_left.checked_sub(1).ok_or(RunError::OutOfSteps { limit: self.fuel })?;
        Ok(())
    }

    /// Runs `f` one level deeper, unless the stack has no room for the level.
    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T, Stop>) -> Result<T, Stop> {
        if self.nesting == NESTING {
            return Err(RunError::Nesting { limit: NESTING }.into());
        }
        if self.nesting == self.levels {
            return Err(Stop::NeedsDeepStack);
        }
        self.nesting += 1;
        let result = f(self);
        self.nesting -= 1;
        result
    }

    fn call(&mut self, id: FnId, args: Vec<Value>) -> Result<Value, Stop> {
        if self.calls == self.call_depth {
            return Err(RunError::CallDepth { limit: self.call_depth }.into());
        }
        self.calls += 1;
        let f: &'p Function = &self.program.functions[id];
        let mut frame = Frame { f, locals: vec![None; f.locals.len()] };
        for (param, arg) in f.params.iter().zip(args) {
            frame.locals[*param] = Some(arg);
        }
        let flow = self.block(&f.body, &mut frame)?;
        self.calls -= 1;
        match flow {
            Flow::Return(value) => Ok(value),
            Flow::Next if f.result == Ty::Unit => Ok(Value::UNIT),
            _ => unreachable!("checked: `{}` returns on every path", f.name),
        }
    }

    fn block(&mut self, stmts: &'p [Stmt], frame: &mut Frame<'p>) -> Result<Flow, Stop> {
        self.nested(|run| {
            for stmt in stmts {
                match run.stmt(stmt, frame)? {
                    Flow::Next => {}
                    flow => return Ok(flow),
                }
            }
            Ok(Flow::Next)
        })
    }

    fn stmt(&mut self, stmt: &'p Stmt, frame: &mut Frame<'p>) -> Result<Flow, Stop> {
        self.step()?;
        match &stmt.kind {
            StmtKind::RevertWith(_) | StmtKind::Try(_) => todo!("RFC 0035"),
            StmtKind::Let { local, value } => frame.locals[*local] = Some(self.eval(value, frame)?),
            StmtKind::LetTuple { locals, value } => {
                let parts = self.eval(value, frame)?.parts();
                for (local, part) in locals.iter().zip(parts) {
                    if let Some(local) = local {
                        frame.locals[*local] = Some(part);
                    }
                }
            }
            StmtKind::Assign { place, value } => {
                let value = self.eval(value, frame)?;
                let target = self.target(place, frame)?;
                self.assign(target, value, frame);
            }
            StmtKind::AssignTuple { places, value } => {
                let parts = self.eval(value, frame)?.parts();
                for (place, part) in places.iter().zip(parts) {
                    if let Some(place) = place {
                        let target = self.target(place, frame)?;
                        self.assign(target, part, frame);
                    }
                }
            }
            StmtKind::OpAssign { place, op, value } => {
                let rhs = self.eval(value, frame)?;
                let target = self.target(place, frame)?;
                let lhs = self.load(&target, frame)?;
                let value = binary(*op, lhs, rhs, target.ty)?;
                self.assign(target, value, frame);
            }
            StmtKind::Expr(e) => drop(self.eval(e, frame)?),
            StmtKind::If { cond, then_body, else_body } => {
                let body = if self.eval(cond, frame)?.bool() { then_body } else { else_body };
                return self.block(body, frame);
            }
            StmtKind::While { cond, body } => {
                while self.eval(cond, frame)?.bool() {
                    if let Some(flow) = self.iteration(body, frame)? {
                        return Ok(flow);
                    }
                }
            }
            StmtKind::ForRange { local, start, end, body } => {
                let mut i = self.eval(start, frame)?.num();
                let end = self.eval(end, frame)?.num();
                while i < end {
                    frame.locals[*local] = Some(Value::Num(i.clone()));
                    if let Some(flow) = self.iteration(body, frame)? {
                        return Ok(flow);
                    }
                    i += 1;
                }
            }
            StmtKind::ForEach { local, array, body } => {
                for element in self.eval(array, frame)?.parts() {
                    frame.locals[*local] = Some(element);
                    if let Some(flow) = self.iteration(body, frame)? {
                        return Ok(flow);
                    }
                }
            }
            StmtKind::Break => return Ok(Flow::Break),
            StmtKind::Continue => return Ok(Flow::Continue),
            StmtKind::Return(value) => {
                let value = value.as_ref().map_or(Ok(Value::UNIT), |e| self.eval(e, frame))?;
                return Ok(Flow::Return(value));
            }
            StmtKind::Require(cond) => {
                if !self.eval(cond, frame)?.bool() {
                    return Err(EMPTY_REVERT);
                }
            }
            StmtKind::Assert(cond) => {
                if !self.eval(cond, frame)?.bool() {
                    return Err(Panic(panic::ASSERT).into());
                }
            }
            StmtKind::Revert => return Err(EMPTY_REVERT),
            StmtKind::Emit { event, args } => {
                let event = &self.program.events[*event];
                let mut log =
                    Log { topics: vec![keccak256(self.program.event_signature(event).as_bytes())], data: vec![] };
                for (field, value) in event.fields.iter().zip(self.eval_all(args, frame)?) {
                    if field.indexed {
                        log.topics.push(value.encode());
                    } else {
                        log.data.extend(value.encode());
                    }
                }
                self.logs.push(log);
            }
        }
        Ok(Flow::Next)
    }

    /// Runs a loop's body once. `Some` ends the loop's statement with that flow.
    fn iteration(&mut self, body: &'p [Stmt], frame: &mut Frame<'p>) -> Result<Option<Flow>, Stop> {
        self.step()?;
        Ok(match self.block(body, frame)? {
            Flow::Next | Flow::Continue => None,
            Flow::Break => Some(Flow::Next),
            flow @ Flow::Return(_) => Some(flow),
        })
    }

    fn eval_all(&mut self, exprs: &'p [Expr], frame: &mut Frame<'p>) -> Result<Vec<Value>, Stop> {
        exprs.iter().map(|e| self.eval(e, frame)).collect()
    }

    fn eval(&mut self, e: &'p Expr, frame: &mut Frame<'p>) -> Result<Value, Stop> {
        self.nested(|run| run.eval_kind(e, frame))
    }

    fn eval_kind(&mut self, e: &'p Expr, frame: &mut Frame<'p>) -> Result<Value, Stop> {
        Ok(match &e.kind {
            ExprKind::Builtin { .. } => todo!("RFC 0035"),
            ExprKind::Const(n) => {
                let word = word_of(n).expect("checked: a constant is below 2^256");
                decode(self.program, &e.ty, &word).expect("checked: a constant is canonical")
            }
            ExprKind::Load(place) => {
                let target = self.target(place, frame)?;
                self.load(&target, frame)?
            }
            ExprKind::Project(base, projection) => {
                let mut parts = self.eval(base, frame)?.parts();
                let index = self.project(projection, frame)?;
                parts.swap_remove(index)
            }
            ExprKind::Caller => Value::Address(self.caller),
            ExprKind::This => Value::Address(self.this),
            ExprKind::Unary(op, operand) => unary(*op, self.eval(operand, frame)?, &e.ty)?,
            ExprKind::Binary(BinOp::And, lhs, rhs) => {
                Value::Bool(self.eval(lhs, frame)?.bool() && self.eval(rhs, frame)?.bool())
            }
            ExprKind::Binary(BinOp::Or, lhs, rhs) => {
                Value::Bool(self.eval(lhs, frame)?.bool() || self.eval(rhs, frame)?.bool())
            }
            ExprKind::Binary(op, lhs, rhs) => {
                let a = self.eval(lhs, frame)?;
                let b = self.eval(rhs, frame)?;
                binary(*op, a, b, &lhs.ty)?
            }
            ExprKind::Conditional(cond, then, otherwise) => {
                let arm = if self.eval(cond, frame)?.bool() { then } else { otherwise };
                self.eval(arm, frame)?
            }
            ExprKind::Convert(value) => convert(self.program, self.eval(value, frame)?, &e.ty)?,
            ExprKind::Struct(fields) => {
                let mut parts = vec![Value::UNIT; fields.len()];
                for (index, value) in fields {
                    parts[*index] = self.eval(value, frame)?;
                }
                Value::Parts(parts)
            }
            ExprKind::Array(parts) | ExprKind::Tuple(parts) => Value::Parts(self.eval_all(parts, frame)?),
            ExprKind::Repeat(value) => {
                let Ty::Array(_, n) = &e.ty else { unreachable!("checked: `[e; N]` is an array") };
                Value::Parts(vec![self.eval(value, frame)?; *n])
            }
            ExprKind::Call { function, args } => {
                let args = self.eval_all(args, frame)?;
                self.call(*function, args)?
            }
            ExprKind::Item { item, args } => {
                let args = self.eval_all(args, frame)?;
                self.item(*item, args)?
            }
        })
    }

    /// Runs a Rattle function on the arguments' limbs, low limb first.
    fn item(&mut self, item: usize, args: Vec<Value>) -> Result<Value, Stop> {
        let item = &self.program.items[item];
        let export = self.items.expect("`Machine::new` checked the export");
        let f = export.function(&item.name).expect("`Machine::new` checked the export");
        let mut limbs = vec![];
        for (ty, arg) in item.params.iter().zip(&args) {
            let word = arg.encode();
            let (high, low) = word.split_at(16);
            let limb = |bytes: &[u8]| u128::from_be_bytes(bytes.try_into().expect("16 bytes"));
            limbs.push(limb(low));
            if limb_count(ty) == 2 {
                limbs.push(limb(high));
            }
        }
        let mut limbs = interpret_all(f, &export.functions, &limbs).ok_or(EMPTY_REVERT)?.into_iter();
        let mut next = || limbs.next().expect("`Machine::new` checked the layout");
        let mut results: Vec<Value> = vec![];
        for ty in &item.results {
            results.push(match ty {
                Ty::Bool => Value::Bool(next() != 0),
                _ => {
                    let low = BigInt::from(next());
                    Value::Num(if limb_count(ty) == 2 { low + (BigInt::from(next()) << 128) } else { low })
                }
            });
        }
        Ok(if results.len() == 1 { results.remove(0) } else { Value::Parts(results) })
    }

    /// The field or element that a projection selects.
    fn project(&mut self, projection: &'p Projection, frame: &mut Frame<'p>) -> Result<usize, Stop> {
        match projection {
            Projection::Field(i) => Ok(*i),
            Projection::Index { index, len } => {
                let index = usize::try_from(self.eval(index, frame)?.num()).ok().filter(|i| i < len);
                Ok(index.ok_or(Panic(panic::INDEX))?)
            }
        }
    }

    /// Evaluates a place's indexes and keys left to right, and checks each index before the next one runs.
    fn target(&mut self, place: &'p Place, frame: &mut Frame<'p>) -> Result<Target<'p>, Stop> {
        match place {
            Place::Local { local, path } => {
                let mut ty = &frame.f.locals[*local].ty;
                let mut indexes = vec![];
                for projection in path {
                    let index = self.project(projection, frame)?;
                    indexes.push(index);
                    ty = match ty {
                        Ty::Struct(i) => &self.program.structs[*i].fields[index].1,
                        Ty::Array(element, _) => element,
                        _ => unreachable!("checked: a path selects from compounds"),
                    };
                }
                Ok(Target { ty, at: At::Local { local: *local, path: indexes } })
            }
            Place::Storage { field, keys } => {
                let field = &self.program.storage[*field];
                let mut slot = word_of(&field.slot).expect("checked: a slot is below 2^256");
                for key in self.eval_all(keys, frame)? {
                    slot = keccak256(&[key.encode(), slot].concat());
                }
                Ok(Target { ty: &field.ty, at: At::Slot(slot) })
            }
        }
    }

    fn load(&self, target: &Target, frame: &Frame<'p>) -> Result<Value, Stop> {
        match &target.at {
            At::Local { local, path } => {
                let mut value = frame.locals[*local].as_ref().expect("checked: bound before use");
                for index in path {
                    let Value::Parts(parts) = value else { unreachable!("checked: a path selects from compounds") };
                    value = &parts[*index];
                }
                Ok(value.clone())
            }
            At::Slot(slot) => {
                let word = self.written.get(slot).or_else(|| self.storage.get(slot)).copied().unwrap_or_default();
                decode(self.program, target.ty, &word).ok_or(EMPTY_REVERT)
            }
        }
    }

    fn assign(&mut self, target: Target, new: Value, frame: &mut Frame<'p>) {
        match target.at {
            At::Local { local, path } => {
                let mut value = frame.locals[local].as_mut().expect("checked: bound before use");
                for index in path {
                    let Value::Parts(parts) = value else { unreachable!("checked: a path selects from compounds") };
                    value = &mut parts[index];
                }
                *value = new;
            }
            At::Slot(slot) => {
                let word = new.encode();
                self.written.insert(slot, word);
                self.writes.push((slot, word));
            }
        }
    }
}
