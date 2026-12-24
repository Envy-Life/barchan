//! Statements and expressions of one function, on exact values.

use num_bigint::{BigInt, BigUint, Sign};

use crate::address::Address;
use crate::codegen::abi::keccak256;
use crate::lang::ir::{
    BinOp, Expr, ExprKind, FnId, Function, LocalId, Place, Projection, Region, Stmt, StmtKind, Try, Ty, panic,
};
use crate::mir::interp::interpret_all;

use super::abi;
use super::message::Context;
use super::storage::Spot;
use super::value::{Panic, Value, Word, binary, convert, decode, initial, unary, word_of};
use super::world::{Contract, Emitted, World, Write};
use super::{Budget, Log, NESTING, RunError, limb_count};

/// The result of a run that ended, with its logs and its stores in order.
pub(super) struct Finished<T> {
    pub value: T,
    pub logs: Vec<Emitted>,
    pub writes: Vec<Write>,
}

/// Why a call, or the whole run, ended without a result.
#[derive(Debug)]
pub(super) enum Stop {
    /// Undoes the current call, whose caller may go on.
    Revert(Vec<u8>),
    Error(RunError),
    /// The run nests more than `Run::levels`, which is less than `NESTING`.
    NeedsDeepStack,
}

impl Stop {
    /// The error, or `None` for a stop that is no error of the run.
    pub fn into_error(self) -> Option<RunError> {
        if let Stop::Error(e) = self { Some(e) } else { None }
    }
}

/// Why a peer stops before its reply. `Host` gives one, and `?` passes it on.
#[derive(Debug)]
pub struct Halt(pub(super) Stop);

impl Halt {
    /// The peer reverts with `data`.
    pub fn revert(data: impl Into<Vec<u8>>) -> Halt {
        Halt(Stop::Revert(data.into()))
    }
}

impl From<Stop> for Halt {
    fn from(stop: Stop) -> Halt {
        Halt(stop)
    }
}

pub(super) const EMPTY_REVERT: Stop = Stop::Revert(vec![]);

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

/// One active function of a contract.
pub(super) struct Frame<'f, 'p> {
    pub contract: &'f Contract<'p>,
    pub cx: &'f Context,
    f: &'p Function,
    /// One per local. A local is empty until its binding runs.
    locals: Vec<Option<Value>>,
}

impl Frame<'_, '_> {
    fn local(&self, local: LocalId) -> &Value {
        self.locals[local].as_ref().expect("checked: bound before use")
    }
}

/// A place whose indexes and keys are evaluated and checked.
struct Target<'p> {
    ty: &'p Ty,
    at: At,
}

enum At {
    Local {
        local: usize,
        path: Vec<usize>,
    },
    Stored(Spot),
    /// An index into `Program::immutables`.
    Immutable(usize),
}

/// One transaction in progress.
pub(super) struct Run<'w, 'p> {
    pub world: &'w mut World<'p>,
    pub origin: Address,
    steps_left: u64,
    /// The functions and peers that are active.
    pub calls: usize,
    /// The most nested calls, blocks and expressions that the current stack holds.
    levels: usize,
    nesting: usize,
}

impl<'w, 'p> Run<'w, 'p> {
    pub fn new(world: &'w mut World<'p>, origin: Address, levels: usize) -> Self {
        let steps_left = world.fuel;
        Run { world, origin, steps_left, calls: 0, levels, nesting: 0 }
    }

    /// Counts one step of the transaction's `fuel`.
    pub fn step(&mut self) -> Result<(), Stop> {
        self.steps(1)
    }

    /// Counts the words of a value that something made, copied or read, but for the first: work on one word is part of
    /// the statement's own step.
    pub fn charge(&mut self, value: &Value) -> Result<(), Stop> {
        self.steps(value.size() / 32 - 1)
    }

    fn steps(&mut self, count: usize) -> Result<(), Stop> {
        let count = u64::try_from(count).expect("a value has fewer than 2^64 words");
        self.steps_left = self.steps_left.checked_sub(count).ok_or(RunError::OutOfSteps { limit: self.world.fuel })?;
        Ok(())
    }

    /// Runs `f` one level deeper, unless the stack has no room for the level.
    pub fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T, Stop>) -> Result<T, Stop> {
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

    /// Counts one more active function or peer.
    pub fn enter(&mut self) -> Result<(), Stop> {
        if self.calls == self.world.call_depth {
            return Err(RunError::CallDepth { limit: self.world.call_depth }.into());
        }
        self.calls += 1;
        Ok(())
    }

    /// Runs a function of `contract`.
    pub fn call(&mut self, contract: &Contract<'p>, cx: &Context, id: FnId, args: Vec<Value>) -> Result<Value, Stop> {
        self.enter()?;
        let f: &'p Function = &contract.program.functions[id];
        let mut frame = Frame { contract, cx, f, locals: vec![None; f.locals.len()] };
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

    fn block(&mut self, stmts: &'p [Stmt], frame: &mut Frame<'_, 'p>) -> Result<Flow, Stop> {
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

    fn stmt(&mut self, stmt: &'p Stmt, frame: &mut Frame<'_, 'p>) -> Result<Flow, Stop> {
        self.step()?;
        match &stmt.kind {
            StmtKind::Let { local, value } => frame.locals[*local] = Some(self.eval(value, frame)?),
            StmtKind::LetTuple { locals, value } => {
                let parts = self.eval(value, frame)?.parts();
                bind_all(locals, parts, frame);
            }
            StmtKind::Assign { place, value } => {
                let value = self.eval(value, frame)?;
                let target = self.target(place, frame)?;
                self.assign(target, value, frame)?;
            }
            StmtKind::AssignTuple { places, value } => {
                let parts = self.eval(value, frame)?.parts();
                for (place, part) in places.iter().zip(parts) {
                    if let Some(place) = place {
                        let target = self.target(place, frame)?;
                        self.assign(target, part, frame)?;
                    }
                }
            }
            StmtKind::OpAssign { place, op, value } => {
                let rhs = self.eval(value, frame)?;
                let target = self.target(place, frame)?;
                let lhs = self.load(&target, frame)?;
                let value = binary(*op, lhs, rhs, target.ty)?;
                self.assign(target, value, frame)?;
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
            StmtKind::Push { place, value } => {
                let value = value.as_ref().map(|e| self.eval(e, frame)).transpose()?;
                let (element, spot) = self.stored_list(place, frame)?;
                self.push(frame, element, &spot, value)?;
            }
            StmtKind::Pop(place) => {
                let (element, spot) = self.stored_list(place, frame)?;
                self.pop(frame, element, &spot)?;
            }
            StmtKind::Delete(place) => {
                let target = self.target(place, frame)?;
                match &target.at {
                    At::Stored(spot) => self.clear(frame, target.ty, spot)?,
                    At::Local { .. } | At::Immutable(_) => {
                        let value = initial(frame.contract.program, target.ty);
                        self.charge(&value)?;
                        self.assign(target, value, frame)?;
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
            StmtKind::RevertWith(data) => return Err(Stop::Revert(self.eval(data, frame)?.data())),
            StmtKind::Try(attempt) => return self.attempt(attempt, frame),
            StmtKind::Emit { event, args } => {
                let program = frame.contract.program;
                let event = &program.events[*event];
                let signature = || keccak256(program.event_signature(event).as_bytes());
                let mut topics = if event.anonymous { vec![] } else { vec![signature()] };
                let (mut types, mut plain) = (vec![], vec![]);
                for (field, value) in event.fields.iter().zip(self.eval_all(args, frame)?) {
                    if field.indexed {
                        topics.push(abi::topic(&value));
                    } else {
                        types.push(&field.ty);
                        plain.push(value);
                    }
                }
                let data = abi::encode(program, types, &plain);
                Budget::new().take(data.len())?;
                self.log(frame.cx, Log { topics, data })?;
            }
        }
        Ok(Flow::Next)
    }

    /// Runs a `try` statement. Only a failure that the callee reports reaches a clause.
    fn attempt(&mut self, attempt: &'p Try, frame: &mut Frame<'_, 'p>) -> Result<Flow, Stop> {
        let data = match self.outward(&attempt.call, frame)? {
            Ok(value) => {
                self.charge(&value)?;
                bind_all(&attempt.results, value.components(&attempt.call.ty), frame);
                return self.block(&attempt.body, frame);
            }
            Err(data) => data,
        };
        let reason = attempt.error.as_ref().and_then(|catch| Some((catch, Value::Data(reason_of(&data)?))));
        let code = || attempt.panic.as_ref().and_then(|catch| Some((catch, Value::Num(panic_code(&data)?))));
        let any = || attempt.any.as_ref().map(|catch| (catch, Value::Data(data.clone())));
        let Some((catch, value)) = reason.or_else(code).or_else(any) else { return Err(Stop::Revert(data)) };
        bind(catch.local, value, frame);
        self.block(&catch.body, frame)
    }

    /// Runs a loop's body once. `Some` ends the loop's statement with that flow.
    fn iteration(&mut self, body: &'p [Stmt], frame: &mut Frame<'_, 'p>) -> Result<Option<Flow>, Stop> {
        self.step()?;
        Ok(match self.block(body, frame)? {
            Flow::Next | Flow::Continue => None,
            Flow::Break => Some(Flow::Next),
            flow @ Flow::Return(_) => Some(flow),
        })
    }

    pub fn eval_all(&mut self, exprs: &'p [Expr], frame: &mut Frame<'_, 'p>) -> Result<Vec<Value>, Stop> {
        exprs.iter().map(|e| self.eval(e, frame)).collect()
    }

    /// Evaluates `e` and counts the size of its value. What takes the value then does work in proportion, such as
    /// storing or encoding it, so nothing else needs to count that.
    pub fn eval(&mut self, e: &'p Expr, frame: &mut Frame<'_, 'p>) -> Result<Value, Stop> {
        let value = self.nested(|run| run.eval_kind(e, frame))?;
        self.charge(&value)?;
        Ok(value)
    }

    fn eval_kind(&mut self, e: &'p Expr, frame: &mut Frame<'_, 'p>) -> Result<Value, Stop> {
        Ok(match &e.kind {
            ExprKind::Builtin { op, args } => self.builtin(e, op, args, frame)?,
            ExprKind::Const(n) => {
                let word = word_of(n).expect("checked: a constant is below 2^256");
                decode(frame.contract.program, &e.ty, &word).expect("checked: a constant is canonical")
            }
            ExprKind::RepeatList(value, length) => {
                let value = self.eval(value, frame)?;
                let length = u64::try_from(self.eval(length, frame)?.num()).map_err(|_| Panic(panic::MEMORY))?;
                let length = usize::try_from(length).unwrap_or(usize::MAX);
                Budget::new().take_each(length, value.size())?;
                Value::Parts(vec![value; length])
            }
            ExprKind::StoredLength(place) => {
                let target = self.target(place, frame)?;
                let At::Stored(spot) = &target.at else { unreachable!("checked: a storage place") };
                Value::Num(self.stored_length(frame.cx, target.ty, spot)?.into())
            }
            ExprKind::Load(place) => {
                let target = self.target(place, frame)?;
                self.load(&target, frame)?
            }
            ExprKind::Project(base, projection) => {
                let mut parts = self.eval(base, frame)?.parts();
                let index = self.project(projection, parts.len(), frame)?;
                parts.swap_remove(index)
            }
            ExprKind::Caller => Value::Address(frame.cx.caller),
            ExprKind::This => Value::Address(frame.cx.this),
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
            ExprKind::Convert(value) => convert(frame.contract.program, self.eval(value, frame)?, &e.ty)?,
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
                let value = self.eval(value, frame)?;
                Budget::new().take_each(*n, value.size())?;
                Value::Parts(vec![value; *n])
            }
            ExprKind::Call { function, args } => {
                let args = self.eval_all(args, frame)?;
                self.call(frame.contract, frame.cx, *function, args)?
            }
            ExprKind::Item { item, args } => {
                let args = self.eval_all(args, frame)?;
                self.item(frame.contract, *item, args)?
            }
        })
    }

    /// Runs a Rattle function on the arguments' limbs, low limb first.
    fn item(&self, contract: &Contract<'p>, item: usize, args: Vec<Value>) -> Result<Value, Stop> {
        let item = &contract.program.items[item];
        let export = contract.items.expect("`Contract::new` checked the export");
        let f = export.function(&item.name).expect("`Contract::new` checked the export");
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
        let mut next = || limbs.next().expect("`Contract::new` checked the layout");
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
        Ok(Value::of_components(results))
    }

    /// The field or element that a projection selects from a value with `count` parts.
    fn project(&mut self, projection: &'p Projection, count: usize, frame: &mut Frame<'_, 'p>) -> Result<usize, Stop> {
        match projection {
            Projection::Field(i) => Ok(*i),
            Projection::Index { index, .. } | Projection::Element(index) => {
                let index = usize::try_from(self.eval(index, frame)?.num()).ok().filter(|i| *i < count);
                Ok(index.ok_or(Panic(panic::INDEX))?)
            }
            Projection::Key(_) => unreachable!("checked: only storage holds a mapping"),
        }
    }

    /// Evaluates a place's indexes and keys left to right, and checks each index before the next one runs.
    fn target(&mut self, place: &'p Place, frame: &mut Frame<'_, 'p>) -> Result<Target<'p>, Stop> {
        let program = frame.contract.program;
        match place {
            Place::Local { local, path } => {
                let mut ty = &frame.f.locals[*local].ty;
                let mut indexes = vec![];
                for projection in path {
                    let count = parts_at(frame.local(*local), &indexes).len();
                    let index = self.project(projection, count, frame)?;
                    indexes.push(index);
                    ty = match ty {
                        Ty::Struct(i) => &program.structs[*i].fields[index].1,
                        Ty::Array(element, _) | Ty::List(element) => element,
                        _ => unreachable!("checked: a path selects from compounds"),
                    };
                }
                Ok(Target { ty, at: At::Local { local: *local, path: indexes } })
            }
            Place::Storage { field, keys, path } => {
                let field = &program.storage[*field];
                let mut spot = Spot::of_field(field);
                for key in self.eval_all(keys, frame)? {
                    spot = spot.entry(&key);
                }
                let mut ty = &field.ty;
                for projection in path {
                    (ty, spot) = self.step_into(ty, &spot, projection, frame)?;
                }
                Ok(Target { ty, at: At::Stored(spot) })
            }
            Place::Immutable(i) => Ok(Target { ty: &program.immutables[*i].ty, at: At::Immutable(*i) }),
        }
    }

    /// The part of a stored value of type `ty` that a projection selects.
    fn step_into(
        &mut self,
        ty: &'p Ty,
        spot: &Spot,
        projection: &'p Projection,
        frame: &mut Frame<'_, 'p>,
    ) -> Result<(&'p Ty, Spot), Stop> {
        let program = frame.contract.program;
        Ok(match (ty, projection) {
            (Ty::Struct(i), Projection::Field(field)) => {
                (&program.structs[*i].fields[*field].1, spot.field(program, *i, *field))
            }
            (Ty::Array(element, len), Projection::Index { index, .. }) => {
                let index = self.eval(index, frame)?.amount();
                if index >= BigUint::from(*len) {
                    return Err(Panic(panic::INDEX).into());
                }
                (element, spot.element(program, element, &index))
            }
            (Ty::List(element), Projection::Element(index)) => {
                let index = self.eval(index, frame)?.amount();
                if index >= self.stored_length(frame.cx, ty, spot)? {
                    return Err(Panic(panic::INDEX).into());
                }
                (element, spot.data().element(program, element, &index))
            }
            (Ty::Map(_, value), Projection::Key(key)) => (value, spot.entry(&self.eval(key, frame)?)),
            _ => unreachable!("checked: {projection:?} selects from {ty:?}"),
        })
    }

    /// The element type and the place of a list in storage.
    fn stored_list(&mut self, place: &'p Place, frame: &mut Frame<'_, 'p>) -> Result<(&'p Ty, Spot), Stop> {
        match self.target(place, frame)? {
            Target { ty: Ty::List(element), at: At::Stored(spot) } => Ok((element, spot)),
            _ => unreachable!("checked: a list in storage"),
        }
    }

    fn load(&self, target: &Target<'p>, frame: &Frame<'_, 'p>) -> Result<Value, Stop> {
        match &target.at {
            At::Local { local, path } => Ok(part_at(frame.local(*local), path).clone()),
            At::Stored(spot) => self.load_stored(frame, target.ty, spot, &mut Budget::new()),
            At::Immutable(i) => Ok(frame.cx.immutables.borrow()[*i].clone()),
        }
    }

    fn assign(&mut self, target: Target<'p>, new: Value, frame: &mut Frame<'_, 'p>) -> Result<(), Stop> {
        match target.at {
            At::Local { local, path } => {
                let mut value = frame.locals[local].as_mut().expect("checked: bound before use");
                for index in path {
                    let Value::Parts(parts) = value else { unreachable!("checked: a path selects from compounds") };
                    value = &mut parts[index];
                }
                *value = new;
                Ok(())
            }
            At::Stored(spot) => self.save(frame, target.ty, &spot, new),
            At::Immutable(i) => {
                frame.cx.immutables.borrow_mut()[i] = new;
                Ok(())
            }
        }
    }

    /// Stores to the running account. The EVM ends a static call that tries.
    pub fn store(&mut self, cx: &Context, region: Region, slot: Word, word: Word) -> Result<(), Stop> {
        if cx.is_static {
            return Err(EMPTY_REVERT);
        }
        self.world.store(region, cx.this, slot, word);
        Ok(())
    }

    /// Logs from the running account. The EVM ends a static call that tries.
    pub fn log(&mut self, cx: &Context, log: Log) -> Result<(), Stop> {
        if cx.is_static {
            return Err(EMPTY_REVERT);
        }
        self.world.log(cx.this, log);
        Ok(())
    }
}

/// The part of `value` behind `path`.
fn part_at<'v>(value: &'v Value, path: &[usize]) -> &'v Value {
    path.iter().fold(value, |value, index| &parts_at(value, &[])[*index])
}

/// The parts of the compound value behind `path`.
fn parts_at<'v>(value: &'v Value, path: &[usize]) -> &'v [Value] {
    let Value::Parts(parts) = part_at(value, path) else { unreachable!("checked: a path selects from compounds") };
    parts
}

/// Binds each value to its local. No local drops the value.
fn bind_all(locals: &[Option<LocalId>], values: Vec<Value>, frame: &mut Frame) {
    for (local, value) in locals.iter().zip(values) {
        bind(*local, value, frame);
    }
}

fn bind(local: Option<LocalId>, value: Value, frame: &mut Frame) {
    if let Some(local) = local {
        frame.locals[local] = Some(value);
    }
}

/// The first four bytes of the hash of `Error(string)`.
const REASON_SELECTOR: [u8; 4] = [0x08, 0xc3, 0x79, 0xa0];

/// The reason in the data of an `Error(string)` revert. Solidity wants room for an offset and a length, even when the
/// offset points at itself.
fn reason_of(data: &[u8]) -> Option<Vec<u8>> {
    let args = data.strip_prefix(&REASON_SELECTOR).filter(|args| args.len() >= 64)?;
    abi::decode_reason(args)
}

/// The code in the data of a `Panic(uint256)` revert.
fn panic_code(data: &[u8]) -> Option<BigInt> {
    let args = data.strip_prefix(&panic::SELECTOR)?;
    Some(BigInt::from_bytes_be(Sign::Plus, args.get(..32)?))
}
