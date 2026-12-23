//! Lowers functions and statements.
//!
//! Words live on the stack, `bytes` and `string` values past the frames (`abi`), and structs and arrays in the
//! function's frame: a block of memory with a fixed size, taken from the free memory pointer on entry and given back on
//! return. Every local and temporary has a fixed place in it, so a loop needs no more memory than one iteration, and a
//! recursive call has its own frame.
//!
//! The EVM reaches only the top 16 words of the stack. A function that may need more is lowered again to keep its
//! words in the frame too (`Home`).

use super::effects;
use super::expr::is_simple;
use super::ops::{self, Helpers};
use super::tree::{Func, S, Y, drop_releases, free_memory, revert_empty, run};
use crate::codegen::abi::keccak256;
use crate::lang::ir::{
    BinOp, Expr, ExprKind, Function, LocalId, Place, Program, Projection, Stmt, StmtKind, Ty, panic,
};

/// Where a function keeps its words.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Home {
    Stack,
    Frame,
    /// The frame, for a function that is split into parts (`parts`). It also takes and gives every word in memory, so
    /// that parts share only pointers.
    Parts,
}

/// Where a function's results go.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Results {
    /// Yul results, one per word.
    Stack(usize),
    /// Memory at the last argument, all words in order.
    Out,
}

/// How a function is called.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Signature {
    /// The one argument points to a block with one word per parameter. The function may overwrite the block.
    pub args_in_memory: bool,
    pub results: Results,
}

impl Signature {
    /// A struct or array parameter is a pointer, which the function only reads through.
    pub fn of(f: &Function, home: Home) -> Signature {
        let (max_params, max_results) = match home {
            Home::Stack => (8, 4),
            Home::Frame => (2, 2),
            Home::Parts => (0, 0),
        };
        let types = f.result.components();
        let on_stack = types.len() <= max_results && types.iter().all(Ty::is_simple);
        Signature {
            args_in_memory: f.params.len() > max_params,
            results: if on_stack { Results::Stack(types.len()) } else { Results::Out },
        }
    }
}

/// A place for one word that a function assigns.
#[derive(Debug, Clone)]
pub enum Word {
    Var(String),
    /// The word in memory at this pointer.
    At(Y),
}

impl Word {
    /// The word's value now.
    pub fn read(&self) -> Y {
        match self {
            Word::Var(name) => Y::var(name),
            Word::At(at) => Y::load(at.clone()),
        }
    }

    /// Assigns the word, which `declare` or `Lower::fresh` introduced.
    pub fn set(&self, y: Y) -> S {
        match self {
            Word::Var(name) => S::Set(vec![name.clone()], y),
            Word::At(at) => run("mstore", [at.clone(), y]),
        }
    }

    /// Introduces the word with a first value.
    pub fn declare(&self, y: Y) -> S {
        match self {
            Word::Var(name) => S::Let(vec![name.clone()], Some(y)),
            Word::At(_) => self.set(y),
        }
    }
}

/// Where a local is.
#[derive(Debug, Clone)]
enum Loc {
    Word(Word),
    /// A struct or array at this pointer: in the frame, or an immutable one that the local shares with a value that
    /// nothing changes while the local lives.
    At(Y),
}

pub(super) struct Lower<'a> {
    pub(super) p: &'a Program,
    pub(super) f: &'a Function,
    pub(super) sigs: &'a [Signature],
    pub(super) helpers: &'a mut Helpers,
    /// The Yul object of each of `Program::children`.
    pub(super) objects: &'a [String],
    /// The function's words are in its frame.
    pub(super) spill: bool,
    /// The statements of the block under construction.
    pub(super) out: Vec<S>,
    /// Where this function's results go.
    results: Results,
    locals: Vec<Option<Loc>>,
    /// Mapping slots that the current assignment uses more than once, each with the temporary that holds it.
    pub(super) shared_slots: Vec<(Y, Y)>,
    names: usize,
    /// The frame's words in use here, and the most in use anywhere.
    top: usize,
    size: usize,
}

/// Lowers function `id`.
pub fn lower(
    p: &Program,
    id: usize,
    sigs: &[Signature],
    helpers: &mut Helpers,
    objects: &[String],
    home: Home,
) -> Func {
    let f = &p.functions[id];
    let sig = sigs[id];
    let mut l = Lower {
        p,
        f,
        sigs,
        helpers,
        objects,
        spill: home != Home::Stack,
        out: vec![],
        results: sig.results,
        locals: vec![None; f.locals.len()],
        shared_slots: vec![],
        names: 0,
        top: 0,
        size: 0,
    };
    let mut params: Vec<String> = vec![];
    for (i, id) in f.params.iter().enumerate() {
        let word = if sig.args_in_memory {
            Word::At(Y::var("args").offset(i))
        } else {
            params.push(local_name(f, *id));
            Word::Var(local_name(f, *id))
        };
        l.bind_param(*id, word);
    }
    if sig.args_in_memory {
        params.push("args".to_owned());
    }
    let results = match sig.results {
        Results::Stack(n) => (0..n).map(result_name).collect(),
        Results::Out => {
            params.push("out".to_owned());
            vec![]
        }
    };
    l.body(&f.body);
    // The last return falls through.
    if l.out.last() == Some(&S::Leave) {
        l.out.pop();
    } else if l.out.last() != Some(&revert_empty()) {
        l.out.push(S::Release);
    }
    let mut body = l.out;
    // A `bytes` or `string` result may lie past the frame, so the memory of such a call stays in use.
    if l.size == 0 || f.result.components().iter().any(Ty::is_dynamic) {
        drop_releases(&mut body);
    }
    if l.size > 0 {
        let end = Y::var("frame").offset(l.size);
        let enter = [S::Let(vec!["frame".to_owned()], Some(free_memory())), run("mstore", [Y::num(64), end])];
        body.splice(0..0, enter);
    }
    let comment = format!("{} ({})", f.name, super::position(p, f.span));
    Func { name: super::function_name(f), comment, params, results, body }
}

fn local_name(f: &Function, id: LocalId) -> String {
    format!("v_{}_{id}", f.locals[id].name)
}

fn result_name(i: usize) -> String {
    format!("r_{i}")
}

impl Lower<'_> {
    /// `words` words of the frame, until the enclosing scope ends.
    pub(super) fn alloc(&mut self, words: usize) -> Y {
        let at = Y::var("frame").offset(self.top);
        self.top += words;
        self.size = self.size.max(self.top);
        at
    }

    /// A new variable name.
    pub(super) fn name(&mut self) -> String {
        self.names += 1;
        format!("t_{}", self.names)
    }

    /// A word for a temporary value, not yet declared.
    pub(super) fn temporary(&mut self) -> Word {
        if self.spill { Word::At(self.alloc(1)) } else { Word::Var(self.name()) }
    }

    /// As `temporary`, if `needed`.
    pub(super) fn temporary_if(&mut self, needed: bool) -> Option<Word> {
        needed.then(|| self.temporary())
    }

    /// A declared word without a value.
    pub(super) fn fresh(&mut self) -> Word {
        let word = self.temporary();
        self.declare_empty(&word);
        word
    }

    fn declare_empty(&mut self, word: &Word) {
        if let Word::Var(name) = word {
            self.out.push(S::Let(vec![name.clone()], None));
        }
    }

    pub(super) fn assign(&mut self, word: &Word, y: Y) {
        self.out.push(word.set(y));
    }

    pub(super) fn word_loc(&self, id: LocalId) -> &Word {
        match &self.locals[id] {
            Some(Loc::Word(word)) => word,
            other => unreachable!("checked: {} is a bound word, not {other:?}", self.f.locals[id].name),
        }
    }

    /// The pointer to a local struct or array.
    pub(super) fn aggregate_loc(&self, id: LocalId) -> Y {
        match &self.locals[id] {
            Some(Loc::At(at)) => at.clone(),
            other => unreachable!("checked: {} is a bound value, not {other:?}", self.f.locals[id].name),
        }
    }

    /// Runs `f` with an empty block and returns the statements it adds. Its temporaries end with it.
    pub(super) fn collect<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (Vec<S>, T) {
        let (outer, top) = (std::mem::take(&mut self.out), self.top);
        let value = f(self);
        self.top = top;
        (std::mem::replace(&mut self.out, outer), value)
    }

    /// Runs `f` so that its temporaries end with it, in a block if it declares variables.
    pub(super) fn scoped(&mut self, f: impl FnOnce(&mut Self)) {
        let (stmts, ()) = self.collect(f);
        if stmts.iter().any(|s| matches!(s, S::Let(..))) {
            self.out.push(S::Block(stmts));
        } else {
            self.out.extend(stmts);
        }
    }

    /// Binds a parameter. A mutable struct or array is copied, since the pointer leads to the caller's value.
    fn bind_param(&mut self, id: LocalId, word: Word) {
        let local = &self.f.locals[id];
        self.locals[id] = Some(if local.ty.is_simple() {
            Loc::Word(word)
        } else if local.mutable {
            Loc::At(self.copied(word.read(), self.p.words(&local.ty)))
        } else {
            Loc::At(word.read())
        });
    }

    /// The place for a new local word.
    pub(super) fn local_word(&mut self, id: LocalId) -> Word {
        let word = if self.spill { Word::At(self.alloc(1)) } else { Word::Var(local_name(self.f, id)) };
        self.locals[id] = Some(Loc::Word(word.clone()));
        word
    }

    fn local_aggregate(&mut self, id: LocalId) -> Y {
        let at = self.alloc(self.p.words(&self.f.locals[id].ty));
        self.locals[id] = Some(Loc::At(at.clone()));
        at
    }

    /// A block: its locals end with it.
    pub(super) fn body(&mut self, stmts: &[Stmt]) {
        let top = self.top;
        stmts.iter().for_each(|s| self.stmt(s));
        self.top = top;
    }

    fn block(&mut self, stmts: &[Stmt]) -> Vec<S> {
        self.collect(|l| l.body(stmts)).0
    }

    fn stmt(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Let { local, value } => self.bind_local(*local, value),
            StmtKind::LetTuple { locals, value } => self.bind_tuple(locals, value),
            StmtKind::Push { .. } | StmtKind::Pop(_) | StmtKind::Delete(_) => todo!("RFC 0034"),
            StmtKind::Assign { place, value } => self.scoped(|l| {
                l.share_slots(std::slice::from_ref(place), value);
                l.assign_place(place, value);
                l.shared_slots.clear();
            }),
            StmtKind::AssignTuple { places, value } => self.scoped(|l| {
                l.share_slots(places.iter().flatten(), value);
                l.assign_tuple(places, value);
                l.shared_slots.clear();
            }),
            StmtKind::OpAssign { place, op, value } => self.scoped(|l| l.op_assign(place, *op, value)),
            StmtKind::Expr(e) => self.scoped(|l| l.discard(e)),
            StmtKind::If { cond, then_body, else_body } => {
                let other = if else_body.is_empty() { None } else { Some(else_body) };
                self.scoped(|l| l.branch(cond, then_body, other, |l, body| l.body(body)));
            }
            StmtKind::While { cond, body } => {
                let (mut pre, y) = self.collect(|l| l.word(cond));
                let body = self.block(body);
                let (cond, body) = if pre.is_empty() {
                    (y, body)
                } else {
                    pre.push(S::If(y.negated(), vec![S::Break]));
                    pre.extend(body);
                    (Y::num(1), pre)
                };
                self.out.push(S::For { init: vec![], cond, post: vec![], body });
            }
            StmtKind::ForRange { local, start, end, body } => self.scoped(|l| {
                let [first, end] = l.operands([start, end]).try_into().expect("two bounds");
                let (word, limit) = (l.local_word(*local), l.temporary());
                let mut init = vec![word.declare(first)];
                let end = if matches!(end, Y::Num(_)) {
                    end
                } else {
                    init.push(limit.declare(end));
                    limit.read()
                };
                // The variable stays below the bound, so the last increment cannot overflow.
                let post = vec![word.set(Y::call("add", [word.read(), Y::num(1)]))];
                let body = l.block(body);
                l.out.push(S::For { init, cond: Y::call("lt", [word.read(), end]), post, body });
            }),
            StmtKind::ForEach { local, array, body } => self.scoped(|l| l.for_each(*local, array, body)),
            StmtKind::Break => self.out.push(S::Break),
            StmtKind::Continue => self.out.push(S::Continue),
            StmtKind::Return(value) => {
                if let Some(e) = value {
                    self.set_results(e);
                }
                self.out.extend([S::Release, S::Leave]);
            }
            StmtKind::Require(e) => self.scoped(|l| {
                let y = l.word(e);
                l.out.push(S::If(y.negated(), vec![revert_empty()]));
            }),
            StmtKind::Assert(e) => self.scoped(|l| {
                let y = l.word(e);
                let fail = S::Do(ops::panic_call(panic::ASSERT));
                l.out.push(S::If(y.negated(), vec![fail]));
            }),
            StmtKind::Revert => self.out.push(revert_empty()),
            StmtKind::RevertWith(e) => self.scoped(|l| {
                let data = l.word(e);
                l.out.push(run("revert_with", [data]));
            }),
            StmtKind::Try(t) => self.scoped(|l| l.attempt(t)),
            StmtKind::Emit { event, args } => self.scoped(|l| l.emit(*event, args)),
        }
    }

    fn bind_local(&mut self, id: LocalId, value: &Expr) {
        if !value.ty.is_simple() {
            let at = self.local_aggregate(id);
            self.scoped(|l| l.evaluate_into(&at, value));
            return;
        }
        let word = self.local_word(id);
        let (mut stmts, y) = self.collect(|l| l.word(value));
        if stmts.iter().any(|s| matches!(s, S::Let(..))) {
            self.declare_empty(&word);
            stmts.push(word.set(y));
            self.out.push(S::Block(stmts));
        } else {
            self.out.extend(stmts);
            self.out.push(word.declare(y));
        }
    }

    fn bind_tuple(&mut self, locals: &[Option<LocalId>], value: &Expr) {
        // The new locals are invisible to every element, so binding them one by one is unobservable.
        if let ExprKind::Tuple(values) = &value.kind {
            for (local, value) in locals.iter().zip(values) {
                match local {
                    Some(id) => self.bind_local(*id, value),
                    None => self.scoped(|l| l.discard(value)),
                }
            }
            return;
        }
        for id in locals.iter().flatten() {
            if self.f.locals[*id].ty.is_simple() {
                let word = self.local_word(*id);
                self.declare_empty(&word);
            } else {
                self.local_aggregate(*id);
            }
        }
        self.scoped(|l| {
            let components = l.components(value);
            for (local, y) in locals.iter().zip(components) {
                if let Some(local) = *local {
                    l.store(&Place::Local { local, path: vec![] }, y);
                }
            }
        });
    }

    fn place_type(&self, place: &Place) -> &Ty {
        match place {
            Place::Storage { field, .. } => &self.p.storage[*field].ty,
            Place::Local { local, path } => path.iter().fold(&self.f.locals[*local].ty, |ty, proj| match (proj, ty) {
                (Projection::Field(i), Ty::Struct(s)) => &self.p.structs[*s].fields[*i].1,
                (Projection::Index { .. }, Ty::Array(element, _)) => element,
                _ => unreachable!("checked: a projection fits its type"),
            }),
        }
    }

    /// Hashes the slot of each mapping entry that an assignment both reads and writes once, before the assignment.
    /// Hashing has no effect that a program could see. The keys must be the same at both places.
    fn share_slots<'e>(&mut self, places: impl IntoIterator<Item = &'e Place>, value: &Expr) {
        for place in places {
            let Some(slot) = self.fixed_slot(place) else { continue };
            let reads = |e: &Expr| matches!(&e.kind, ExprKind::Load(p) if self.fixed_slot(p).as_ref() == Some(&slot));
            if any(value, &reads) && !self.shared_slots.iter().any(|(s, _)| *s == slot) {
                let at = self.snapshot(slot.clone());
                self.shared_slots.push((slot, at));
            }
        }
    }

    /// The slot of a mapping entry whose keys have one value in the whole function and are free to read.
    fn fixed_slot(&self, place: &Place) -> Option<Y> {
        let Place::Storage { field, keys, .. } = place else { return None };
        let key = |e: &Expr| match &e.kind {
            ExprKind::Const(n) => Some(ops::literal(n)),
            ExprKind::Caller => Some(Y::call("caller", [])),
            ExprKind::Load(Place::Local { local, path }) if path.is_empty() && !self.f.locals[*local].mutable => {
                Some(self.word_loc(*local).read())
            }
            _ => None,
        };
        let keys: Vec<Y> = keys.iter().map(key).collect::<Option<_>>()?;
        if keys.is_empty() { None } else { Some(ops::map_slot(&self.p.storage[*field].slot, keys)) }
    }

    fn assign_place(&mut self, place: &Place, value: &Expr) {
        let address = effects::address(self.p, place);
        if !value.ty.is_simple()
            && let Place::Local { local, .. } = place
            && address.is_none()
            && !mentions(value, *local)
        {
            let at = self.place_pointer(place);
            self.evaluate_into(&at, value);
            return;
        }
        let y = self.value(value);
        let y = self.before(y, effects::of(self.p, value), address);
        self.store(place, y);
    }

    fn op_assign(&mut self, place: &Place, op: BinOp, value: &Expr) {
        let later = effects::address(self.p, place)
            | effects::load(self.p, place)
            | effects::binary(op, self.place_type(place));
        let y = self.word(value);
        let y = self.before(y, effects::of(self.p, value), later);
        let ty = self.place_type(place).clone();
        let apply = |l: &mut Self, old: Y| ops::binary(l.p, l.helpers, op, &ty, old, y);
        match place {
            Place::Local { local, path } if path.is_empty() => {
                let word = self.word_loc(*local).clone();
                let y = apply(self, word.read());
                self.assign(&word, y);
            }
            Place::Local { .. } => {
                let at = self.place_pointer(place);
                let at = self.bind(at);
                let y = apply(self, Y::load(at.clone()));
                self.out.push(run("mstore", [at, y]));
            }
            Place::Storage { field, keys, .. } => {
                let slot = self.slot(*field, keys);
                let slot = self.bind(slot);
                let old = self.load_slot(*field, slot.clone());
                let y = apply(self, old);
                self.out.push(run("sstore", [slot, y]));
            }
        }
    }

    /// Stores a word, or copies the struct or array that `y` points to.
    fn store(&mut self, place: &Place, y: Y) {
        match place {
            Place::Local { local, path } if path.is_empty() && self.f.locals[*local].ty.is_simple() => {
                let word = self.word_loc(*local).clone();
                self.assign(&word, y);
            }
            Place::Local { .. } => {
                let at = self.place_pointer(place);
                let ty = self.place_type(place);
                if ty.is_simple() {
                    self.out.push(run("mstore", [at, y]));
                } else {
                    self.copy(at, y, self.p.words(ty));
                }
            }
            Place::Storage { field, keys, .. } => {
                let slot = self.slot(*field, keys);
                self.out.push(run("sstore", [slot, y]));
            }
        }
    }

    fn assign_tuple(&mut self, places: &[Option<Place>], value: &Expr) {
        let Ty::Tuple(types) = &value.ty else { unreachable!("checked: a tuple") };
        let mut values = self.components(value);
        // An element may name a target that an earlier store changes, so take every value first. A call's
        // results are already apart from every place.
        if !matches!(value.kind, ExprKind::Call { .. } | ExprKind::Item { .. } | ExprKind::Builtin { .. }) {
            for (y, ty) in values.iter_mut().zip(types) {
                let value = y.clone();
                *y = if ty.is_simple() { self.snapshot(value) } else { self.copied(value, self.p.words(ty)) };
            }
        }
        for (place, y) in places.iter().zip(values) {
            if let Some(place) = place {
                self.store(place, y);
            }
        }
    }

    /// Evaluates `e` for its effects.
    fn discard(&mut self, e: &Expr) {
        if e.ty == Ty::Unit {
            match &e.kind {
                ExprKind::Call { function, args } => {
                    let call = self.call(*function, args, None);
                    self.out.push(S::Do(call));
                }
                ExprKind::Builtin { op, args } => drop(self.builtin(op, args, &e.ty)),
                _ => unreachable!("checked: only a call has no value"),
            }
            return;
        }
        for y in self.components(e) {
            if !is_simple(&y) {
                self.out.push(run("pop", [y]));
            }
        }
    }

    fn for_each(&mut self, local: LocalId, array: &Expr, body: &[Stmt]) {
        let Ty::Array(element, len) = &array.ty else { unreachable!("checked: an array") };
        let words = self.p.words(element);
        let mut start = self.pointer(array);
        if root(array).is_some_and(|id| assigns(body, id)) {
            start = self.copied(start, len * words);
        }
        let (at, end) = (self.temporary(), self.temporary());
        let init = vec![at.declare(start), end.declare(at.read().offset(len * words))];
        let post = vec![at.set(at.read().offset(words))];
        let (body, ()) = self.collect(|l| {
            if element.is_simple() {
                let word = l.local_word(local);
                l.out.push(word.declare(Y::load(at.read())));
            } else {
                l.locals[local] = Some(Loc::At(at.read()));
            }
            l.body(body);
        });
        self.out.push(S::For { init, cond: Y::call("lt", [at.read(), end.read()]), post, body });
    }

    /// Evaluates a returned value into the function's results.
    fn set_results(&mut self, e: &Expr) {
        let Results::Stack(count) = self.results else {
            self.scoped(|l| l.evaluate_into(&Y::var("out"), e));
            return;
        };
        let set = |l: &mut Self, i: usize, y: Y| l.out.push(S::Set(vec![result_name(i)], y));
        match &e.kind {
            // Nothing reads a result, so setting them one by one is unobservable.
            ExprKind::Tuple(values) => {
                for (i, value) in values.iter().enumerate() {
                    self.scoped(|l| {
                        let y = l.word(value);
                        set(l, i, y);
                    });
                }
            }
            _ => self.scoped(|l| {
                if let Some(call) = l.multi_call(e) {
                    l.out.push(S::Set((0..count).map(result_name).collect(), call));
                } else {
                    let values = l.components(e);
                    values.into_iter().enumerate().for_each(|(i, y)| set(l, i, y));
                }
            }),
        }
    }

    fn emit(&mut self, event: usize, args: &[Expr]) {
        let event = &self.p.events[event];
        let values = self.operands(args);
        let topic = keccak256(self.p.event_signature(event).as_bytes());
        let (mut topics, mut data) = (vec![Y::num(format!("0x{}", hex::encode(topic)))], vec![]);
        for ((y, arg), field) in values.into_iter().zip(args).zip(&event.fields) {
            // The data may go where `map_slot` works, so evaluate everything that could call it first.
            let y = if effects::of(self.p, arg).is_none() { y } else { self.bind(y) };
            if field.indexed { topics.push(y) } else { data.push(y) }
        }
        let size = 32 * data.len();
        // Two words fit in the scratch space. More go past the frame, which nothing uses here.
        let at = if data.len() <= 2 { Y::num(0) } else { free_memory() };
        let at = if self.spill { at } else { self.bind(at) };
        for (i, y) in data.into_iter().enumerate() {
            let to = if let Y::Num(_) = at { Y::num(32 * i) } else { at.clone().offset(i) };
            self.out.push(run("mstore", [to, y]));
        }
        let name = format!("log{}", topics.len());
        let mut log = vec![at, Y::num(size)];
        log.extend(topics);
        self.out.push(run(&name, log));
    }
}

/// The local whose memory `pointer(e)` may lead to.
fn root(e: &Expr) -> Option<LocalId> {
    match &e.kind {
        ExprKind::Load(Place::Local { local, .. }) => Some(*local),
        ExprKind::Project(e, _) => root(e),
        _ => None,
    }
}

/// Whether some statement assigns to `id` or part of it.
fn assigns(stmts: &[Stmt], id: LocalId) -> bool {
    let is = |place: &Place| matches!(place, Place::Local { local, .. } if *local == id);
    stmts.iter().any(|s| match &s.kind {
        StmtKind::Assign { place, .. } | StmtKind::OpAssign { place, .. } => is(place),
        StmtKind::AssignTuple { places, .. } => places.iter().flatten().any(is),
        StmtKind::If { then_body, else_body, .. } => assigns(then_body, id) || assigns(else_body, id),
        StmtKind::While { body, .. } | StmtKind::ForRange { body, .. } | StmtKind::ForEach { body, .. } => {
            assigns(body, id)
        }
        StmtKind::Try(t) => assigns(&t.body, id) || t.catches().any(|c| assigns(&c.body, id)),
        _ => false,
    })
}

/// Whether `e` reads `id` or part of it.
fn mentions(e: &Expr, id: LocalId) -> bool {
    any(e, &|e| matches!(&e.kind, ExprKind::Load(Place::Local { local, .. }) if *local == id))
}

/// Whether `is` holds for `e` or an expression inside it.
fn any(e: &Expr, is: &impl Fn(&Expr) -> bool) -> bool {
    let within = |es: &[Expr]| es.iter().any(|e| any(e, is));
    let in_index = |proj: &Projection| matches!(proj, Projection::Index { index, .. } if any(index, is));
    is(e)
        || match &e.kind {
            ExprKind::Const(_) | ExprKind::Caller | ExprKind::This => false,
            ExprKind::Load(Place::Local { path, .. }) => path.iter().any(in_index),
            ExprKind::Load(Place::Storage { keys, .. }) => within(keys),
            ExprKind::RepeatList(..) | ExprKind::StoredLength(_) => todo!("RFC 0034"),
            ExprKind::Project(e, proj) => any(e, is) || in_index(proj),
            ExprKind::Unary(_, a) | ExprKind::Convert(a) | ExprKind::Repeat(a) => any(a, is),
            ExprKind::Binary(_, a, b) => any(a, is) || any(b, is),
            ExprKind::Conditional(c, a, b) => any(c, is) || any(a, is) || any(b, is),
            ExprKind::Struct(fields) => fields.iter().any(|(_, e)| any(e, is)),
            ExprKind::Array(es) | ExprKind::Tuple(es) => within(es),
            ExprKind::Call { args, .. } | ExprKind::Item { args, .. } | ExprKind::Builtin { args, .. } => within(args),
        }
}
