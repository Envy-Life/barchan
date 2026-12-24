//! Lowers functions and statements.
//!
//! Words live on the stack, `bytes` and `string` values past the frames (`abi`), and structs and arrays in the
//! function's frame: a block of memory with a fixed size, taken from the free memory pointer on entry and given back on
//! return. Every local and temporary has a fixed place in it, so a loop needs no more memory than one iteration, and a
//! recursive call has its own frame.
//!
//! The EVM reaches only the top 16 words of the stack. A function that may need more is lowered again to keep its
//! words in the frame too (`Home`).

use super::codec;
use super::effects::{self, Effects};
use super::expr::is_simple;
use super::immutable;
use super::memory::{self, has_list, has_pointer, in_one_word};
use super::ops::{self, Helpers};
use super::storage::Location;
use super::tree::{self, At, Func, S, Y, drop_releases, free_memory, revert_empty, run};
use crate::codegen::abi::keccak256;
use crate::lang::ir::{
    BinOp, Expr, ExprKind, Function, LocalId, Place, Program, Projection, Stmt, StmtKind, Ty, panic,
};
use crate::sourcemap::origin::{Origin, Precision, Role};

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
        let on_stack = types.len() <= max_results && types.iter().all(in_one_word);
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
    // A `[T]`, `bytes` or `string` in the result may lie past the frame, so the memory of such a call stays in use.
    if l.size == 0 || has_pointer(p, &f.result) {
        drop_releases(&mut body);
    }
    if l.size > 0 {
        let end = Y::var("frame").offset(l.size);
        let enter = [S::Let(vec!["frame".to_owned()], Some(free_memory())), run("mstore", [Y::num(64), end])];
        body.splice(0..0, enter);
    }
    let comment = format!("{} ({})", f.name, super::position(p, f.span));
    let owner = Origin { role: Role::Compute, precision: Precision::Declaration, span: Some(f.span) };
    Func { name: super::function_name(f), comment, params, results, body, owner }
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
        self.locals[id] = Some(if in_one_word(&local.ty) {
            if self.changes(id) {
                let own = self.own_list(&local.ty, word.read());
                self.assign(&word, own);
            }
            Loc::Word(word)
        } else if local.mutable {
            Loc::At(self.copied_value(word.read(), &local.ty, self.changes(id)))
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

    /// Binds a value that no other local shares.
    pub(super) fn bind_new(&mut self, id: LocalId, y: Y) {
        if in_one_word(&self.f.locals[id].ty) {
            let word = self.local_word(id);
            self.out.push(word.declare(y));
        } else {
            self.locals[id] = Some(Loc::At(y));
        }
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
        let role = match &s.kind {
            StmtKind::Require(_) => Role::Require,
            StmtKind::Assert(_) => Role::Assert,
            StmtKind::Revert | StmtKind::RevertWith(_) => Role::Revert,
            _ => Role::Compute,
        };
        let start = self.out.len();
        self.lower_stmt(s);
        tree::stamp(&mut self.out[start..], At::new(Precision::Statement, s.span, role));
    }

    fn lower_stmt(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Let { local, value } => self.bind_local(*local, value),
            StmtKind::LetTuple { locals, value } => self.bind_tuple(locals, value),
            StmtKind::Push { place, value } => self.scoped(|l| l.push(place, value.as_ref())),
            StmtKind::Pop(place) => self.scoped(|l| {
                let (list, element) = l.list(place);
                let last = l.snapshot(Y::call("shrink", [list.slot.clone()]));
                l.clear_stored(&list.list_data().element(l.p, &element, last), &element);
            }),
            StmtKind::Delete(place) => self.scoped(|l| l.delete(place)),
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
                    pre.push(S::when(y.negated(), [S::Break]));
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
                l.out.push(S::when(y.negated(), [revert_empty()]));
            }),
            StmtKind::Assert(e) => self.scoped(|l| {
                let y = l.word(e);
                let fail = S::Do(ops::panic_call(panic::ASSERT));
                l.out.push(S::when(y.negated(), [fail]));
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
        let own = self.needs_copy(value, self.changes(id));
        if !in_one_word(&value.ty) {
            let at = self.local_aggregate(id);
            self.scoped(|l| {
                l.evaluate_into(&at, value);
                l.own_lists(&at, &value.ty, own);
            });
            return;
        }
        let word = self.local_word(id);
        let (mut stmts, y) = self.collect(|l| {
            let y = l.word(value);
            if own { l.own_list(&value.ty, y) } else { y }
        });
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
            if in_one_word(&self.f.locals[*id].ty) {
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
                    let own = has_list(l.p, &l.f.locals[local].ty) && l.needs_copy(value, l.changes(local));
                    l.store(&Place::Local { local, path: vec![] }, y, own);
                }
            }
        });
    }

    pub(super) fn place_type(&self, place: &Place) -> &Ty {
        let (ty, path) = match place {
            Place::Storage { field, path, .. } => (&self.p.storage[*field].ty, path),
            Place::Local { local, path } => (&self.f.locals[*local].ty, path),
            Place::Immutable(i) => return &self.p.immutables[*i].ty,
        };
        path.iter().fold(ty, |ty, proj| effects::part_type(self.p, ty, proj))
    }

    /// Whether an assignment may change an element of a `[T]` that the local holds.
    fn changes(&self, id: LocalId) -> bool {
        let local = &self.f.locals[id];
        local.mutable && has_list(self.p, &local.ty)
    }

    /// Whether a value from evaluating `e` must have its arrays copied when it outlives the statement. It may share them
    /// with a local that later changes them, or go to one (`into_changing`). Then no other value may have them too.
    fn needs_copy(&self, e: &Expr, into_changing: bool) -> bool {
        has_list(self.p, &e.ty) && !self.is_fresh(e) && (into_changing || self.may_share(e))
    }

    /// Whether `e` reads a local whose arrays an assignment may change.
    fn may_share(&self, e: &Expr) -> bool {
        any(e, &|e| matches!(&e.kind, ExprKind::Load(Place::Local { local, .. }) if self.changes(*local)))
    }

    /// Whether `body` assigns to a local whose arrays the value of `e` may share.
    fn assigns_shared(&self, e: &Expr, body: &[Stmt]) -> bool {
        any(e, &|e| {
            let ExprKind::Load(Place::Local { local, .. }) = e.kind else { return false };
            self.changes(local) && assigns(body, local)
        })
    }

    /// Whether every `[T]` in the value of `e` is new, and in it once.
    fn is_fresh(&self, e: &Expr) -> bool {
        let fresh = |e: &Expr| !has_list(self.p, &e.ty) || self.is_fresh(e);
        match &e.kind {
            ExprKind::Load(Place::Storage { .. }) | ExprKind::Builtin { .. } => true,
            ExprKind::Array(values) | ExprKind::Tuple(values) => values.iter().all(fresh),
            ExprKind::Struct(values) => values.iter().all(|(_, e)| fresh(e)),
            ExprKind::RepeatList(value, _) | ExprKind::Repeat(value) => !has_list(self.p, &value.ty),
            _ => false,
        }
    }

    /// A copy of the `[T]` that `y` points to.
    fn own_list(&mut self, ty: &Ty, y: Y) -> Y {
        let Ty::List(element) = ty else { unreachable!("only a `[T]` is one word with elements that can change") };
        memory::copy_list(self.p, self.helpers, element, y)
    }

    /// Replaces the arrays inside the struct or fixed array at `at` by copies, if `own`.
    fn own_lists(&mut self, at: &Y, ty: &Ty, own: bool) {
        if own {
            let own = memory::own(self.p, self.helpers, ty);
            self.out.push(run(&own, [at.clone()]));
        }
    }

    /// The pointer to a copy of the struct or fixed array at `from`.
    fn copied_value(&mut self, from: Y, ty: &Ty, own: bool) -> Y {
        let at = self.copied(from, self.p.words(ty));
        self.own_lists(&at, ty, own);
        at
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
        let field = &self.p.storage[*field];
        if keys.is_empty() { None } else { Some(ops::map_slot(&field.slot, &field.keys, keys)) }
    }

    fn assign_place(&mut self, place: &Place, value: &Expr) {
        let address = effects::address(self.p, place);
        let own = matches!(place, Place::Local { .. }) && self.needs_copy(value, true);
        if !in_one_word(&value.ty)
            && let Place::Local { local, .. } = place
            && address.is_none()
            && !mentions(value, *local)
        {
            let at = self.place_pointer(place);
            self.evaluate_into(&at, value);
            self.own_lists(&at, &value.ty, own);
            return;
        }
        let y = self.value(value);
        let y = self.before(y, effects::of(self.p, value), address);
        self.store(place, y, own);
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
            Place::Immutable(i) => {
                let y = apply(self, immutable::read(*i));
                self.out.push(immutable::assign(*i, y));
            }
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
            Place::Storage { .. } => {
                let mut at = self.locate(place);
                at.slot = self.bind(at.slot);
                let old = at.load(self.p, self.helpers, &ty);
                let y = apply(self, old);
                self.out.push(at.save(self.p, self.helpers, &ty, y));
            }
        }
    }

    /// Stores a word, or copies the struct or array that `y` points to. A local gets its own arrays if `own`.
    fn store(&mut self, place: &Place, y: Y, own: bool) {
        let ty = self.place_type(place).clone();
        let one_word = in_one_word(&ty);
        let y = if own && one_word { self.own_list(&ty, y) } else { y };
        match place {
            Place::Immutable(i) => self.out.push(immutable::assign(*i, y)),
            Place::Local { local, path } if path.is_empty() && one_word => {
                let word = self.word_loc(*local).clone();
                self.assign(&word, y);
            }
            Place::Local { .. } => {
                let at = self.place_pointer(place);
                if one_word {
                    self.out.push(run("mstore", [at, y]));
                    return;
                }
                let at = if own { self.bind(at) } else { at };
                self.copy(at.clone(), y, self.p.words(&ty));
                self.own_lists(&at, &ty, own);
            }
            Place::Storage { .. } => {
                let at = self.locate(place);
                self.out.push(at.save(self.p, self.helpers, &ty, y));
            }
        }
    }

    /// The array at a storage place, at a slot that is free to read again, and the type of its elements.
    fn list(&mut self, place: &Place) -> (Location, Ty) {
        let Ty::List(element) = self.place_type(place).clone() else { unreachable!("checked: a `[T]`") };
        let mut at = self.locate(place);
        at.slot = self.bind(at.slot);
        (at, *element)
    }

    /// Stores the initial value at `at`.
    fn clear_stored(&mut self, at: &Location, ty: &Ty) {
        self.out.extend(at.clear(self.p, self.helpers, ty));
    }

    fn push(&mut self, place: &Place, value: Option<&Expr>) {
        let y = value.map(|value| {
            let y = self.value(value);
            self.before(y, effects::of(self.p, value), effects::address(self.p, place) | Effects::GROW)
        });
        let (list, element) = self.list(place);
        let index = Y::call("grow", [list.slot.clone()]);
        let Some(y) = y else {
            self.out.push(run("pop", [index]));
            return;
        };
        let index = self.snapshot(index);
        let at = list.list_data().element(self.p, &element, index);
        self.out.push(at.save(self.p, self.helpers, &element, y));
    }

    fn delete(&mut self, place: &Place) {
        let ty = self.place_type(place).clone();
        match place {
            Place::Storage { .. } => {
                let at = self.locate(place);
                self.clear_stored(&at, &ty);
            }
            Place::Immutable(i) => self.out.push(immutable::assign(*i, memory::initial(&ty))),
            Place::Local { local, path } if path.is_empty() && in_one_word(&ty) => {
                let word = self.word_loc(*local).clone();
                self.assign(&word, memory::initial(&ty));
            }
            Place::Local { .. } => {
                let at = self.place_pointer(place);
                let clear = memory::reset(self.p, self.helpers, &ty, at);
                self.out.push(clear);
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
                *y = if in_one_word(ty) { self.snapshot(value) } else { self.copied(value, self.p.words(ty)) };
            }
        }
        // A store may also change the elements of an array that a later value shares.
        for ((y, ty), place) in values.iter_mut().zip(types).zip(places) {
            let Some(place) = place else { continue };
            if has_list(self.p, ty) && self.needs_copy(value, matches!(place, Place::Local { .. })) {
                let value = y.clone();
                *y = if in_one_word(ty) {
                    let copy = self.own_list(ty, value);
                    self.snapshot(copy)
                } else {
                    self.copied_value(value, ty, true)
                };
            }
        }
        for (place, y) in places.iter().zip(values) {
            if let Some(place) = place {
                self.store(place, y, false);
            }
        }
    }

    /// Evaluates `e` for its effects.
    fn discard(&mut self, e: &Expr) {
        self.of(e, |l| l.discard_value(e));
    }

    fn discard_value(&mut self, e: &Expr) {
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
        let (Ty::Array(element, _) | Ty::List(element)) = &array.ty else { unreachable!("checked: an array") };
        let words = self.p.words(element);
        // The loop may change the array that it reads, or an element may outlive a later change.
        let shares = has_list(self.p, &array.ty) && self.may_share(array);
        let own = shares && (has_list(self.p, element) || self.assigns_shared(array, body));
        let mut start = self.value(array);
        let distance = if let Ty::Array(_, len) = &array.ty {
            if own || root(array).is_some_and(|id| assigns(body, id)) {
                start = self.copied_value(start, &array.ty, own);
            }
            Y::num(32 * len * words)
        } else {
            let list = if own { self.own_list(&array.ty, start) } else { start };
            let list = self.bind(list);
            start = list.clone().offset(1);
            Y::call("mul", [Y::load(list), Y::num(32 * words)])
        };
        let (at, end) = (self.temporary(), self.temporary());
        let init = vec![at.declare(start), end.declare(Y::call("add", [at.read(), distance]))];
        let post = vec![at.set(at.read().offset(words))];
        let (body, ()) = self.collect(|l| {
            if in_one_word(element) {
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
        let signature = keccak256(self.p.event_signature(event).as_bytes());
        let mut topics = if event.anonymous { vec![] } else { vec![Y::num(format!("0x{}", hex::encode(signature)))] };
        let mut data = vec![];
        for ((y, arg), field) in values.into_iter().zip(args).zip(&event.fields) {
            if field.indexed && !field.ty.is_word() {
                let topic = codec::topic(self.p, self.helpers, &field.ty, y);
                topics.push(self.snapshot(topic));
                continue;
            }
            // The data may go where `map_slot` works, so evaluate everything that could call it first.
            let y = if effects::of(self.p, arg).is_none() { y } else { self.bind(y) };
            if field.indexed { topics.push(y) } else { data.push((y, &field.ty)) }
        }
        let head = codec::head_size(self.p, data.iter().map(|(_, ty)| *ty));
        let dynamic = data.iter().any(|(_, ty)| has_pointer(self.p, ty));
        // Two words fit in the scratch space. More go past the frame, which nothing uses here.
        let at = if head <= 64 && !dynamic { Y::num(0) } else { free_memory() };
        let at = if self.spill && !dynamic { at } else { self.bind(at) };
        let end = self.temporary_if(dynamic);
        let place = || end.expect("some field has no fixed size");
        let end = codec::encode(self.p, self.helpers, &mut self.out, &at, data, place);
        let size = if dynamic { codec::distance(&at, &end) } else { Y::num(head) };
        let name = format!("log{}", topics.len());
        let mut log = vec![at, size];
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
        StmtKind::Assign { place, .. } | StmtKind::OpAssign { place, .. } | StmtKind::Delete(place) => is(place),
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
    let in_index = |proj: &Projection| match proj {
        Projection::Field(_) => false,
        Projection::Index { index: e, .. } | Projection::Element(e) | Projection::Key(e) => any(e, is),
    };
    let in_place = |place: &Place| match place {
        Place::Local { path, .. } => path.iter().any(in_index),
        Place::Storage { keys, path, .. } => within(keys) || path.iter().any(in_index),
        Place::Immutable(_) => false,
    };
    is(e)
        || match &e.kind {
            ExprKind::Const(_) | ExprKind::Caller | ExprKind::This => false,
            ExprKind::Load(place) | ExprKind::StoredLength(place) => in_place(place),
            ExprKind::Project(e, proj) => any(e, is) || in_index(proj),
            ExprKind::Unary(_, a) | ExprKind::Convert(a) | ExprKind::Repeat(a) => any(a, is),
            ExprKind::Binary(_, a, b) | ExprKind::RepeatList(a, b) => any(a, is) || any(b, is),
            ExprKind::Conditional(c, a, b) => any(c, is) || any(a, is) || any(b, is),
            ExprKind::Struct(fields) => fields.iter().any(|(_, e)| any(e, is)),
            ExprKind::Array(es) | ExprKind::Tuple(es) => within(es),
            ExprKind::Call { args, .. } | ExprKind::Item { args, .. } | ExprKind::Builtin { args, .. } => within(args),
        }
}
