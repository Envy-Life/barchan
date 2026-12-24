//! Lowers expressions. Each becomes a Yul expression, after any statements it needs.
//!
//! Yul evaluates arguments right to left and the language left to right. An operand stays nested in the expression
//! that uses it, unless something moves it to a temporary that runs before:
//!
//! - `before`, when a later operand could tell which ran first (`effects`).
//! - `shallow`, when the stack might not hold both.
//! - `bind`, when the expression uses it twice. `before` and `shallow` also go through it. It leaves a value that is
//!   free to read again (`is_simple`) where it is, because an expression changes no local or temporary.
//! - `snapshot`, when it must outlive an assignment to a local. This copies everything but a literal.
//!
//! A `[T]`, `bytes` or `string` is one word, the pointer that `memory` describes. A struct or array is a pointer to its
//! words. The pointer stays valid, and its words unchanged, until the end of the statement: expressions never assign to
//! locals, and each temporary has its own place in the frame.

use super::effects::{self, Effects};
use super::func::{Lower, Results, Word};
use super::immutable;
use super::memory::in_one_word;
use super::ops;
use super::storage::{self, Location};
use super::tree::{self, At, S, Y, run};
use crate::lang::ir::{BinOp, Builtin, Expr, ExprKind, Place, Projection, Ty, UnOp};
use crate::sourcemap::origin::{Precision, Role};

/// What lowering an expression makes beside its statements.
pub(super) trait Stamp {
    fn stamp(&mut self, at: At);
}

impl Stamp for () {
    fn stamp(&mut self, _: At) {}
}

impl Stamp for Y {
    fn stamp(&mut self, at: At) {
        Y::stamp(self, at);
    }
}

impl Stamp for Option<Y> {
    fn stamp(&mut self, at: At) {
        self.iter_mut().for_each(|y| y.stamp(at));
    }
}

impl Stamp for Vec<Y> {
    fn stamp(&mut self, at: At) {
        self.iter_mut().for_each(|y| y.stamp(at));
    }
}

impl Lower<'_> {
    /// One word (`in_one_word`), or the pointer to a struct or array.
    pub(super) fn value(&mut self, e: &Expr) -> Y {
        if in_one_word(&e.ty) { self.word(e) } else { self.pointer(e) }
    }

    /// Runs `f`, which lowers `e`, and says so of all that it makes, except what it made for a part of `e`.
    pub(super) fn of<T: Stamp>(&mut self, e: &Expr, f: impl FnOnce(&mut Self) -> T) -> T {
        let role = match &e.kind {
            ExprKind::Binary(BinOp::Div | BinOp::Rem | BinOp::DivWrapping, ..) => Role::Divisor,
            ExprKind::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul, ..) | ExprKind::Unary(UnOp::Neg, _) => {
                Role::Arithmetic
            }
            ExprKind::Builtin { op: Builtin::Call(_), .. } => Role::ExternalCall,
            ExprKind::Builtin { op: Builtin::Create { .. }, .. } => Role::Create,
            ExprKind::Builtin { op: Builtin::Decode, .. } => Role::Decoding,
            _ => Role::Compute,
        };
        let at = At::new(Precision::Expression, e.span, role);
        let start = self.out.len();
        let mut made = f(self);
        tree::stamp(&mut self.out[start..], at);
        made.stamp(at);
        made
    }

    pub(super) fn word(&mut self, e: &Expr) -> Y {
        self.of(e, |l| l.lower_word(e))
    }

    fn lower_word(&mut self, e: &Expr) -> Y {
        match &e.kind {
            ExprKind::Const(n) => ops::literal(n),
            ExprKind::Builtin { op, args } => self.builtin(op, args, &e.ty).pop().expect("checked: one value"),
            ExprKind::RepeatList(value, count) => {
                let mut args = self.operands([value.as_ref(), count]);
                if in_one_word(&value.ty) {
                    return Y::call("repeat_word", args);
                }
                args.push(Y::num(32 * self.p.words(&value.ty)));
                Y::call("repeat_words", args)
            }
            ExprKind::StoredLength(place) => {
                let at = self.locate(place);
                storage::length(&at, self.place_type(place))
            }
            ExprKind::Caller => Y::call("caller", []),
            ExprKind::This => Y::call("address", []),
            ExprKind::Load(Place::Local { local, path }) if path.is_empty() => self.word_loc(*local).read(),
            ExprKind::Load(Place::Local { .. }) | ExprKind::Project(..) => Y::load(self.pointer(e)),
            ExprKind::Load(place @ Place::Storage { .. }) => {
                let at = self.locate(place);
                at.load(self.p, self.helpers, &e.ty)
            }
            ExprKind::Load(Place::Immutable(i)) => immutable::read(*i),
            ExprKind::Unary(op, a) => {
                let y = self.word(a);
                ops::unary(self.p, self.helpers, *op, &a.ty, y)
            }
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or), a, b) if !effects::of(self.p, b).is_none() => {
                let result = self.fresh();
                let y = self.word(a);
                self.assign(&result, y);
                let (mut then, y) = self.collect(|l| l.word(b));
                then.push(result.set(y));
                let cond = if *op == BinOp::And { result.read() } else { result.read().negated() };
                self.out.push(S::when(cond, then));
                result.read()
            }
            ExprKind::Binary(op, a, b) => {
                let [x, y] = self.operands([a.as_ref(), b]).try_into().expect("two operands");
                ops::binary(self.p, self.helpers, *op, &a.ty, x, y)
            }
            ExprKind::Conditional(c, a, b) => {
                let result = self.fresh();
                self.branch(c, a, Some(b), |l, arm| {
                    let y = l.word(arm);
                    l.assign(&result, y);
                });
                result.read()
            }
            ExprKind::Convert(a) => {
                let y = self.word(a);
                ops::convert(self.p, self.helpers, &a.ty, &e.ty, y)
            }
            ExprKind::Call { function, .. } if self.sigs[*function].results == Results::Out => {
                let at = self.alloc(1);
                self.evaluate_into(&at, e);
                Y::load(at)
            }
            ExprKind::Call { function, args } => self.call(*function, args, None),
            ExprKind::Item { item, args } => self.item(*item, args),
            ExprKind::Array(values) if !values.is_empty() && matches!(e.ty, Ty::List(_)) => {
                let words = self.p.words(&values[0].ty);
                let list = self.snapshot(Y::call("allocate_list", [Y::num(values.len()), Y::num(32 * words)]));
                for (i, value) in values.iter().enumerate() {
                    let at = list.clone().offset(1 + i * words);
                    self.scoped(|l| l.evaluate_into(&at, value));
                }
                list
            }
            ExprKind::Struct(_) | ExprKind::Array(_) | ExprKind::Repeat(_) | ExprKind::Tuple(_) => {
                unreachable!("checked: a word-typed expression")
            }
        }
    }

    /// The values of `es`, which the caller will use together in one call, in any order.
    pub(super) fn operands<'e>(&mut self, es: impl IntoIterator<Item = &'e Expr>) -> Vec<Y> {
        let es: Vec<&Expr> = es.into_iter().collect();
        let mut out = vec![];
        for (i, e) in es.iter().enumerate() {
            let later = &es[i + 1..];
            let y = self.value(e);
            let y = self.shallow(y, later.len());
            let effects = later.iter().fold(Effects::NONE, |acc, e| acc | effects::of(self.p, e));
            out.push(self.before(y, effects::of(self.p, e), effects));
        }
        out
    }

    /// Binds `y` if `later`, which runs after it, could tell that it ran first.
    pub(super) fn before(&mut self, y: Y, effects: Effects, later: Effects) -> Y {
        if effects.conflicts(later) { self.bind(y) } else { y }
    }

    /// Binds `y` if evaluating it above `beside` other words needs too much of the stack.
    pub(super) fn shallow(&mut self, y: Y, beside: usize) -> Y {
        let limit = if self.spill { 6 } else { 8 };
        if y.need() + beside > limit { self.bind(y) } else { y }
    }

    /// Evaluates `y` now, unless evaluating it later in the same expression gives the same value.
    pub(super) fn bind(&mut self, y: Y) -> Y {
        if is_simple(&y) { y } else { self.snapshot(y) }
    }

    /// Copies `y` to a temporary, so that later assignments cannot change it.
    pub(super) fn snapshot(&mut self, y: Y) -> Y {
        if matches!(y, Y::Num(_)) {
            return y;
        }
        let t = self.temporary();
        self.out.push(t.declare(y));
        t.read()
    }

    /// The pointer to a struct or array, or to the word a projection names.
    pub(super) fn pointer(&mut self, e: &Expr) -> Y {
        self.of(e, |l| l.lower_pointer(e))
    }

    fn lower_pointer(&mut self, e: &Expr) -> Y {
        match &e.kind {
            ExprKind::Load(place @ Place::Local { .. }) => self.place_pointer(place),
            ExprKind::Project(base, proj) => {
                let effects = effects::of(self.p, base);
                let y = self.value(base);
                self.project(y, effects, &base.ty, proj).0
            }
            // What a call returned or `abi.decode` read, in memory of its own.
            ExprKind::Builtin { op, args } => self.builtin(op, args, &e.ty).pop().expect("checked: one value"),
            _ => {
                let at = self.alloc(self.p.words(&e.ty));
                self.evaluate_into(&at, e);
                at
            }
        }
    }

    /// The pointer to a struct, array or part of one in memory.
    pub(super) fn place_pointer(&mut self, place: &Place) -> Y {
        let Place::Local { local, path } = place else { unreachable!("checked: a place in memory") };
        let mut ty = self.f.locals[*local].ty.clone();
        let mut at = if in_one_word(&ty) { self.word_loc(*local).read() } else { self.aggregate_loc(*local) };
        let mut done = Effects::NONE;
        for (i, proj) in path.iter().enumerate() {
            if i > 0 && in_one_word(&ty) {
                at = Y::load(at);
            }
            (at, ty) = self.project(at, done, &ty, proj);
            done = done | effects::projection(self.p, proj);
        }
        at
    }

    /// The pointer to one part of the value of type `ty` that `base` is or points to, and the part's type.
    fn project(&mut self, base: Y, base_effects: Effects, ty: &Ty, proj: &Projection) -> (Y, Ty) {
        match (proj, ty) {
            (Projection::Field(i), Ty::Struct(s)) => {
                (base.offset(self.field_offset(*s, *i)), self.p.structs[*s].fields[*i].1.clone())
            }
            (Projection::Index { index, len }, Ty::Array(element, _)) => {
                let words = self.p.words(element);
                if let Some(i) = effects::constant_index(index, *len) {
                    return (base.offset(i * words), (**element).clone());
                }
                let base = self.before(base, base_effects, effects::of(self.p, index));
                let base = self.shallow(base, 4);
                let index = self.word(index);
                let index = self.shallow(index, 3);
                (ops::element(base, index, *len, words), (**element).clone())
            }
            (Projection::Element(index), Ty::List(element)) => {
                let base = self.before(base, base_effects, effects::of(self.p, index));
                let base = self.shallow(base, 3);
                let index = self.word(index);
                let index = self.shallow(index, 2);
                let size = Y::num(32 * self.p.words(element));
                (Y::call("list_element", [base, index, size]), (**element).clone())
            }
            _ => unreachable!("checked: a projection fits its type"),
        }
    }

    /// The words before field `i` of struct `s`.
    fn field_offset(&self, s: usize, i: usize) -> usize {
        self.p.structs[s].fields[..i].iter().map(|(_, ty)| self.p.words(ty)).sum()
    }

    /// Evaluates `e` and writes its words from `at`, which no part of `e` may read.
    pub(super) fn evaluate_into(&mut self, at: &Y, e: &Expr) {
        self.of(e, |l| l.lower_into(at, e));
    }

    fn lower_into(&mut self, at: &Y, e: &Expr) {
        match &e.kind {
            ExprKind::Call { function, args } if self.sigs[*function].results == Results::Out => {
                let call = self.call(*function, args, Some(at.clone()));
                self.out.push(S::Do(call));
            }
            _ if in_one_word(&e.ty) => {
                let y = self.word(e);
                self.out.push(run("mstore", [at.clone(), y]));
            }
            ExprKind::Load(place @ Place::Storage { .. }) => {
                let from = self.locate(place);
                self.out.push(from.load_into(self.p, self.helpers, &e.ty, at.clone()));
            }
            ExprKind::Struct(values) => {
                let Ty::Struct(s) = &e.ty else { unreachable!("checked: a struct") };
                for (i, value) in values {
                    let at = at.clone().offset(self.field_offset(*s, *i));
                    self.scoped(|l| l.evaluate_into(&at, value));
                }
            }
            ExprKind::Array(values) | ExprKind::Tuple(values) => {
                let mut at = at.clone();
                for value in values {
                    self.scoped(|l| l.evaluate_into(&at, value));
                    at = at.offset(self.p.words(&value.ty));
                }
            }
            ExprKind::Repeat(value) => self.repeat_into(at, value, self.p.words(&e.ty)),
            ExprKind::Conditional(c, a, b) => self.branch(c, a, Some(b), |l, arm| l.evaluate_into(at, arm)),
            _ if matches!(e.ty, Ty::Tuple(_)) => {
                let mut at = at.clone();
                for (y, ty) in self.components(e).into_iter().zip(e.ty.components()) {
                    if in_one_word(ty) {
                        self.out.push(run("mstore", [at.clone(), y]));
                    } else {
                        self.copy(at.clone(), y, self.p.words(ty));
                    }
                    at = at.offset(self.p.words(ty));
                }
            }
            _ => {
                let from = self.pointer(e);
                self.copy(at.clone(), from, self.p.words(&e.ty));
            }
        }
    }

    /// Fills `total` words from `at` with copies of `value`, evaluated once.
    fn repeat_into(&mut self, at: &Y, value: &Expr, total: usize) {
        let words = self.p.words(&value.ty);
        if let ExprKind::Const(n) = &value.kind
            && n.bits() == 0
        {
            // Reading past the end of calldata gives zeros.
            let size = Y::num(32 * total);
            self.out.push(run("calldatacopy", [at.clone(), Y::call("calldatasize", []), size]));
            return;
        }
        self.evaluate_into(at, value);
        if total == words {
            return;
        }
        self.out.push(run("repeat", [at.clone(), Y::num(32 * words), Y::num(32 * total)]));
    }

    pub(super) fn copy(&mut self, to: Y, from: Y, words: usize) {
        self.out.push(match words {
            1 => run("mstore", [to, Y::load(from)]),
            _ => run("mcopy", [to, from, Y::num(32 * words)]),
        });
    }

    /// The pointer to a copy of the `words` words at `from`.
    pub(super) fn copied(&mut self, from: Y, words: usize) -> Y {
        let at = self.alloc(words);
        self.copy(at.clone(), from, words);
        at
    }

    /// The values of a tuple: each a word or a pointer, usable together in any order.
    pub(super) fn components(&mut self, e: &Expr) -> Vec<Y> {
        self.of(e, |l| l.lower_components(e))
    }

    fn lower_components(&mut self, e: &Expr) -> Vec<Y> {
        let Ty::Tuple(types) = &e.ty else { return vec![self.value(e)] };
        match &e.kind {
            ExprKind::Tuple(values) => self.operands(values),
            ExprKind::Builtin { op, args } => self.builtin(op, args, &e.ty),
            _ => {
                if let Some(call) = self.multi_call(e) {
                    return self.bind_results(call, types.len());
                }
                let mut at = self.alloc(self.p.words(&e.ty));
                self.evaluate_into(&at, e);
                let mut out = vec![];
                for ty in types {
                    out.push(if in_one_word(ty) { Y::load(at.clone()) } else { at.clone() });
                    at = at.offset(self.p.words(ty));
                }
                out
            }
        }
    }

    /// The call of `e` if it leaves its results on the stack.
    pub(super) fn multi_call(&mut self, e: &Expr) -> Option<Y> {
        self.of(e, |l| l.lower_multi_call(e))
    }

    fn lower_multi_call(&mut self, e: &Expr) -> Option<Y> {
        match &e.kind {
            ExprKind::Call { function, args } if self.sigs[*function].results != Results::Out => {
                Some(self.call(*function, args, None))
            }
            ExprKind::Item { item, args } => Some(self.item(*item, args)),
            _ => None,
        }
    }

    fn bind_results(&mut self, call: Y, count: usize) -> Vec<Y> {
        let names: Vec<String> = (0..count).map(|_| self.name()).collect();
        let vars = names.iter().map(Y::var);
        if !self.spill {
            let out = vars.collect();
            self.out.push(S::Let(names, Some(call)));
            return out;
        }
        let slots: Vec<Word> = names.iter().map(|_| self.temporary()).collect();
        let mut block = vec![S::Let(names.clone(), Some(call))];
        block.extend(slots.iter().zip(vars).map(|(slot, v)| slot.set(v)));
        self.out.push(S::Block(block));
        slots.iter().map(Word::read).collect()
    }

    /// A call of a program function. `out` is where a function with `Results::Out` writes.
    pub(super) fn call(&mut self, function: usize, args: &[Expr], out: Option<Y>) -> Y {
        let sig = self.sigs[function];
        let mut values = if sig.args_in_memory { vec![self.stored(args)] } else { self.operands(args) };
        values.extend(out);
        Y::call(super::function_name(&self.p.functions[function]), values)
    }

    /// The pointer to a new block with the values of `args`.
    fn stored(&mut self, args: &[Expr]) -> Y {
        let block = self.alloc(args.len());
        for (i, arg) in args.iter().enumerate() {
            let y = self.value(arg);
            self.out.push(run("mstore", [block.clone().offset(i), y]));
        }
        block
    }

    fn item(&mut self, item: usize, args: &[Expr]) -> Y {
        let values = self.operands(args);
        Y::call(super::item_name(&self.p.items[item]), values)
    }

    /// The slot of a storage field at `keys`.
    pub(super) fn slot(&mut self, field: usize, keys: &[Expr]) -> Y {
        let keys = self.operands(keys);
        let field = &self.p.storage[field];
        let slot = ops::map_slot(&field.slot, &field.keys, keys);
        self.shared_slots.iter().find(|(shared, _)| *shared == slot).map_or(slot, |(_, at)| at.clone())
    }

    /// Where a storage place is.
    pub(super) fn locate(&mut self, place: &Place) -> Location {
        let Place::Storage { field, keys, path } = place else { unreachable!("checked: a place in storage") };
        let (p, slot) = (self.p, self.slot(*field, keys));
        let mut at = Location::of_field(&p.storage[*field], slot);
        let mut ty = &p.storage[*field].ty;
        let mut done = keys.iter().fold(Effects::NONE, |acc, k| acc | effects::of(p, k));
        for proj in path {
            at = match (proj, ty) {
                (Projection::Field(i), Ty::Struct(s)) => at.field(p, *s, *i),
                (Projection::Index { index, len }, Ty::Array(element, _)) => {
                    let index = self.step(&mut at, done, index);
                    at.index(p, element, *len, index)
                }
                (Projection::Element(index), Ty::List(element)) => {
                    let index = self.step(&mut at, done, index);
                    at.list_index(p, element, index)
                }
                (Projection::Key(key), Ty::Map(key_type, _)) => {
                    let key = self.step(&mut at, done, key);
                    at.entry(key_type, key)
                }
                _ => unreachable!("checked: a projection fits its type"),
            };
            done = done | effects::projection(p, proj);
            ty = effects::part_type(p, ty, proj);
        }
        at
    }

    /// The index or key `e` of a step from `at`, which took the effects `done` to find.
    fn step(&mut self, at: &mut Location, done: Effects, e: &Expr) -> Y {
        let slot = self.before(at.slot.clone(), done, effects::of(self.p, e));
        at.slot = self.shallow(slot, 4);
        let y = self.value(e);
        // A packed element needs its index for the slot and for the byte.
        self.bind(y)
    }

    /// Lowers `then` to run if `cond` holds, and `other` to run if not.
    pub(super) fn branch<A>(&mut self, cond: &Expr, then: A, other: Option<A>, lower: impl Fn(&mut Self, A)) {
        let mut y = self.word(cond);
        if self.spill && other.is_some() {
            // Tested again after the first arm, which may assign to the local that the condition reads.
            y = self.snapshot(y);
        }
        let (then, ()) = self.collect(|l| lower(l, then));
        let other = other.map_or(vec![], |other| self.collect(|l| lower(l, other)).0);
        self.out.extend(if other.is_empty() {
            vec![S::when(y, then)]
        } else if then.is_empty() {
            vec![S::when(y.negated(), other)]
        } else if self.spill {
            // A `switch` keeps its value on the stack under both arms, and arms nest without limit.
            vec![S::when(y.clone(), then), S::when(y.negated(), other)]
        } else {
            vec![S::Switch(y, vec![("0".to_owned(), other)], then)]
        });
    }
}

/// Whether reading `y` again, or later in the same expression, is free and gives the same value: a literal, a variable,
/// a fixed offset from one, or a word of the function's own memory.
pub(super) fn is_simple(y: &Y) -> bool {
    match y {
        Y::Num(_) => true,
        Y::Call(name, args, _) if name == "mload" => {
            args[0].base().is_some_and(|base| ["frame", "args", "out"].contains(&base))
        }
        _ => y.base().is_some(),
    }
}
