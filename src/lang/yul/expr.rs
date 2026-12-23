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
//! A struct or array is a pointer to its words. The pointer stays valid, and its words unchanged, until the end
//! of the statement: expressions never assign to locals, and each temporary has its own place in the frame.

use super::effects::{self, Effects};
use super::func::{Lower, Results, Word};
use super::ops;
use super::tree::{S, Y, run};
use crate::lang::ir::{BinOp, Expr, ExprKind, Place, Projection, Ty};

impl Lower<'_> {
    /// A word, or the pointer to a struct or array.
    ///
    /// `bytes` and `string` count as words here and in `func`: each is one, the pointer that `abi` describes. So
    /// `Ty::is_simple` tells what is one word on the stack.
    pub(super) fn value(&mut self, e: &Expr) -> Y {
        match &e.ty {
            Ty::List(_) => todo!("RFC 0034"),
            ty if ty.is_simple() => self.word(e),
            _ => self.pointer(e),
        }
    }

    pub(super) fn word(&mut self, e: &Expr) -> Y {
        match &e.kind {
            ExprKind::Const(n) => ops::literal(n),
            ExprKind::Builtin { op, args } => self.builtin(op, args, &e.ty).pop().expect("checked: one value"),
            ExprKind::RepeatList(..) | ExprKind::StoredLength(_) => todo!("RFC 0034"),
            ExprKind::Caller => Y::call("caller", []),
            ExprKind::This => Y::call("address", []),
            ExprKind::Load(Place::Local { local, path }) if path.is_empty() => self.word_loc(*local).read(),
            ExprKind::Load(Place::Local { .. }) | ExprKind::Project(..) => Y::load(self.pointer(e)),
            ExprKind::Load(Place::Storage { field, keys, .. }) => {
                let slot = self.slot(*field, keys);
                self.load_slot(*field, slot)
            }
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
                self.out.push(S::If(cond, then));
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
    fn shallow(&mut self, y: Y, beside: usize) -> Y {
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
        match &e.kind {
            ExprKind::Load(place @ Place::Local { .. }) => self.place_pointer(place),
            ExprKind::Project(base, proj) => {
                let effects = effects::of(self.p, base);
                let y = self.pointer(base);
                self.project(y, effects, &base.ty, proj).0
            }
            _ => {
                let at = self.alloc(self.p.words(&e.ty));
                self.evaluate_into(&at, e);
                at
            }
        }
    }

    /// The pointer to a struct, array or part of one in memory.
    pub(super) fn place_pointer(&mut self, place: &Place) -> Y {
        let Place::Local { local, path } = place else { unreachable!("checked: storage holds words") };
        let mut at = self.aggregate_loc(*local);
        let mut ty = self.f.locals[*local].ty.clone();
        let mut done = Effects::NONE;
        for proj in path {
            (at, ty) = self.project(at, done, &ty, proj);
            done = done | effects::projection(self.p, proj);
        }
        at
    }

    /// The pointer to one part of the value of type `ty` at `base`, and the part's type.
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
            _ => unreachable!("checked: a projection fits its type"),
        }
    }

    /// The words before field `i` of struct `s`.
    fn field_offset(&self, s: usize, i: usize) -> usize {
        self.p.structs[s].fields[..i].iter().map(|(_, ty)| self.p.words(ty)).sum()
    }

    /// Evaluates `e` and writes its words from `at`, which no part of `e` may read.
    pub(super) fn evaluate_into(&mut self, at: &Y, e: &Expr) {
        match &e.kind {
            _ if matches!(e.ty, Ty::List(_)) => todo!("RFC 0034"),
            ExprKind::Call { function, args } if self.sigs[*function].results == Results::Out => {
                let call = self.call(*function, args, Some(at.clone()));
                self.out.push(S::Do(call));
            }
            _ if e.ty.is_simple() => {
                let y = self.word(e);
                self.out.push(run("mstore", [at.clone(), y]));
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
            // The call leaves its results on the stack, so each is a word.
            _ if matches!(e.ty, Ty::Tuple(_)) => {
                for (i, y) in self.components(e).into_iter().enumerate() {
                    self.out.push(run("mstore", [at.clone().offset(i), y]));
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
                    out.push(if ty.is_simple() { Y::load(at.clone()) } else { at.clone() });
                    at = at.offset(self.p.words(ty));
                }
                out
            }
        }
    }

    /// The call of `e` if it leaves its results on the stack.
    pub(super) fn multi_call(&mut self, e: &Expr) -> Option<Y> {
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
        let slot = ops::map_slot(&self.p.storage[field].slot, keys);
        self.shared_slots.iter().find(|(shared, _)| *shared == slot).map_or(slot, |(_, at)| at.clone())
    }

    /// The value in a storage slot, or an empty revert when it is not canonical.
    pub(super) fn load_slot(&mut self, field: usize, slot: Y) -> Y {
        let ty = &self.p.storage[field].ty;
        ops::canonical(self.p, self.helpers, ty, Y::call("sload", [slot]))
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
            vec![S::If(y, then)]
        } else if then.is_empty() {
            vec![S::If(y.negated(), other)]
        } else if self.spill {
            // A `switch` keeps its value on the stack under both arms, and arms nest without limit.
            vec![S::If(y.clone(), then), S::If(y.negated(), other)]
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
        Y::Call(name, args) if name == "mload" => {
            args[0].base().is_some_and(|base| ["frame", "args", "out"].contains(&base))
        }
        _ => y.base().is_some(),
    }
}
