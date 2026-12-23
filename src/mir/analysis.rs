//! Derives, from a validated function, the inputs it admits and what it computes on them.
//!
//! `domain` models RFC 0001's straight-line additions; `shape` also models RFC 0004's piecewise branch. Every
//! strict operation is undefined on overflow or underflow, so it bounds the parameter. The Yul generator emits one
//! guard per strict operation, and the guard crate proves the resulting range sits inside the precondition. Both
//! read the same validated MIR; `tests/translator.rs` and `tests/arithmetic.rs` check this analysis against
//! `interpret` on every input.

use std::collections::HashMap;

use anyhow::{Result, bail};

use crate::mir::ir::{BinOp, Function, IntTy, Loc, LocalId, Op, Operand, Ty};
use crate::mir::validate::is_word_profile;

/// What a validated one-parameter function does: for `x` in `0..=max_input` it returns `x + offset`, and it
/// overflows for every larger `x`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Domain {
    pub max_input: u128,
    pub offset: u128,
}

/// A local's value in terms of the parameter `x`.
#[derive(Clone, Copy)]
enum Value {
    /// `x + c`.
    Shifted(u128),
    Const(u128),
}

pub fn domain(f: &Function) -> Result<Domain> {
    let who = f.qualified_name();
    let [Ty::Int(param_ty)] = f.params.as_slice() else {
        bail!("{who}: the domain analysis needs exactly one integer parameter");
    };
    let mut env: Vec<Option<Value>> = vec![None; f.locals.len()];
    for id in f.param_ids() {
        env[id as usize] = Some(Value::Shifted(0));
    }
    let mut max_input = param_ty.max_unsigned();
    let value = |env: &[Option<Value>], op: &Operand| match op {
        Operand::Const { bits, .. } => Value::Const(*bits),
        Operand::Local(id) => env[*id as usize].expect("validated: assigned before use"),
    };

    for (i, op) in f.body.iter().enumerate() {
        match op {
            Op::Copy { dst, src } => env[*dst as usize] = Some(value(&env, src)),
            Op::Binary { dst, op: BinOp::Add, ty: Ty::Int(ty), lhs, rhs, .. } => {
                let max = ty.max_unsigned();
                let sum = match (value(&env, lhs), value(&env, rhs)) {
                    (Value::Shifted(c), Value::Const(k)) | (Value::Const(k), Value::Shifted(c)) => {
                        // Defined only while x + c + k <= max.
                        let Some(bound) = c.checked_add(k).and_then(|ck| max.checked_sub(ck)) else {
                            bail!("{who}: op {i}: overflows for every input");
                        };
                        max_input = max_input.min(bound);
                        Value::Shifted(c + k)
                    }
                    (Value::Const(a), Value::Const(b)) => match a.checked_add(b).filter(|s| *s <= max) {
                        Some(s) => Value::Const(s),
                        None => bail!("{who}: op {i}: overflows for every input"),
                    },
                    (Value::Shifted(_), Value::Shifted(_)) => bail!("{who}: op {i}: adds the parameter to itself"),
                };
                env[*dst as usize] = Some(sum);
            }
            Op::Return { value: v } => {
                return match value(&env, v) {
                    Value::Shifted(offset) => Ok(Domain { max_input, offset }),
                    Value::Const(_) => {
                        bail!("{who}: returns a constant; the guard proof needs a result of the form x + K")
                    }
                };
            }
            Op::Cond { .. } => bail!("{who}: op {i}: branches; a constant offset cannot model it"),
            Op::Construct { .. } | Op::Call { .. } | Op::Extract { .. } => {
                unreachable!("validated: a one-parameter function returns its parameter's type and calls nothing")
            }
            Op::Binary { op, .. } => bail!("{who}: op {i}: `{op}` is outside the additive model"),
            Op::Unsupported { .. } => unreachable!("validated: no unsupported operations"),
        }
    }
    unreachable!("validated functions end in a return")
}

/// What a validated one-parameter function computes on the inputs it admits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    /// RFC 0001: `x + offset` on `0..=max_input`.
    Offset(Domain),
    /// RFC 0004: on `0..=max_input`, `x + a` when `x < t` and `(x - t) * m` otherwise; undefined above.
    Piecewise { t: u128, a: u128, m: u128, max_input: u128 },
}

impl Shape {
    /// The last admitted input; every input up to it is admitted.
    pub fn max_input(&self) -> u128 {
        match self {
            Shape::Offset(d) => d.max_input,
            Shape::Piecewise { max_input, .. } => *max_input,
        }
    }
}

/// A local's value on one path, in terms of the parameter `x`.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Sym {
    /// `x + c`.
    Shifted(u128),
    Const(u128),
    /// The test `x < t`.
    Below(u128),
    /// `x - t`, on the arm where `x >= t`.
    Lowered(u128),
    /// `(x - t) * m`, on the arm where `x >= t`.
    Scaled(u128, u128),
    /// A join: `low` where `x < t`, `high` otherwise.
    Joined(Box<Sym>, Box<Sym>),
}

/// Which inputs reach an operation.
#[derive(Clone, Copy)]
enum Path {
    All,
    Below(u128),
    AtLeast(u128),
}

struct Piecewise {
    who: String,
    /// The type's maximum `N`.
    max: u128,
    env: Vec<Option<Sym>>,
    /// The last input on which every strict operation seen so far is defined. Additions are checked for every
    /// input that reaches them and subtractions follow the test, so only multiplications lower it.
    limit: u128,
}

impl Piecewise {
    fn value(&self, op: &Operand) -> Sym {
        match op {
            Operand::Const { bits, .. } => Sym::Const(*bits),
            Operand::Local(id) => self.env[*id as usize].clone().expect("validated: assigned before use"),
        }
    }

    /// The symbolic result of one operation on `path`, or a diagnostic for anything outside the model.
    fn binary(&self, at: &Loc, path: Path, op: BinOp, lhs: &Operand, rhs: &Operand) -> Result<Sym> {
        let who = &self.who;
        let unmodeled = || anyhow::anyhow!("{who}: {at}: `{op}` here is outside the piecewise model of RFC 0004");
        Ok(match (op, path, self.value(lhs), self.value(rhs)) {
            (BinOp::Lt, Path::All, Sym::Shifted(0), Sym::Const(t)) if t > 0 => Sym::Below(t),
            (BinOp::Add, Path::Below(t), Sym::Shifted(0), Sym::Const(a))
            | (BinOp::Add, Path::Below(t), Sym::Const(a), Sym::Shifted(0)) => {
                // Every x < t must be safe: (t - 1) + a <= N.
                if (t - 1).checked_add(a).is_none_or(|top| top > self.max) {
                    bail!("{who}: {at}: x + {a} overflows for some x < {t}");
                }
                Sym::Shifted(a)
            }
            (BinOp::Sub, Path::AtLeast(t), Sym::Shifted(0), Sym::Const(k)) if k == t => Sym::Lowered(t),
            (BinOp::Mul, Path::AtLeast(t), Sym::Lowered(l), Sym::Const(m))
            | (BinOp::Mul, Path::AtLeast(t), Sym::Const(m), Sym::Lowered(l))
                if l == t && m > 0 =>
            {
                Sym::Scaled(t, m)
            }
            _ => return Err(unmodeled()),
        })
    }

    fn block(&mut self, ops: &[Op], loc: &dyn Fn(usize) -> Loc, path: Path) -> Result<Option<Sym>> {
        for (i, op) in ops.iter().enumerate() {
            let at = &loc(i);
            match op {
                Op::Copy { dst, src } => self.env[*dst as usize] = Some(self.value(src)),
                Op::Binary { dst, op, lhs, rhs, .. } => {
                    let value = self.binary(at, path, *op, lhs, rhs)?;
                    if let Sym::Scaled(t, m) = value {
                        // Defined while x - t <= floor(N / m). In u128, t + N / m cannot overflow for N < 2^127.
                        self.limit = self.limit.min(t + self.max / m);
                    }
                    self.env[*dst as usize] = Some(value);
                }
                Op::Cond { test, then_ops, else_ops } => {
                    let Sym::Below(t) = self.value(test) else {
                        bail!("{}: {at}: branches on a test other than `x < T`", self.who);
                    };
                    let before = self.env.clone();
                    self.block(then_ops, &|index| at.arm(true, index), Path::Below(t))?;
                    let low = std::mem::replace(&mut self.env, before.clone());
                    self.block(else_ops, &|index| at.arm(false, index), Path::AtLeast(t))?;
                    let high = std::mem::replace(&mut self.env, before);
                    // Validation guarantees that only locals assigned on both arms are read afterwards.
                    for (slot, (l, h)) in self.env.iter_mut().zip(low.into_iter().zip(high)) {
                        if slot.is_none()
                            && let (Some(l), Some(h)) = (l, h)
                        {
                            *slot = Some(Sym::Joined(Box::new(l), Box::new(h)));
                        }
                    }
                }
                Op::Return { value } => return Ok(Some(self.value(value))),
                Op::Construct { .. } | Op::Call { .. } | Op::Extract { .. } => {
                    unreachable!("validated: a one-parameter function has no tuple and calls nothing")
                }
                Op::Unsupported { .. } => unreachable!("validated: no unsupported operations"),
            }
        }
        Ok(None)
    }
}

/// The function's shape: `Offset` for straight-line code, `Piecewise` for RFC 0004's branch. The constants come
/// from the typed MIR alone; anything the two models do not cover is rejected rather than approximated.
pub fn shape(f: &Function) -> Result<Shape> {
    if !f.branches() {
        return domain(f).map(Shape::Offset);
    }
    let who = f.qualified_name();
    let [Ty::Int(ty @ IntTy { signed: false, .. })] = f.params.as_slice() else {
        bail!("{who}: the piecewise analysis needs exactly one unsigned integer parameter");
    };
    let mut env: Vec<Option<Sym>> = vec![None; f.locals.len()];
    for id in f.param_ids() {
        env[id as usize] = Some(Sym::Shifted(0));
    }
    let mut p = Piecewise { who: who.clone(), max: ty.max_unsigned(), env, limit: ty.max_unsigned() };
    let result = p.block(&f.body, &Loc::top, Path::All)?.expect("validated functions end in a return");
    let Sym::Joined(low, high) = result else {
        bail!("{who}: returns something other than the branch's joined result");
    };
    let (Sym::Shifted(a), Sym::Scaled(t, m)) = (*low, *high) else {
        bail!("{who}: the branch's arms are not `x + A` below T and `(x - T) * M` from T on");
    };
    // Both arms are safe throughout 0..=B: below t by the checks on additions, from t on up to the tightest
    // multiplication, including any whose result is not returned.
    Ok(Shape::Piecewise { t, a, m, max_input: p.limit })
}

/// What the guard proof and the host run need of one validated function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Model {
    /// RFCs 0001 and 0004: one parameter.
    Shape(Shape),
    /// RFC 0010's word profile: every feasible path.
    Paths(Vec<WordPath>),
}

/// `functions` is the whole export, which a word-profile function's calls are resolved in.
pub fn model(f: &Function, functions: &[Function]) -> Result<Model> {
    if is_word_profile(f) { paths(f, functions).map(Model::Paths) } else { shape(f).map(Model::Shape) }
}

/// The model of each of an export's `functions`, in order.
pub fn models(functions: &[Function]) -> Result<Vec<Model>> {
    functions.iter().map(|f| model(f, functions)).collect()
}

/// A value of a word-profile function (RFC 0010) in terms of its parameters, over the naturals.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    /// The `i`th parameter.
    Param(usize),
    Const(u128),
    /// A strict addition, subtraction, multiplication, division or remainder, a comparison, or `bit-and`,
    /// `bit-or` or `bit-xor` of two tests.
    Binary(BinOp, Box<Expr>, Box<Expr>),
}

/// What one strict operation needs to stay inside its type, which the Yul checks before it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Guard {
    /// `a + b ≤ max`.
    Sum { a: Expr, b: Expr, max: u128 },
    /// `b ≤ a`.
    Difference { a: Expr, b: Expr },
    /// `a × b ≤ max` (RFC 0017).
    Product { a: Expr, b: Expr, max: u128 },
    /// `0 < b`, for a division or a remainder (RFC 0017).
    Divisor { b: Expr },
}

/// One feasible path through a word-profile function: the tests it takes, each with the arm chosen, the guards
/// of the strict operations it runs, in order, and its result scalars. A call contributes its callee's path,
/// with the callee's parameters replaced by the call's arguments.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WordPath {
    pub tests: Vec<(Expr, bool)>,
    pub guards: Vec<Guard>,
    pub results: Vec<Expr>,
}

/// Every feasible path through a validated word-profile function, whose calls are resolved in `functions`.
/// Branches on the same test local follow the same arm until the local is assigned again, so `k` distinct tests give at most `2^k` paths, and a
/// call multiplies the caller's paths by the callee's. The admitted inputs are exactly those on which some
/// path's tests and guards all hold, which is what the generated Yul checks. Fails as soon as there are more
/// than `MAX_PATHS`, so a function with many branches is rejected without enumerating them all.
pub fn paths(f: &Function, functions: &[Function]) -> Result<Vec<WordPath>> {
    paths_with(f, functions, &mut HashMap::new())
}

/// The paths of the functions already walked, by item ID.
type Walked = HashMap<u64, Vec<WordPath>>;

/// `paths`, reusing and extending `callees`. Each callee is walked once however many call sites and caller paths
/// reach it.
fn paths_with(f: &Function, functions: &[Function], callees: &mut Walked) -> Result<Vec<WordPath>> {
    let who = f.qualified_name();
    let mut env: Vec<Option<Held>> = vec![None; f.locals.len()];
    for (i, id) in f.param_ids().enumerate() {
        env[id as usize] = Some(Held::Scalar(Expr::Param(i)));
    }
    let start = Walk { env, decided: vec![], path: WordPath { tests: vec![], guards: vec![], results: vec![] } };
    let mut done = vec![];
    walk(&mut Cx { who: &who, functions, callees }, vec![(&f.body, 0)], start, &mut done)?;
    Ok(done)
}

/// The most paths a guard predicate is generated for: six independent branches.
pub const MAX_PATHS: usize = 64;

#[derive(Debug, Clone)]
enum Held {
    Scalar(Expr),
    Tuple(Vec<Expr>),
}

#[derive(Clone)]
struct Walk {
    env: Vec<Option<Held>>,
    /// The test locals already branched on, and the arm taken.
    decided: Vec<(LocalId, bool)>,
    path: WordPath,
}

impl Walk {
    fn held(&self, id: LocalId) -> &Held {
        self.env[id as usize].as_ref().expect("validated: assigned before use")
    }

    fn scalar(&self, op: &Operand) -> Expr {
        match op {
            Operand::Const { bits, .. } => Expr::Const(*bits),
            Operand::Local(id) => match self.held(*id) {
                Held::Scalar(e) => e.clone(),
                Held::Tuple(_) => unreachable!("validated: a tuple is only returned or extracted from"),
            },
        }
    }

    /// Runs one operation that neither branches, calls nor returns, recording a strict operation's guard.
    fn straight(&mut self, op: &Op) {
        match op {
            Op::Copy { dst, src } => self.env[*dst as usize] = Some(Held::Scalar(self.scalar(src))),
            Op::Binary { dst, op, ty, lhs, rhs, .. } => {
                let (a, b) = (self.scalar(lhs), self.scalar(rhs));
                let max = || match ty {
                    Ty::Int(t) => t.max_unsigned(),
                    _ => unreachable!("validated: arithmetic on u128"),
                };
                let guard = match op {
                    BinOp::Add => Some(Guard::Sum { a: a.clone(), b: b.clone(), max: max() }),
                    BinOp::Sub => Some(Guard::Difference { a: a.clone(), b: b.clone() }),
                    BinOp::Mul => Some(Guard::Product { a: a.clone(), b: b.clone(), max: max() }),
                    BinOp::Div | BinOp::Rem => Some(Guard::Divisor { b: b.clone() }),
                    _ => None,
                };
                self.path.guards.extend(guard);
                self.env[*dst as usize] = Some(Held::Scalar(Expr::Binary(*op, Box::new(a), Box::new(b))));
            }
            Op::Construct { dst, fields, .. } => {
                self.env[*dst as usize] = Some(Held::Tuple(fields.iter().map(|f| self.scalar(f)).collect()));
            }
            Op::Extract { dst, src: Operand::Local(id), field, .. } => {
                let Held::Tuple(fields) = self.held(*id) else { unreachable!("validated: extracts from a tuple") };
                self.env[*dst as usize] = Some(Held::Scalar(fields[*field as usize].clone()));
            }
            Op::Extract { .. } => unreachable!("validated: extracts from a tuple local"),
            Op::Cond { .. } | Op::Call { .. } | Op::Return { .. } | Op::Unsupported { .. } => {
                unreachable!("walk handles branches, calls and returns")
            }
        }
    }
}

struct Cx<'a> {
    who: &'a str,
    functions: &'a [Function],
    callees: &'a mut Walked,
}

impl Cx<'_> {
    /// The paths of the callee `g`, walked on its first call.
    fn callee_paths(&mut self, g: &Function) -> Result<Vec<WordPath>> {
        if let Some(p) = self.callees.get(&g.item_id) {
            return Ok(p.clone());
        }
        let p = paths_with(g, self.functions, self.callees)?;
        self.callees.insert(g.item_id, p.clone());
        Ok(p)
    }
}

/// What remains to run on a path: each enclosing block's operations from its next index on, innermost last.
type Frames<'f> = Vec<(&'f [Op], usize)>;

fn walk<'f>(cx: &mut Cx, mut frames: Frames<'f>, mut w: Walk, done: &mut Vec<WordPath>) -> Result<()> {
    let who = cx.who;
    loop {
        let Some((ops, next)) = frames.last_mut() else { bail!("{who}: a path does not end in a return") };
        let ops: &'f [Op] = ops;
        let Some(op) = ops.get(*next) else {
            frames.pop();
            continue;
        };
        *next += 1;
        // A branch decided on a local holds only until the local is assigned again.
        if let Some(dst) = op.dst() {
            w.decided.retain(|(id, _)| *id != dst);
        }
        match op {
            Op::Cond { test: Operand::Local(id), then_ops, else_ops } => {
                let test = w.scalar(&Operand::Local(*id));
                let arms: Vec<bool> = match w.decided.iter().find(|(t, _)| t == id) {
                    Some((_, taken)) => vec![*taken],
                    None => vec![true, false],
                };
                for taken in arms {
                    let mut next = w.clone();
                    if !next.decided.iter().any(|(t, _)| t == id) {
                        next.decided.push((*id, taken));
                        next.path.tests.push((test.clone(), taken));
                    }
                    let mut inner = frames.clone();
                    inner.push((if taken { then_ops } else { else_ops }, 0));
                    walk(cx, inner, next, done)?;
                }
                return Ok(());
            }
            Op::Cond { .. } => unreachable!("validated: a branch tests a local"),
            Op::Call { dst, callee, args } => {
                let g = Function::by_id(cx.functions, *callee).expect("validated: the callee is exported");
                let args: Vec<Expr> = args.iter().map(|a| w.scalar(a)).collect();
                for p in cx.callee_paths(g)? {
                    let mut next = w.clone();
                    next.path.tests.extend(p.tests.iter().map(|(e, taken)| (e.substitute(&args), *taken)));
                    next.path.guards.extend(p.guards.iter().map(|g| g.substitute(&args)));
                    let mut results: Vec<Expr> = p.results.iter().map(|e| e.substitute(&args)).collect();
                    next.env[*dst as usize] = Some(match g.result {
                        Ty::Tuple(_) => Held::Tuple(results),
                        _ => Held::Scalar(results.remove(0)),
                    });
                    walk(cx, frames.clone(), next, done)?;
                }
                return Ok(());
            }
            Op::Return { value } => {
                if done.len() == MAX_PATHS {
                    bail!("{who}: has more than {MAX_PATHS} paths, the most the guard proof is generated for");
                }
                w.path.results = match value {
                    Operand::Local(id) => match w.held(*id).clone() {
                        Held::Scalar(e) => vec![e],
                        Held::Tuple(fields) => fields,
                    },
                    Operand::Const { bits, .. } => vec![Expr::Const(*bits)],
                };
                done.push(w.path);
                return Ok(());
            }
            other => w.straight(other),
        }
    }
}

impl Expr {
    /// The expression with each parameter `i` replaced by `args[i]`: a callee's value at a call site.
    pub fn substitute(&self, args: &[Expr]) -> Expr {
        match self {
            Expr::Param(i) => args[*i].clone(),
            Expr::Const(c) => Expr::Const(*c),
            Expr::Binary(op, a, b) => Expr::Binary(*op, Box::new(a.substitute(args)), Box::new(b.substitute(args))),
        }
    }

    /// The expression in a Rattle contract over the naturals, naming parameter `i` by `names[i]`. A test is a
    /// proposition: `bit-and` is `×`, `bit-or` is `⊎`.
    pub fn spec(&self, names: &[String]) -> String {
        let go = |e: &Expr| e.spec(names);
        match self {
            Expr::Param(i) => names[*i].clone(),
            Expr::Const(c) => c.to_string(),
            Expr::Binary(op, a, b) => {
                let (a, b) = (go(a), go(b));
                match op {
                    BinOp::Add => format!("({a} + {b})"),
                    BinOp::Sub => format!("({a} - {b})"),
                    BinOp::Mul => format!("({a} * {b})"),
                    BinOp::Div => format!("({a} / {b})"),
                    BinOp::Rem => format!("({a} % {b})"),
                    BinOp::Lt => format!("({a} < {b})"),
                    BinOp::Le => format!("({a} ≤ {b})"),
                    BinOp::Gt => format!("({b} < {a})"),
                    BinOp::Ge => format!("({b} ≤ {a})"),
                    BinOp::Eq => format!("({a} ≡ {b})"),
                    BinOp::Ne => format!("¬ ({a} ≡ {b})"),
                    BinOp::BitAnd => format!("({a} × {b})"),
                    BinOp::BitOr => format!("({a} ⊎ {b})"),
                    BinOp::BitXor => format!("(({a} × ¬ {b}) ⊎ (¬ {a} × {b}))"),
                    _ => unreachable!("validated: word-profile operators"),
                }
            }
        }
    }
}

impl Guard {
    pub fn spec(&self, names: &[String]) -> String {
        match self {
            Guard::Sum { a, b, max } => format!("({} + {} ≤ {max})", a.spec(names), b.spec(names)),
            Guard::Difference { a, b } => format!("({} ≤ {})", b.spec(names), a.spec(names)),
            Guard::Product { a, b, max } => format!("({} * {} ≤ {max})", a.spec(names), b.spec(names)),
            Guard::Divisor { b } => format!("(0 < {})", b.spec(names)),
        }
    }

    /// The guard with each parameter `i` replaced by `args[i]`.
    pub fn substitute(&self, args: &[Expr]) -> Guard {
        match self {
            Guard::Sum { a, b, max } => Guard::Sum { a: a.substitute(args), b: b.substitute(args), max: *max },
            Guard::Difference { a, b } => Guard::Difference { a: a.substitute(args), b: b.substitute(args) },
            Guard::Product { a, b, max } => Guard::Product { a: a.substitute(args), b: b.substitute(args), max: *max },
            Guard::Divisor { b } => Guard::Divisor { b: b.substitute(args) },
        }
    }
}

impl WordPath {
    /// The proposition that this path is taken and every strict operation on it is defined.
    pub fn spec(&self, names: &[String]) -> String {
        let tests =
            self.tests.iter().map(|(e, taken)| if *taken { e.spec(names) } else { format!("¬ {}", e.spec(names)) });
        let guards = self.guards.iter().map(|g| g.spec(names));
        let parts: Vec<String> = tests.chain(guards).collect();
        // A bare numeral has no type for Rattle to infer; a word-profile function always has a parameter.
        if parts.is_empty() { format!("({0} ≡ {0})", names[0]) } else { format!("({})", parts.join(" × ")) }
    }
}

/// The admission predicate of a word-profile function: some path is taken with all its guards holding.
pub fn admission(paths: &[WordPath], names: &[String]) -> String {
    paths.iter().map(|p| p.spec(names)).collect::<Vec<_>>().join(" ⊎ ")
}
