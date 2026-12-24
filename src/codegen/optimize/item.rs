//! Runs a word-profile function on polynomials, giving the checks it makes and the values it returns.
//!
//! Every path through the branches runs separately. A strict operation adds the check that MIR needs, unless the
//! facts of the path prove it. At the end of a function, paths that return the same words are joined into one, if a
//! single list of checks is equivalent to each path's own.

use std::collections::BTreeMap;

use num_bigint::BigInt;

use super::facts::{Atom, Atoms, Facts, MAX_TERMS, pow2};
use super::poly::Poly;
use crate::mir::ir::{BinOp, Function, LocalId, Op, Operand, Ty};

/// How many paths may be open at once.
const MAX_PATHS: usize = 16;

/// A scalar with bounds from the operations that made it, which can be tighter than those of its polynomial.
#[derive(Debug, Clone)]
pub struct Int {
    pub p: Poly,
    lo: BigInt,
    hi: BigInt,
}

impl Int {
    /// A value of an unsigned type with this maximum.
    pub fn typed(p: Poly, max: BigInt) -> Int {
        Int { p, lo: BigInt::ZERO, hi: max }
    }
}

/// A comparison: polynomials that are all natural exactly when it holds, and ones that are when it does not.
#[derive(Debug, Clone)]
struct Test {
    yes: Vec<Poly>,
    /// Empty if nothing is known about a failure, as for an inequality of unordered values.
    no: Vec<Poly>,
}

#[derive(Debug, Clone)]
enum Value {
    Int(Int),
    Test(Test),
    Tuple(Vec<Int>),
}

/// What a path did, in order: the branches it took and the checks it passed, each as a natural polynomial.
#[derive(Debug, Clone)]
enum Event {
    Took(Poly),
    Checked(Poly),
}

#[derive(Debug, Clone)]
struct Path {
    facts: Facts,
    log: Vec<Event>,
}

/// One path through a block, with its locals and the value it returned, if it did.
type Live = (Path, BTreeMap<LocalId, Value>, Option<Value>);

/// What a call of an item amounts to.
pub struct Summary {
    /// The call reverts exactly unless each is at least 0. Each may assume the ones before it.
    pub checks: Vec<Poly>,
    pub results: Vec<Int>,
    /// The facts once every check has passed.
    pub facts: Facts,
}

/// Summarizes a call of `f`, or returns `None` if it has an operation, a shape or a size this does not follow.
pub fn summarize(
    f: &Function,
    functions: &[Function],
    atoms: &mut Atoms,
    facts: &Facts,
    args: Vec<Int>,
) -> Option<Summary> {
    let mut run = Run { functions, atoms };
    let path = Path { facts: facts.clone(), log: vec![] };
    let mut ends = run.call(f, path, args.into_iter().map(Value::Int).collect())?;
    let (path, value) = ends.pop().filter(|_| ends.is_empty())?;
    let results = match value {
        Value::Int(v) => vec![v],
        Value::Tuple(fields) => fields,
        Value::Test(_) => return None,
    };
    let check = |e| match e {
        Event::Checked(p) => Some(p),
        Event::Took(_) => None,
    };
    let checks = path.log.into_iter().map(check).collect::<Option<_>>()?;
    Some(Summary { checks, results, facts: path.facts })
}

struct Run<'a> {
    functions: &'a [Function],
    atoms: &'a mut Atoms,
}

impl Run<'_> {
    fn call(&mut self, f: &Function, path: Path, args: Vec<Value>) -> Option<Vec<(Path, Value)>> {
        let (start, before) = (path.log.len(), path.facts.clone());
        let locals = f.param_ids().zip(args).collect();
        let ends = self.block(&f.body, vec![(path, locals, None)])?;
        let ends = ends.into_iter().map(|(p, _, v)| Some((p, v?))).collect::<Option<Vec<_>>>()?;
        self.join(ends, start, &before)
    }

    fn block(&mut self, ops: &[Op], mut live: Vec<Live>) -> Option<Vec<Live>> {
        for op in ops {
            let mut next = vec![];
            for (path, locals, returned) in live {
                if returned.is_some() {
                    next.push((path, locals, returned));
                } else {
                    next.extend(self.op(op, path, locals)?);
                }
            }
            if next.len() > MAX_PATHS {
                return None;
            }
            live = next;
        }
        Some(live)
    }

    fn op(&mut self, op: &Op, mut path: Path, mut locals: BTreeMap<LocalId, Value>) -> Option<Vec<Live>> {
        match op {
            Op::Copy { dst, src } => {
                let v = operand(&locals, src)?;
                locals.insert(*dst, v);
            }
            Op::Binary { dst, op, ty: Ty::Int(ty), lhs, rhs, .. } => {
                let (a, b) = (integer(&locals, lhs)?, integer(&locals, rhs)?);
                let v = self.binary(&mut path, *op, BigInt::from(ty.max_unsigned()), a, b)?;
                locals.insert(*dst, v);
            }
            Op::Construct { dst, fields, .. } => {
                let fields = fields.iter().map(|o| integer(&locals, o)).collect::<Option<_>>()?;
                locals.insert(*dst, Value::Tuple(fields));
            }
            Op::Extract { dst, src: Operand::Local(id), field, .. } => {
                let Value::Tuple(fields) = locals.get(id)? else { return None };
                let v = Value::Int(fields.get(*field as usize)?.clone());
                locals.insert(*dst, v);
            }
            Op::Call { dst, callee, args } => {
                let f = Function::by_id(self.functions, *callee)?;
                let args = args.iter().map(|o| operand(&locals, o)).collect::<Option<_>>()?;
                let ends = self.call(f, path, args)?;
                let assign = |(path, v)| {
                    let mut locals = locals.clone();
                    locals.insert(*dst, v);
                    (path, locals, None)
                };
                return Some(ends.into_iter().map(assign).collect());
            }
            Op::Return { value } => {
                let v = operand(&locals, value)?;
                return Some(vec![(path, locals, Some(v))]);
            }
            Op::Cond { test, then_ops, else_ops } => {
                let Value::Test(test) = operand(&locals, test)? else { return None };
                let holds = |ps: &[Poly]| !ps.is_empty() && ps.iter().all(|p| path.facts.proves(self.atoms, p));
                if holds(&test.yes) {
                    return self.block(then_ops, vec![(path, locals, None)]);
                }
                if holds(&test.no) {
                    return self.block(else_ops, vec![(path, locals, None)]);
                }
                let mut out = vec![];
                for (ops, taken) in [(else_ops, &test.no), (then_ops, &test.yes)] {
                    let mut path = path.clone();
                    for p in taken {
                        path.facts.assume(self.atoms, p);
                        path.log.push(Event::Took(p.clone()));
                    }
                    out.extend(self.block(ops, vec![(path, locals.clone(), None)])?);
                }
                return Some(out);
            }
            Op::Binary { .. } | Op::Extract { .. } | Op::Unsupported { .. } => return None,
        }
        Some(vec![(path, locals, None)])
    }

    /// A strict operation or a comparison of two values of the type with this maximum.
    fn binary(&mut self, path: &mut Path, op: BinOp, max: BigInt, a: Int, b: Int) -> Option<Value> {
        let [a, b] = [a, b].map(|v| {
            let p = path.facts.simplify(self.atoms, &v.p);
            let (lo, hi) = path.facts.range(&p);
            Int { p, lo: v.lo.max(lo), hi: v.hi.min(hi) }
        });
        if a.p.len() * b.p.len() > MAX_TERMS {
            return None;
        }
        let one = BigInt::from(1);
        let above = |hi: &BigInt, p: &Poly| (*hi > max).then(|| Poly::constant(max.clone()).sub(p));
        let (check, p, lo, hi) = match op {
            BinOp::Add => {
                let (p, hi) = (a.p.add(&b.p), &a.hi + &b.hi);
                (above(&hi, &p), p, a.lo + b.lo, hi.min(max))
            }
            BinOp::Mul => {
                let (p, hi) = (a.p.mul(&b.p), &a.hi * &b.hi);
                (above(&hi, &p), p, a.lo * b.lo, hi.min(max))
            }
            BinOp::Sub => {
                let p = a.p.sub(&b.p);
                (
                    (a.lo < b.hi).then(|| p.clone()),
                    p,
                    (&a.lo - &b.hi).max(BigInt::ZERO),
                    (a.hi - b.lo).max(BigInt::ZERO),
                )
            }
            BinOp::Div | BinOp::Rem => {
                if b.lo < one {
                    self.require(path, &b.p.offset(-1));
                }
                // The operations that made the dividend bound it, which its expanded form may no longer show.
                for bound in [a.p.clone(), Poly::constant(a.hi.clone()).sub(&a.p)] {
                    path.facts.admit(self.atoms, &bound);
                    if !path.facts.proves(self.atoms, &bound) {
                        path.facts.assume(self.atoms, &bound);
                    }
                }
                let q = path.facts.quotient(self.atoms, &a.p, &b.p)?;
                if op == BinOp::Div {
                    (None, q, a.lo / b.hi.max(one.clone()), a.hi / b.lo.max(one))
                } else {
                    (None, a.p.sub(&b.p.mul(&q)), BigInt::ZERO, a.hi.min(b.hi - 1))
                }
            }
            _ => {
                let (d, e) = (a.p.sub(&b.p), b.p.sub(&a.p));
                let test = |yes: &[&Poly], no: &[&Poly]| {
                    let list = |ps: &[&Poly]| ps.iter().map(|p| (*p).clone()).collect();
                    Test { yes: list(yes), no: list(no) }
                };
                // Of two values known to be ordered, the unequal are apart by at least one.
                let apart: Vec<Poly> = [&d, &e]
                    .into_iter()
                    .filter(|p| path.facts.proves(self.atoms, p))
                    .take(1)
                    .map(|p| p.offset(-1))
                    .collect();
                let equal = Test { yes: vec![d.clone(), e.clone()], no: apart };
                return Some(Value::Test(match op {
                    BinOp::Lt => test(&[&e.offset(-1)], &[&d]),
                    BinOp::Gt => test(&[&d.offset(-1)], &[&e]),
                    BinOp::Le => test(&[&e], &[&d.offset(-1)]),
                    BinOp::Ge => test(&[&d], &[&e.offset(-1)]),
                    BinOp::Eq => equal,
                    BinOp::Ne => Test { yes: equal.no, no: equal.yes },
                    _ => return None,
                }));
            }
        };
        if let Some(p) = check {
            self.require(path, &p);
        }
        if p.len() > MAX_TERMS {
            return None;
        }
        path.facts.admit(self.atoms, &p);
        Some(Value::Int(Int { p, lo, hi }))
    }

    /// Checks that `p` is natural, unless the path proves it.
    fn require(&mut self, path: &mut Path, p: &Poly) {
        let p = path.facts.simplify(self.atoms, p);
        let p = self.unfloored(&p);
        path.facts.admit(self.atoms, &p);
        if !path.facts.proves(self.atoms, &p) {
            path.facts.assume(self.atoms, &p);
            path.log.push(Event::Checked(p));
        }
    }

    /// An equivalent of `p ≥ 0` without a quotient by a constant, if `p` compares just that with a constant:
    /// `c ≥ ⌊n / k⌋` is `k·(c + 1) − 1 ≥ n`, and `⌊n / k⌋ ≥ c` is `n ≥ k·c`.
    fn unfloored(&self, p: &Poly) -> Poly {
        let terms: Vec<_> = p.terms().filter(|(m, _)| !m.is_empty()).collect();
        let [(m, c)] = terms.as_slice() else { return p.clone() };
        let ([a], one) = (m.as_slice(), BigInt::from(1)) else { return p.clone() };
        let Atom::Quotient { n, d, .. } = self.atoms.get(*a) else { return p.clone() };
        let (Some(k), constant) = (d.as_constant(), p.coefficient(&[])) else { return p.clone() };
        if **c == one {
            self.unfloored(&n.offset(k * constant))
        } else if **c == -&one {
            self.unfloored(&Poly::constant(k * (constant + 1) - 1).sub(n))
        } else {
            p.clone()
        }
    }

    /// Ends a function: recombines limb pairs and joins its paths into one where their checks and words agree.
    /// `before` holds the facts at the call and `start` the log's length there.
    fn join(&mut self, mut ends: Vec<(Path, Value)>, start: usize, before: &Facts) -> Option<Vec<(Path, Value)>> {
        if ends.len() > 1
            && let Some(joined) = self.joined(&ends, start, before)
        {
            ends = vec![joined];
        }
        for (path, value) in &mut ends {
            if let Value::Tuple(fields) = value {
                for pair in fields.as_chunks_mut::<2>().0 {
                    self.recombine(path, pair);
                }
            }
        }
        Some(ends)
    }

    /// Writes two limbs as the low and high half of the word they form: a limb is below 2¹²⁸, so they are its
    /// remainder and quotient. Two values that form no word come out unchanged.
    fn recombine(&mut self, path: &mut Path, pair: &mut [Int]) {
        let k = pow2(128);
        let word = path.facts.simplify(self.atoms, &word(pair));
        path.facts.assume(self.atoms, &word);
        path.facts.assume(self.atoms, &Poly::constant(pow2(256) - 1).sub(&word));
        if let Some(high) = path.facts.quotient(self.atoms, &word, &Poly::constant(k.clone())) {
            pair[0].p = word.plus(&high, &-k);
            pair[1].p = high;
        }
    }

    fn joined(&mut self, ends: &[(Path, Value)], start: usize, before: &Facts) -> Option<(Path, Value)> {
        let checks = self.common_checks(ends, start, before)?;
        let mut path = Path { facts: before.clone(), log: ends[0].0.log[..start].to_vec() };
        for p in &checks {
            path.facts.assume(self.atoms, p);
            path.log.push(Event::Checked(p.clone()));
        }
        let first = ends[0].1.fields()?;
        let same = |run: &mut Self, of: &dyn Fn(&[Int]) -> Poly| {
            let want = of(first);
            let agrees = |(path, value): &(Path, Value)| {
                let mut facts = path.facts.clone();
                let got = of(value.fields()?);
                (facts.simplify(run.atoms, &want) == facts.simplify(run.atoms, &got)).then_some(())
            };
            ends.iter().map(agrees).collect::<Option<Vec<_>>>().map(|_| want)
        };
        let mut fields = vec![];
        for i in (0..first.len()).step_by(2) {
            // A limb pair may take different forms on two paths that make one word.
            let word = (i + 1 < first.len()).then(|| same(self, &|v| word(&v[i..i + 2]))).flatten();
            if let Some(word) = word {
                path.facts.assume(self.atoms, &word);
                path.facts.assume(self.atoms, &Poly::constant(pow2(256) - 1).sub(&word));
                let k = pow2(128);
                let high = path.facts.quotient(self.atoms, &word, &Poly::constant(k.clone()))?;
                fields.extend([word.plus(&high, &-&k), high].map(|p| Int::typed(p, &k - 1)));
            } else {
                for j in i..first.len().min(i + 2) {
                    let p = same(self, &|v| v[j].p.clone())?;
                    path.facts.admit(self.atoms, &p);
                    fields.push(Int::typed(p, pow2(128) - 1));
                }
            }
        }
        let value = if let Value::Int(_) = ends[0].1 { Value::Int(fields.pop()?) } else { Value::Tuple(fields) };
        Some((path, value))
    }

    /// Checks that are equivalent, on each path, to the ones that path makes itself.
    fn common_checks(&mut self, ends: &[(Path, Value)], start: usize, before: &Facts) -> Option<Vec<Poly>> {
        let events = |i: usize| &ends[i].0.log[start..];
        let mut taken = before.clone();
        let mut checks = vec![];
        for e in events(0) {
            match e {
                Event::Took(p) => taken.assume(self.atoms, p),
                Event::Checked(p) => checks.push(p.clone()),
            }
        }
        let mut checks = independent(self.atoms, &taken, checks);
        for i in 0..checks.len() {
            let mut others = taken.clone();
            let rest = checks.iter().enumerate().filter(|(j, _)| *j != i);
            rest.for_each(|(_, p)| others.assume(self.atoms, p));
            checks[i] = self.lifted(&others, &checks[i]);
        }
        // Each path's own checks prove the common ones, and the common ones prove each of its own. The latter
        // uses only what the path had met by then, since a later branch may not be reached.
        for (i, (path, _)) in ends.iter().enumerate() {
            let mut own = path.facts.clone();
            let mut common = before.clone();
            for p in &checks {
                own.admit(self.atoms, p);
                if !own.proves(self.atoms, p) {
                    return None;
                }
                common.assume(self.atoms, p);
            }
            for e in events(i) {
                match e {
                    Event::Took(p) => common.assume(self.atoms, p),
                    Event::Checked(p) => {
                        common.admit(self.atoms, p);
                        if !common.proves(self.atoms, p) {
                            return None;
                        }
                    }
                }
            }
        }
        Some(checks)
    }

    /// A check of whole words that is equivalent under `facts` to the check `p` of their high limbs, if there is
    /// one of the forms tried.
    fn lifted(&mut self, facts: &Facts, p: &Poly) -> Poly {
        let k = pow2(128);
        let mut word = p.scale(&k);
        for (m, c) in p.terms() {
            if let [a] = m.as_slice()
                && let Atom::Quotient { n, d, .. } = self.atoms.get(*a)
                && d.as_constant().as_ref() == Some(&k)
            {
                word = word.plus(&n.sub(&Poly::atom(*a).scale(&k)), c);
            }
        }
        if word == p.scale(&k) {
            return p.clone();
        }
        // The low limbs move the word comparison by less than 2¹²⁸ in either direction, plus a carry.
        let offsets = [BigInt::ZERO, &k - 1, k.clone(), &k + &k - 1];
        let equivalent = |run: &mut Self, q: &Poly| {
            [(p, q), (q, p)].into_iter().all(|(given, claim)| {
                let mut facts = facts.clone();
                facts.assume(run.atoms, given);
                facts.admit(run.atoms, claim);
                facts.proves(run.atoms, claim)
            })
        };
        let candidates = offsets.into_iter().map(|o| word.offset(o));
        candidates.into_iter().find(|q| equivalent(self, q)).unwrap_or_else(|| p.clone())
    }
}

/// `checks` without those that the rest imply under `facts`, earlier ones going first. The conjunction is unchanged.
pub fn independent(atoms: &Atoms, facts: &Facts, mut checks: Vec<Poly>) -> Vec<Poly> {
    let mut i = 0;
    while i < checks.len() {
        let mut others = facts.clone();
        checks.iter().enumerate().filter(|(j, _)| *j != i).for_each(|(_, p)| others.assume(atoms, p));
        others.admit(atoms, &checks[i]);
        if others.proves(atoms, &checks[i]) {
            checks.remove(i);
        } else {
            i += 1;
        }
    }
    checks
}

/// `lo + 2¹²⁸·hi`.
pub fn word(pair: &[Int]) -> Poly {
    pair[0].p.plus(&pair[1].p, &pow2(128))
}

impl Value {
    fn fields(&self) -> Option<&[Int]> {
        match self {
            Value::Int(v) => Some(std::slice::from_ref(v)),
            Value::Tuple(fields) => Some(fields),
            Value::Test(_) => None,
        }
    }
}

fn operand(locals: &BTreeMap<LocalId, Value>, op: &Operand) -> Option<Value> {
    match op {
        Operand::Local(id) => locals.get(id).cloned(),
        Operand::Const { ty: Ty::Int(_), bits } => {
            let v = BigInt::from(*bits);
            Some(Value::Int(Int { p: Poly::constant(v.clone()), lo: v.clone(), hi: v }))
        }
        Operand::Const { .. } => None,
    }
}

fn integer(locals: &BTreeMap<LocalId, Value>, op: &Operand) -> Option<Int> {
    match operand(locals, op)? {
        Value::Int(v) => Some(v),
        _ => None,
    }
}
