//! What is known about the values of one path, and the prover that decides whether a check can fail.
//!
//! A fact is a polynomial known to be at least 0. `Facts::proves` looks for a combination of facts that shows the
//! same of another polynomial. It searches a bounded number of combinations, so a `false` answer means only that
//! no proof was found, and the check then stays in the code.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

use num_bigint::{BigInt, Sign};

use super::poly::{AtomId, Poly};

/// How many facts one proof may combine, and how many combinations each depth may try.
const DEPTH: usize = 4;
const BUDGET: usize = 40;

/// Rounds of deriving bounds from facts after each new one.
const ROUNDS: usize = 3;

/// How much effort the proofs for one call may take, so that no program can take the compiler long. A step costs the
/// terms it looks at, once per fact. The calls that become word arithmetic in the examples need up to 1,937,791.
const FUEL: usize = 4_000_000;

/// How deep quotients may nest. A quotient by a limb of a remainder has depth 3.
const MAX_NESTING: usize = 5;

/// A polynomial with more terms than this is not worth following.
pub const MAX_TERMS: usize = 80;

/// The variables of polynomials. Every atom is a natural number.
#[derive(Debug, Clone)]
pub enum Atom {
    /// A word that the generated code holds, as its Yul expression, and the largest value of its type.
    Word { yul: String, max: BigInt },
    /// `⌊n / d⌋`, or 0 where `n` is negative or `d` is not positive, so that it is a natural for every input.
    Quotient { n: Poly, d: Poly, depth: usize },
}

/// Every atom met so far. Paths share it, so that an identifier means the same on each.
#[derive(Debug)]
pub struct Atoms {
    all: Vec<Atom>,
    /// The effort left for the current call. Once there is none, a claim is proved only
    /// if its bounds show it.
    fuel: Cell<usize>,
}

impl Default for Atoms {
    fn default() -> Atoms {
        Atoms { all: vec![], fuel: Cell::new(FUEL) }
    }
}

impl Atoms {
    pub fn get(&self, id: AtomId) -> &Atom {
        &self.all[id as usize]
    }

    /// Allows the full effort again, for the next call.
    pub fn refuel(&self) {
        self.fuel.set(FUEL);
    }

    /// Uses up `effort`. Returns whether any was left.
    pub fn spend(&self, effort: usize) -> bool {
        self.fuel.replace(self.fuel.get().saturating_sub(effort)) > 0
    }

    /// How deep quotients nest in `p`.
    fn depth(&self, p: &Poly) -> usize {
        let depth = |a| match self.get(a) {
            Atom::Word { .. } => 0,
            Atom::Quotient { depth, .. } => *depth,
        };
        p.atoms().into_iter().map(depth).max().unwrap_or(0)
    }

    /// Whether `p` is just a word the code already holds.
    pub fn is_word(&self, p: &Poly) -> bool {
        p.atoms().iter().any(|a| *p == Poly::atom(*a) && matches!(self.get(*a), Atom::Word { .. }))
    }

    pub fn word(&mut self, yul: &str, max: BigInt) -> AtomId {
        self.all.push(Atom::Word { yul: yul.to_owned(), max });
        (self.all.len() - 1) as AtomId
    }

    /// `None` if quotients would nest too deep.
    fn quotient(&mut self, n: &Poly, d: &Poly) -> Option<AtomId> {
        let known = self.all.iter().position(|a| matches!(a, Atom::Quotient { n: m, d: e, .. } if m == n && e == d));
        let depth = 1 + self.depth(n).max(self.depth(d));
        if known.is_none() && depth <= MAX_NESTING {
            self.all.push(Atom::Quotient { n: n.clone(), d: d.clone(), depth });
        }
        let at = known.or_else(|| (depth <= MAX_NESTING).then(|| self.all.len() - 1))?;
        Some(at as AtomId)
    }
}

/// `2^k`.
pub fn pow2(k: u32) -> BigInt {
    BigInt::from(1) << k
}

fn floor_div(a: &BigInt, b: &BigInt) -> BigInt {
    let (q, r) = (a / b, a % b);
    if r.sign() == Sign::Minus { q - 1 } else { q }
}

/// The facts of one path.
#[derive(Debug, Clone, Default)]
pub struct Facts {
    /// The least and greatest value of each atom met on this path.
    bounds: BTreeMap<AtomId, (BigInt, BigInt)>,
    /// Polynomials that are at least 0.
    known: Vec<Poly>,
    /// The quotients shown to have a positive divisor and a natural dividend, whose defining facts are in `known`.
    defined: BTreeSet<AtomId>,
}

impl Facts {
    /// The least and greatest value that the atoms' bounds allow, taken term by term.
    pub fn range(&self, p: &Poly) -> (BigInt, BigInt) {
        let (mut lo, mut hi) = (BigInt::ZERO, BigInt::ZERO);
        for (m, c) in p.terms() {
            let (mut least, mut most) = (c.clone(), c.clone());
            for a in m {
                let (l, h) = &self.bounds[a];
                least *= l;
                most *= h;
            }
            let (l, h) = if c.sign() == Sign::Minus { (most, least) } else { (least, most) };
            lo += l;
            hi += h;
        }
        (lo, hi)
    }

    /// Makes every atom of `p` known on this path, and each quotient's defining facts where it is defined.
    pub fn admit(&mut self, atoms: &Atoms, p: &Poly) {
        for a in p.atoms() {
            if self.defined.contains(&a) {
                continue;
            }
            let (n, d) = match atoms.get(a) {
                Atom::Word { max, .. } => {
                    self.bounds.entry(a).or_insert_with(|| (BigInt::ZERO, max.clone()));
                    continue;
                }
                Atom::Quotient { n, d, .. } => (n, d),
            };
            self.admit(atoms, n);
            self.admit(atoms, d);
            let one = BigInt::from(1);
            let most = self.range(n).1.max(BigInt::ZERO) / self.range(d).0.max(one.clone());
            self.bounds.entry(a).or_insert((BigInt::ZERO, most));
            if self.proves(atoms, &d.offset(-1)) && self.proves(atoms, n) {
                self.defined.insert(a);
                let q = Poly::atom(a);
                let rest = n.sub(&d.mul(&q));
                self.learn(rest.clone());
                self.learn(d.sub(&rest).offset(-1));
                // ⌊c·f / d⌋ ≤ f where c ≤ d: a share of f is no more than f.
                for f in n.atoms() {
                    if let Some(c) = n.cofactor(f)
                        && self.proves(atoms, &d.sub(&c))
                    {
                        self.learn(Poly::atom(f).sub(&q));
                    }
                }
            }
        }
    }

    /// Records that `p` is at least 0.
    pub fn assume(&mut self, atoms: &Atoms, p: &Poly) {
        self.admit(atoms, p);
        self.learn(p.clone());
        // A new bound can define a quotient.
        self.admit(atoms, p);
    }

    fn learn(&mut self, p: Poly) {
        if p.as_constant().is_none() && !self.known.contains(&p) {
            self.known.push(p);
            for _ in 0..ROUNDS {
                if !(0..self.known.len()).fold(false, |changed, i| self.tighten(i) | changed) {
                    break;
                }
            }
        }
    }

    /// Derives bounds on single atoms from the `i`th fact. Returns whether one changed.
    fn tighten(&mut self, i: usize) -> bool {
        let p = &self.known[i];
        let most = self.range(p).1;
        let mut new = vec![];
        for (m, c) in p.terms() {
            let [a] = m.as_slice() else { continue };
            let (lo, hi) = &self.bounds[a];
            // p ≥ 0 bounds c·a from below by minus the greatest value of the other terms.
            if c.sign() == Sign::Minus {
                let others = &most - c * lo;
                let bound = floor_div(&others, &-c);
                if bound < *hi && bound >= *lo {
                    new.push((*a, lo.clone(), bound));
                }
            } else {
                let others = &most - c * hi;
                let bound = -floor_div(&others, c);
                if bound > *lo && bound <= *hi {
                    new.push((*a, bound, hi.clone()));
                }
            }
        }
        let changed = !new.is_empty();
        for (a, lo, hi) in new {
            let (l, h) = self.bounds.get_mut(&a).expect("bounded above");
            *l = lo.max(l.clone());
            *h = hi.min(h.clone());
        }
        changed
    }

    /// Whether a bounded search shows that `p ≥ 0` for every input on this path. The atoms of `p` must be admitted.
    /// What was assumed is always proved, even when no effort is left: `Render::failure` ends because of that.
    pub fn proves(&self, atoms: &Atoms, p: &Poly) -> bool {
        if self.known.contains(p) || self.range(p).0.sign() != Sign::Minus {
            return true;
        }
        if self.range(p).1.sign() == Sign::Minus {
            return false;
        }
        let deepen = |p: &Poly| (1..=DEPTH).any(|depth| self.search(atoms, p, depth, &mut BUDGET.clone()));
        // Over the integers, p ≥ 0 exactly when k·p + (k − 1) ≥ 0, which lets facts about a word decide a limb.
        let divisor = p.terms().filter_map(|(m, _)| match m.as_slice() {
            [a] => match atoms.get(*a) {
                Atom::Quotient { d, .. } => d.as_constant(),
                Atom::Word { .. } => None,
            },
            _ => None,
        });
        deepen(p) || divisor.max().is_some_and(|k| deepen(&p.scale(&k).offset(k - 1)))
    }

    /// Subtracts multiples of facts from `p`, each chosen to cancel one term, until its least value is natural.
    fn search(&self, atoms: &Atoms, p: &Poly, depth: usize, budget: &mut usize) -> bool {
        if self.range(p).0.sign() != Sign::Minus {
            return true;
        }
        if depth == 0 || *budget == 0 || !atoms.spend(1 + p.len() * self.known.len()) {
            return false;
        }
        *budget -= 1;
        for sign in [Sign::Minus, Sign::Plus] {
            for (m, c) in p.terms().filter(|(m, c)| !m.is_empty() && c.sign() == sign) {
                for f in &self.known {
                    let k = f.coefficient(m);
                    if k.sign() != sign {
                        continue;
                    }
                    let (k, c) = (BigInt::from(k.magnitude().clone()), BigInt::from(c.magnitude().clone()));
                    let rest = if &c % &k == BigInt::ZERO { p.plus(f, &-(c / k)) } else { p.scale(&k).plus(f, &-c) };
                    if self.search(atoms, &rest, depth - 1, budget) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Whether `p` is a 256-bit word on this path.
    pub fn is_word(&self, atoms: &Atoms, p: &Poly) -> bool {
        self.proves(atoms, p) && self.proves(atoms, &Poly::constant(pow2(256) - 1).sub(p))
    }

    /// `⌊n / d⌋` in normal form, or `None` unless `n ≥ 0` and `d ≥ 1` are proved.
    pub fn quotient(&mut self, atoms: &mut Atoms, n: &Poly, d: &Poly) -> Option<Poly> {
        self.admit(atoms, n);
        self.admit(atoms, d);
        if !self.proves(atoms, &d.offset(-1)) || !self.proves(atoms, n) {
            return None;
        }
        if self.proves(atoms, &d.sub(n).offset(-1)) {
            return Some(Poly::default());
        }
        if let Some(k) = d.as_constant() {
            if let Some(n) = n.as_constant() {
                return Some(Poly::constant(n / k));
            }
            // ⌊(k·a + b) / k⌋ = a + ⌊b / k⌋ for a natural b.
            let (mut whole, mut rest) = (Poly::default(), Poly::default());
            for (m, c) in n.terms() {
                if c % &k == BigInt::ZERO {
                    whole = whole.add(&Poly::term(m.clone(), c / &k));
                } else {
                    rest = rest.add(&Poly::term(m.clone(), c.clone()));
                }
            }
            if whole != Poly::default() && self.proves(atoms, &rest) {
                return Some(whole.add(&self.quotient(atoms, &rest, d)?));
            }
        }
        let q = Poly::atom(atoms.quotient(n, d)?);
        self.admit(atoms, &q);
        Some(q)
    }

    /// `p` with each atom that has one possible value replaced by it, also inside quotients.
    pub fn simplify(&mut self, atoms: &mut Atoms, p: &Poly) -> Poly {
        self.admit(atoms, p);
        if !atoms.spend(p.len()) {
            return p.clone();
        }
        let mut values = BTreeMap::new();
        for a in p.atoms() {
            let (lo, hi) = &self.bounds[&a];
            let mut value = if lo == hi { Poly::constant(lo.clone()) } else { Poly::atom(a) };
            if lo != hi
                && let Atom::Quotient { n, d, .. } = atoms.get(a).clone()
            {
                let (m, e) = (self.simplify(atoms, &n), self.simplify(atoms, &d));
                if (m != n || e != d)
                    && let Some(q) = self.quotient(atoms, &m, &e)
                {
                    value = q;
                }
            }
            values.insert(a, value);
        }
        if values.iter().all(|(a, v)| *v == Poly::atom(*a)) {
            return p.clone();
        }
        let term = |(m, c): (&Vec<AtomId>, &BigInt)| m.iter().fold(Poly::constant(c.clone()), |t, a| t.mul(&values[a]));
        let out = p.terms().map(term).fold(Poly::default(), |sum, t| sum.add(&t));
        self.admit(atoms, &out);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(n: usize) -> (Atoms, Facts, Vec<Poly>) {
        let (mut atoms, mut facts) = (Atoms::default(), Facts::default());
        let words: Vec<Poly> = (0..n).map(|i| Poly::atom(atoms.word(&format!("w{i}"), pow2(256) - 1))).collect();
        words.iter().for_each(|w| facts.admit(&atoms, w));
        (atoms, facts, words)
    }

    #[test]
    fn facts_combine_and_an_unsupported_claim_is_refused() {
        let (atoms, mut facts, w) = words(3);
        facts.assume(&atoms, &w[0].sub(&w[1]));
        facts.assume(&atoms, &w[1].sub(&w[2]).offset(-1));
        assert!(facts.proves(&atoms, &w[0].sub(&w[2]).offset(-1)));
        assert!(!facts.proves(&atoms, &w[0].sub(&w[2]).offset(-2)));
        assert!(!facts.proves(&atoms, &w[2].sub(&w[0])));
        // Without effort left, a claim that needs a search is not proved, and one that the bounds show still is.
        atoms.spend(FUEL);
        assert!(!facts.proves(&atoms, &w[0].sub(&w[2]).offset(-1)));
        assert!(facts.proves(&atoms, &w[0]));
    }

    #[test]
    fn what_was_assumed_is_proved_without_any_effort() {
        let (atoms, mut facts, w) = words(2);
        let p = w[0].sub(&w[1]);
        while atoms.spend(FUEL) {}
        facts.admit(&atoms, &p);
        assert!(!facts.proves(&atoms, &p));
        facts.assume(&atoms, &p);
        assert!(facts.proves(&atoms, &p));
    }

    #[test]
    fn a_bound_on_a_sum_bounds_each_summand() {
        let (atoms, mut facts, w) = words(2);
        facts.assume(&atoms, &Poly::constant(10).sub(&w[0]).sub(&w[1]));
        assert_eq!(facts.range(&w[0]).1, BigInt::from(10));
        assert!(facts.proves(&atoms, &Poly::constant(10).sub(&w[1])));
        assert!(!facts.proves(&atoms, &Poly::constant(9).sub(&w[1])));
    }

    #[test]
    fn a_word_comparison_decides_its_high_limb() {
        // s ≥ a with a borrow from the low limb means the high limbs differ by at least one.
        let (mut atoms, mut facts, w) = words(2);
        let k = Poly::constant(pow2(128));
        let [sh, ah] = [0, 1].map(|i| facts.quotient(&mut atoms, &w[i], &k).unwrap());
        let (sl, al) = (w[0].sub(&k.mul(&sh)), w[1].sub(&k.mul(&ah)));
        facts.assume(&atoms, &w[0].sub(&w[1]));
        assert!(facts.proves(&atoms, &sh.sub(&ah)));
        assert!(!facts.proves(&atoms, &sh.sub(&ah).offset(-1)));
        facts.assume(&atoms, &al.sub(&sl).offset(-1));
        assert!(facts.proves(&atoms, &sh.sub(&ah).offset(-1)));
        assert!(!facts.proves(&atoms, &sh.sub(&ah).offset(-2)));
    }

    #[test]
    fn quotients_need_a_positive_divisor_and_know_their_remainder() {
        let (mut atoms, mut facts, w) = words(3);
        assert_eq!(facts.quotient(&mut atoms, &w[0], &w[1]), None);
        facts.assume(&atoms, &w[1].offset(-1));
        let q = facts.quotient(&mut atoms, &w[0], &w[1]).unwrap();
        let r = w[0].sub(&w[1].mul(&q));
        assert!(facts.proves(&atoms, &r));
        assert!(facts.proves(&atoms, &w[1].sub(&r).offset(-1)));
        assert!(!facts.proves(&atoms, &w[1].sub(&r).offset(-2)));
        // A share of w0 by a fraction s / w1 with s ≤ w1 is at most w0; without s ≤ w1 it need not be.
        let share = w[0].mul(&w[2]);
        let loose = facts.quotient(&mut atoms, &share, &w[1]).unwrap();
        assert!(!facts.proves(&atoms, &w[0].sub(&loose)));
        let mut facts = facts.clone();
        facts.assume(&atoms, &w[1].sub(&w[2]));
        let bigger = facts.quotient(&mut atoms, &share.scale(&BigInt::from(2)), &w[1].scale(&BigInt::from(2))).unwrap();
        assert!(facts.proves(&atoms, &w[0].sub(&bigger)));
        assert!(!facts.proves(&atoms, &w[0].sub(&bigger).offset(-1)));
    }
}
