//! Writes polynomials and checks as Yul over EVM words.
//!
//! EVM addition, subtraction and multiplication compute modulo 2²⁵⁶, so an expression built from them gives a word's
//! exact value even if a partial result wraps. A comparison or a division has no such slack: its operands are
//! written only where they are proved to be words.

use num_bigint::{BigInt, Sign};

use super::facts::{Atom, Atoms, Facts, pow2};
use super::poly::{AtomId, Monomial, Poly};

/// The largest number of terms whose split between the sides of a comparison is searched.
const MAX_SPLIT: usize = 8;

/// `2²⁵⁶ − 1`, from which a word is subtracted by flipping its bits.
const ALL_ONES: &str = "115792089237316195423570985008687907853269984665640564039457584007913129639935";

/// A context for writing expressions.
pub struct Render<'a> {
    pub atoms: &'a Atoms,
    /// Yul variables that already hold a value.
    pub names: &'a [(Poly, String)],
}

impl Render<'_> {
    /// An expression for the word `p`. Assumes `computable(p)` and that `p` is a word.
    pub fn word(&self, p: &Poly) -> String {
        if let Some((_, name)) = self.names.iter().find(|(q, _)| q == p) {
            return name.clone();
        }
        let quotients = p.atoms().into_iter().filter_map(|a| match self.atoms.get(a) {
            Atom::Quotient { n, d, .. } => Some((a, n, d)),
            Atom::Word { .. } => None,
        });
        for (a, n, d) in quotients {
            if *p == n.sub(&d.mul(&Poly::atom(a))) {
                return match d.as_constant().filter(|d| power_of_two(d).is_some()) {
                    Some(d) => format!("and({}, {})", self.word(n), d - 1),
                    None => format!("mod({}, {})", self.word(n), self.word(d)),
                };
            }
        }
        let wrap = pow2(256);
        let side = |sign: Sign| {
            // A multiple of 2²⁵⁶ is no word to write and changes no word.
            let terms = p.terms().filter(|(_, c)| c.sign() == sign && *c % &wrap != BigInt::ZERO);
            terms.map(|(m, c)| self.product(m, c)).reduce(|a, b| format!("add({a}, {b})"))
        };
        match (side(Sign::Plus), side(Sign::Minus)) {
            (None, None) => "0".to_owned(),
            (Some(a), None) => a,
            (None, Some(b)) => format!("sub(0, {b})"),
            (Some(a), Some(b)) if a == ALL_ONES => format!("not({b})"),
            (Some(a), Some(b)) => format!("sub({a}, {b})"),
        }
    }

    /// The product of `|c|` and the atoms of `m`, modulo 2²⁵⁶.
    fn product(&self, m: &Monomial, c: &BigInt) -> String {
        let c = c.magnitude() % pow2(256).magnitude();
        let atoms = m.iter().map(|a| self.atom(*a));
        let factors = (c != 1u8.into() || m.is_empty()).then(|| c.to_string()).into_iter().chain(atoms);
        factors.reduce(|a, b| format!("mul({a}, {b})")).expect("a constant or an atom")
    }

    fn atom(&self, a: AtomId) -> String {
        match self.atoms.get(a) {
            Atom::Word { yul, .. } => yul.clone(),
            Atom::Quotient { n, d, .. } => {
                let whole = Poly::atom(a);
                if let Some((_, name)) = self.names.iter().find(|(q, _)| *q == whole) {
                    return name.clone();
                }
                match d.as_constant().as_ref().and_then(power_of_two) {
                    Some(k) => format!("shr({k}, {})", self.word(n)),
                    None => format!("div({}, {})", self.word(n), self.word(d)),
                }
            }
        }
    }

    /// Whether `facts` prove that each quotient in `p` divides a word by a positive word, as `DIV` needs.
    pub fn computable(&self, facts: &Facts, p: &Poly) -> bool {
        p.atoms().into_iter().all(|a| match self.atoms.get(a) {
            Atom::Word { .. } => true,
            Atom::Quotient { n, d, .. } => {
                [n, d].into_iter().all(|q| self.computable(facts, q) && facts.is_word(self.atoms, q))
                    && facts.proves(self.atoms, &d.offset(-1))
            }
        })
    }

    /// Conditions, one of which is nonzero exactly when some check fails, or `None` if one cannot be written.
    /// `facts` holds what is known before the first check. Each condition is exact where the checks before it pass,
    /// and if one of those fails its own condition already is nonzero, so all can be computed and combined at once.
    pub fn failures(&self, mut facts: Facts, checks: &[Poly]) -> Option<Vec<String>> {
        let mut out = vec![];
        let mut done: Vec<Poly> = vec![];
        for p in checks {
            if !done.contains(p) {
                let equal = checks.contains(&p.scale(&BigInt::from(-1)));
                self.failure(&mut facts, p, equal, &mut out)?;
                if equal {
                    done.push(p.scale(&BigInt::from(-1)));
                }
            }
        }
        Some(out)
    }

    /// Adds the condition for `p ≥ 0`, or for `p = 0` if `equal`.
    fn failure(&self, facts: &mut Facts, p: &Poly, equal: bool, out: &mut Vec<String>) -> Option<()> {
        if !self.atoms.spend(p.len()) {
            return None;
        }
        facts.admit(self.atoms, p);
        let split = self.computable(facts, p).then(|| self.split(facts, p)).flatten();
        let Some((a, b)) = split else {
            // Without one of its negative terms, the check is weaker, so it can go first and bound the others.
            let negative = p.terms().filter(|(m, c)| !m.is_empty() && c.sign() == Sign::Minus);
            let negative: Vec<Poly> = negative.map(|(m, c)| Poly::term(m.clone(), c.clone())).collect();
            if negative.len() < 2 {
                return None;
            }
            for term in negative {
                let bound = p.sub(&term);
                facts.admit(self.atoms, &bound);
                // A bound that is known already adds nothing, and asking for it again would never end.
                if facts.proves(self.atoms, &bound) {
                    continue;
                }
                let (mut weaker, mut conditions) = (facts.clone(), vec![]);
                let attempt = self.failure(&mut weaker, &bound, false, &mut conditions);
                if attempt.is_some() && self.failure(&mut weaker, p, equal, &mut conditions).is_some() {
                    *facts = weaker;
                    out.extend(conditions);
                    return Some(());
                }
            }
            return None;
        };
        out.push(match (a.as_constant(), b.as_constant()) {
            _ if equal => format!("xor({}, {})", self.word(&a), self.word(&b)),
            (Some(a), _) if a == BigInt::ZERO => self.word(&b),
            (Some(a), _) if power_of_two(&(&a + 1)).is_some_and(|k| k < 256) => {
                format!("shr({}, {})", power_of_two(&(a + 1)).expect("just checked"), self.word(&b))
            }
            (_, Some(b)) if b == BigInt::from(1) => format!("iszero({})", self.word(&a)),
            (Some(a), _) => format!("gt({}, {a})", self.word(&b)),
            _ => format!("lt({}, {})", self.word(&a), self.word(&b)),
        });
        facts.assume(self.atoms, p);
        Some(())
    }

    /// Words `a` and `b` with `p = a − b`, moving as few terms across the comparison as possible.
    fn split(&self, facts: &Facts, p: &Poly) -> Option<(Poly, Poly)> {
        let terms: Vec<Poly> =
            p.terms().filter(|(m, _)| !m.is_empty()).map(|(m, c)| Poly::term(m.clone(), c.clone())).collect();
        if terms.len() > MAX_SPLIT {
            return None;
        }
        let positive = |t: &Poly| t.terms().all(|(_, c)| c.sign() == Sign::Plus);
        let constant = Poly::constant(p.coefficient(&[]));
        let mut moves: Vec<u32> = (0..1 << terms.len()).collect();
        moves.sort_by_key(|m| m.count_ones());
        moves.into_iter().find_map(|moved| {
            let on_left = |i: usize, t: &Poly| positive(t) != (moved >> i & 1 == 1);
            let left = terms.iter().enumerate().filter(|(i, t)| on_left(*i, t));
            let left = left.fold(Poly::default(), |sum, (_, t)| sum.add(t));
            let left = if positive(&constant) { left.add(&constant) } else { left };
            let right = left.sub(p);
            let words = facts.is_word(self.atoms, &left) && facts.is_word(self.atoms, &right);
            words.then_some((left, right))
        })
    }
}

/// The `k` with `n = 2^k`, if there is one.
fn power_of_two(n: &BigInt) -> Option<u64> {
    let k = n.magnitude().bits().checked_sub(1)?;
    (n.sign() == Sign::Plus && *n == BigInt::from(1) << k).then_some(k)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `c ≥ a + 2b` cannot be written, since `2b` need not be a word. The bound `c ≥ a` can, but once it is known,
    /// asking for it again would use up the stack.
    #[test]
    fn a_check_that_cannot_be_written_is_given_up_at_once() {
        let (mut atoms, facts) = (Atoms::default(), Facts::default());
        let mut word = |name: &str| Poly::atom(atoms.word(name, pow2(256) - 1));
        let (a, b, c) = (word("a"), word("b"), word("c"));
        let check = c.sub(&a).sub(&b.scale(&BigInt::from(2)));
        assert_eq!(Render { atoms: &atoms, names: &[] }.failures(facts, &[check]), None);
        assert!(atoms.spend(1), "the search used up its effort");
    }
}
