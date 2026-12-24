//! Polynomials over the integers, the normal form in which the optimizer compares values.
//!
//! A value is a sum of monomials with integer coefficients. The variables are atoms (`facts::Atom`): words the
//! contract receives and quotients. Two values with the same polynomial are equal for every input, which is how
//! `lo + 2¹²⁸·hi` becomes the word it came from.

use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;

/// An index into `facts::Atoms`.
pub type AtomId = u32;

/// The atoms multiplied in one term, sorted, with repeats. The empty product is 1.
pub type Monomial = Vec<AtomId>;

/// A polynomial with integer coefficients. No stored coefficient is zero, so equality is identity of normal forms.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Default)]
pub struct Poly(BTreeMap<Monomial, BigInt>);

impl Poly {
    pub fn constant(c: impl Into<BigInt>) -> Poly {
        Poly::term(vec![], c.into())
    }

    pub fn atom(id: AtomId) -> Poly {
        Poly::term(vec![id], BigInt::from(1))
    }

    /// `c` times the product `monomial`, which must be sorted.
    pub fn term(monomial: Monomial, c: BigInt) -> Poly {
        let mut p = Poly::default();
        p.accumulate(monomial, c);
        p
    }

    fn accumulate(&mut self, monomial: Monomial, c: BigInt) {
        let entry = self.0.entry(monomial).or_default();
        *entry += c;
        if *entry == BigInt::ZERO {
            self.0.retain(|_, c| *c != BigInt::ZERO);
        }
    }

    pub fn add(&self, other: &Poly) -> Poly {
        self.plus(other, &BigInt::from(1))
    }

    pub fn sub(&self, other: &Poly) -> Poly {
        self.plus(other, &BigInt::from(-1))
    }

    /// `self + c·other`.
    pub fn plus(&self, other: &Poly, c: &BigInt) -> Poly {
        let mut out = self.clone();
        for (m, k) in &other.0 {
            out.accumulate(m.clone(), k * c);
        }
        out
    }

    pub fn scale(&self, c: &BigInt) -> Poly {
        Poly::default().plus(self, c)
    }

    /// `self + c`.
    pub fn offset(&self, c: impl Into<BigInt>) -> Poly {
        self.add(&Poly::constant(c))
    }

    pub fn mul(&self, other: &Poly) -> Poly {
        let mut out = Poly::default();
        for (a, x) in &self.0 {
            for (b, y) in &other.0 {
                let mut m = [a.as_slice(), b].concat();
                m.sort_unstable();
                out.accumulate(m, x * y);
            }
        }
        out
    }

    /// The terms, the constant first if there is one.
    pub fn terms(&self) -> impl Iterator<Item = (&Monomial, &BigInt)> {
        self.0.iter()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn coefficient(&self, monomial: &[AtomId]) -> BigInt {
        self.0.get(monomial).cloned().unwrap_or_default()
    }

    /// The value, if it has no atoms.
    pub fn as_constant(&self) -> Option<BigInt> {
        match self.0.iter().next() {
            None => Some(BigInt::ZERO),
            Some((m, c)) if m.is_empty() && self.0.len() == 1 => Some(c.clone()),
            Some(_) => None,
        }
    }

    pub fn atoms(&self) -> BTreeSet<AtomId> {
        self.0.keys().flatten().copied().collect()
    }

    /// The cofactor `q` with `self = q·atom`, if the atom divides every term.
    pub fn cofactor(&self, atom: AtomId) -> Option<Poly> {
        let mut out = Poly::default();
        for (m, c) in &self.0 {
            let mut m = m.clone();
            m.remove(m.iter().position(|a| *a == atom)?);
            out.accumulate(m, c.clone());
        }
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn limb_products_recombine_into_the_word_product() {
        // a = al + 2^64·ah and b likewise, with al written as a − 2^64·ah as the optimizer does.
        let [a, ah, b, bh] = [0, 1, 2, 3].map(Poly::atom);
        let k = BigInt::from(1u128 << 64);
        let (al, bl) = (a.plus(&ah, &-k.clone()), b.plus(&bh, &-k.clone()));
        let cross = al.mul(&bh).add(&ah.mul(&bl));
        let product = al.mul(&bl).plus(&cross, &k).plus(&ah.mul(&bh), &(&k * &k));
        assert_eq!(product, a.mul(&b));
        assert_eq!(product.sub(&a.mul(&b)).as_constant(), Some(BigInt::ZERO));
    }

    #[test]
    fn a_cofactor_needs_the_atom_in_every_term() {
        let [a, b] = [0, 1].map(Poly::atom);
        let p = a.mul(&b).scale(&BigInt::from(997)).add(&a.mul(&a));
        assert_eq!(p.cofactor(0), Some(b.scale(&BigInt::from(997)).add(&a)));
        assert_eq!(p.cofactor(1), None);
        assert_eq!(p.offset(1).cofactor(0), None);
    }
}
