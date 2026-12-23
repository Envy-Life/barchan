//! RFC 0032: the word arithmetic of the optimized profile.
//!
//! A proved item computes on `u128` limbs with a check before every strict operation. Its literal translation
//! (`codegen::body`) splits each word into limbs, checks what earlier checks already imply and packs the limbs again,
//! and solc's optimizer cannot see that this is word arithmetic. Here an item call in a contract plan is instead
//! run on polynomials over the integers (`item`), with facts about each value (`facts`), and what remains is written
//! as a few word operations after one combined check (`render`). An item or a step it does not follow keeps its
//! literal translation, so every plan that compiles in the default profile compiles in this one.
//!
//! # Why the result is equivalent
//!
//! Only a call of a proved item and the zero test of `divmod` change. Both are pure, so what must be preserved is the
//! set of inputs on which they revert and the words they return. Every revert is empty.
//!
//! 1. **Recombination.** `x mod k` is `x − k·⌊x / k⌋`, so expanding both and collecting terms never changes a value.
//!    A pair of limbs is the unique `(w mod 2¹²⁸, ⌊w / 2¹²⁸⌋)` of the word `w` it forms.
//! 2. **Implied checks.** A check is dropped only if `facts::Facts::proves` finds a combination of facts that shows it.
//!    The facts are the checks kept, the ranges of types, and the defining bounds `0 ≤ n − d·⌊n / d⌋ < d` where
//!    `d ≥ 1` is proved. A quotient's certificate `q·d + r = n` is therefore true by definition when `divmod`
//!    computed it, and is recomputed otherwise.
//! 3. **Branches.** Paths are joined only if one list of checks is proved equivalent to each path's own list and each
//!    returns the same words. So a borrow or carry between limbs becomes one word comparison. A check of high limbs
//!    is replaced by one of whole words only if each is proved from the other.
//! 4. **Order.** A combined check stays at its step: it runs after the storage reads, calls and writes before the step
//!    and before those after it. Within it, a condition is exact if the ones before it pass.
//! 5. **Words.** The value written is exact modulo 2²⁵⁶ and proved to be a word. The operands of a comparison or a
//!    division are proved to be words, since `LT` and `DIV` do not commute with wrapping.
//!
//! The search for a proof is bounded (`facts::FUEL`), which costs gas at worst: what is not proved is still checked.
//! `tests/optimize.rs` runs both lowerings on the same calls and shows that wrong rewrites are caught.
//!
//! No step looks at a name. The proofs of the default bytes do not cover this output, which needs its own.

mod facts;
mod item;
mod poly;
mod render;

use std::collections::HashMap;

use num_bigint::BigInt;

use crate::codegen::abi::AbiType;
use crate::codegen::yul::REVERT;
use crate::mir::ir::{Function, IntTy};
use facts::{Atoms, Facts, pow2};
use item::Int;
use poly::Poly;
use render::Render;

/// What the optimizer knows at one point of an endpoint or a constructor.
#[derive(Default)]
pub struct Optimizer {
    atoms: Atoms,
    known: Known,
    /// The polynomial of each Yul expression that names a word.
    words: HashMap<String, Poly>,
}

/// The part of the knowledge that ends with an arm of a branch.
#[derive(Clone, Default)]
pub struct Known {
    facts: Facts,
    names: Vec<(Poly, String)>,
}

/// A relation that a plan's condition establishes between two words.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Relation {
    Equal,
    Different,
}

impl Optimizer {
    /// What is known now, to restore after an arm with `restore`.
    pub fn known(&self) -> Known {
        self.known.clone()
    }

    pub fn restore(&mut self, known: Known) {
        self.known = known;
    }

    /// The value of the Yul expression `yul`, a canonical word of type `ty`. An expression not met before is a new
    /// unknown, so its value must not change while the body runs.
    fn poly(&mut self, yul: &str, ty: AbiType) -> Poly {
        let value = self.words.entry(yul.to_owned()).or_insert_with(|| match yul.parse::<BigInt>() {
            Ok(constant) => Poly::constant(constant),
            Err(_) => Poly::atom(self.atoms.word(yul, max(ty))),
        });
        self.known.facts.admit(&self.atoms, value);
        value.clone()
    }

    /// Records that a condition on two words of type `ty` holds.
    pub fn assume(&mut self, a: &str, relation: Relation, b: &str, ty: AbiType) {
        let (a, b) = (self.poly(a, ty), self.poly(b, ty));
        let known = &mut self.known.facts;
        for d in [a.sub(&b), b.sub(&a)] {
            match relation {
                Relation::Equal => known.assume(&self.atoms, &d),
                // Unequal words that are known to be ordered differ by at least one.
                Relation::Different if known.proves(&self.atoms, &d) => known.assume(&self.atoms, &d.offset(-1)),
                Relation::Different => {}
            }
        }
    }

    /// The Yul for a call of `f` with these words, naming its result words `names`: one check, then one variable per
    /// result. `None` if the call must keep its literal translation, and then nothing is recorded.
    pub fn call(
        &mut self,
        f: &Function,
        functions: &[Function],
        args: &[(String, AbiType)],
        results: &[AbiType],
        names: &[String],
    ) -> Option<Vec<String>> {
        if results.iter().any(|t| *t != AbiType::Uint256) {
            return None;
        }
        self.atoms.refuel();
        let mut limbs = vec![];
        for (yul, ty) in args {
            let p = self.poly(yul, *ty);
            let p = self.known.facts.simplify(&mut self.atoms, &p);
            if *ty == AbiType::Uint256 {
                let (k, m): (BigInt, BigInt) = (pow2(128), pow2(128) - 1);
                let high = self.known.facts.quotient(&mut self.atoms, &p, &Poly::constant(k.clone()))?;
                limbs.push(Int::typed(p.plus(&high, &-k), m.clone()));
                limbs.push(Int::typed(high, m));
            } else {
                limbs.push(Int::typed(p, max(*ty)));
            }
        }
        let summary = item::summarize(f, functions, &mut self.atoms, &self.known.facts, limbs)?;
        let words: Vec<Poly> = summary.results.chunks(2).map(item::word).collect();
        let render = Render { atoms: &self.atoms, names: &self.known.names };
        let fewest = item::independent(&self.atoms, &self.known.facts, summary.checks.clone());
        // Dropping a check can take away the bound that lets another be written.
        let failures = [&fewest, &summary.checks]
            .into_iter()
            .find_map(|checks| render.failures(self.known.facts.clone(), checks))?;
        if !words.iter().all(|w| render.computable(&summary.facts, w) && summary.facts.is_word(&self.atoms, w)) {
            return None;
        }
        let failure = failures.into_iter().reduce(|a, b| format!("or({a}, {b})"));
        let mut lines: Vec<String> = failure.map(|c| format!("if {c} {REVERT}")).into_iter().collect();
        lines.extend(names.iter().zip(&words).map(|(name, w)| format!("let {name} := {}", render.word(w))));
        // Values inside the item do not matter any more, so only its checks and results are kept.
        for p in &summary.checks {
            self.known.facts.assume(&self.atoms, p);
        }
        for w in &words {
            self.known.facts.assume(&self.atoms, w);
            self.known.facts.assume(&self.atoms, &Poly::constant(pow2(256) - 1).sub(w));
        }
        for (name, w) in names.iter().zip(words) {
            self.bind(name, w);
        }
        Some(lines)
    }

    /// Whether the divisor `b` is proved positive. Afterwards the quotient and remainder of `a` by `b`, which the
    /// caller names `names`, are known as such; the caller tests an unproved divisor before it divides.
    pub fn divide(&mut self, a: &str, b: &str, names: &[String; 2]) -> bool {
        self.atoms.refuel();
        let [n, d] = [a, b].map(|yul| {
            let p = self.poly(yul, AbiType::Uint256);
            self.known.facts.simplify(&mut self.atoms, &p)
        });
        let positive = self.known.facts.proves(&self.atoms, &d.offset(-1));
        if !positive {
            self.known.facts.assume(&self.atoms, &d.offset(-1));
        }
        if let Some(q) = self.known.facts.quotient(&mut self.atoms, &n, &d) {
            let r = n.sub(&d.mul(&q));
            self.bind(&names[0], q);
            self.bind(&names[1], r);
        }
        positive
    }

    /// Records that the new Yul variable `name` holds `value`. Later expressions use the name, unless the value
    /// already has one.
    fn bind(&mut self, name: &str, value: Poly) {
        self.known.facts.admit(&self.atoms, &value);
        self.words.insert(name.to_owned(), value.clone());
        let named = value.as_constant().is_some() || self.atoms.is_word(&value);
        if !named && self.known.names.iter().all(|(p, _)| *p != value) {
            self.known.names.push((value, name.to_owned()));
        }
    }
}

/// The largest canonical word of a type.
fn max(ty: AbiType) -> BigInt {
    match ty {
        AbiType::Uint256 => pow2(256) - 1,
        AbiType::Address => pow2(160) - 1,
        AbiType::Bool => 1.into(),
        AbiType::Int(IntTy { bits, .. }) => pow2(bits.into()) - 1,
    }
}
