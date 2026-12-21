//! RFC 0010: the independent model of a word-profile example, over arbitrary-precision naturals.
//!
//! It never reads MIR, a plan or an artifact, and it shares no arithmetic or strategy with the limb code: it
//! works on whole words and checks each result against `2²⁵⁶ − 1` once. It borrows only the plan's `AbiType`
//! names, so that its argument types compare with an endpoint's. An argument above its type's maximum, such as
//! a `uint64` of 2⁶⁴, is not a valid encoding, so the endpoint must revert on it; that bound is computed here.

use num_bigint::BigUint;

use crate::codegen::abi::AbiType;
use crate::mir::ir::IntTy;
use crate::oracle::pool_math;

/// What an `ORACLE` line expects of a word endpoint.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Words {
    /// `(s, d, a) ↦ (s − a, d + a)`, defined when `a ≤ s` and `d + a ≤ M`.
    Transfer,
    /// `Transfer` with its two results exchanged: `(d + a, s − a)`.
    TransferSwapped,
    /// `(s, a) ↦ a ≤ s`, as a `bool` word.
    Covers,
    /// `(x, a) ↦ x − a`, defined when `a ≤ x` (RFC 0007's allowance spend and self-transfer check).
    Spend,
    /// `(a, b) ↦ a × b`, defined when `a × b ≤ M` (RFC 0017).
    Mul,
    /// `(a, d) ↦ ⌊a / d⌋` for a `uint64` divisor, defined when `d ≠ 0` (RFC 0017).
    Div,
    /// `(k, a, b, d) ↦ a × b` when `k = 0`, `⌊a / d⌋` when `k = 1`, else `a`, with `k` and `d` of type `uint64`:
    /// only the selected operation may fail (RFC 0017).
    Select,
    /// `Select` with the first two cases exchanged: `⌊a / d⌋` when `k = 0`, `a × b` when `k = 1`.
    SelectSwapped,
    /// `(a, b) ↦ (⌊a / b⌋, a mod b)` for a `uint256` divisor, defined when `b ≠ 0` (RFC 0018).
    DivMod,
    /// `DivMod` with its two results exchanged: `(a mod b, ⌊a / b⌋)`.
    DivModSwapped,
    /// RFC 0018's swap terms, `(x, y, d) ↦ (997·d·y, 1000·x + 997·d)` (`pool_math::quote`).
    PoolQuote,
    /// RFC 0018's swap with its certificate, `(x, y, d, minOut, q, r) ↦ (out, x + d, y − out)`.
    PoolSwap,
    /// `PoolSwap` without the fee, `out = ⌊d·y / (x + d)⌋`: a mutant that the swap's vectors must reject.
    PoolSwapFeeless,
    /// RFC 0018's first deposit, `(a, b) ↦ a`.
    PoolSeed,
    /// The terms of an added share's cost, `(S, s, r) ↦ (s·r + S − 1, S)`.
    PoolJoinTerms,
    /// Adding liquidity with certificates, `pool_math::join`.
    PoolJoin,
    /// The terms of a burned share's payout, `(S, s, r) ↦ (s·r, S)`.
    PoolExitTerms,
    /// Removing liquidity with certificates, `pool_math::exit`.
    PoolExit,
}

impl Words {
    pub fn parse(keyword: &str) -> Option<Words> {
        Some(match keyword {
            "transfer" => Words::Transfer,
            "transfer_swapped" => Words::TransferSwapped,
            "covers" => Words::Covers,
            "spend" => Words::Spend,
            "mul" => Words::Mul,
            "div" => Words::Div,
            "select" => Words::Select,
            "select_swapped" => Words::SelectSwapped,
            "divmod" => Words::DivMod,
            "divmod_swapped" => Words::DivModSwapped,
            "pool_quote" => Words::PoolQuote,
            "pool_swap" => Words::PoolSwap,
            "pool_swap_feeless" => Words::PoolSwapFeeless,
            "pool_seed" => Words::PoolSeed,
            "pool_join_terms" => Words::PoolJoinTerms,
            "pool_join" => Words::PoolJoin,
            "pool_exit_terms" => Words::PoolExitTerms,
            "pool_exit" => Words::PoolExit,
            _ => return None,
        })
    }

    /// The ABI types of the arguments, in order.
    pub fn inputs(self) -> &'static [AbiType] {
        const DIVISOR: AbiType = AbiType::Int(IntTy::U64);
        match self {
            Words::Transfer | Words::TransferSwapped => &[AbiType::Uint256; 3],
            Words::Covers | Words::Spend | Words::Mul | Words::DivMod | Words::DivModSwapped | Words::PoolSeed => {
                &[AbiType::Uint256; 2]
            }
            Words::PoolQuote | Words::PoolJoinTerms | Words::PoolExitTerms => &[AbiType::Uint256; 3],
            Words::PoolSwap | Words::PoolSwapFeeless => &[AbiType::Uint256; 6],
            Words::PoolJoin | Words::PoolExit => &[AbiType::Uint256; 11],
            Words::Div => &[AbiType::Uint256, DIVISOR],
            Words::Select | Words::SelectSwapped => &[DIVISOR, AbiType::Uint256, AbiType::Uint256, DIVISOR],
        }
    }

    /// Whether some input is outside the endpoint's domain, so a vector set must reach a revert.
    pub fn partial(self) -> bool {
        !matches!(self, Words::Covers)
    }

    /// The returned words, or `None` where the endpoint must revert.
    pub fn eval(self, args: &[BigUint]) -> Option<Vec<BigUint>> {
        let max = (BigUint::from(1u8) << 256u32) - 1u8;
        let fits = |v: &BigUint, ty: &AbiType| match ty {
            AbiType::Int(IntTy::U64) => v.bits() <= 64,
            AbiType::Uint256 => *v <= max,
            other => unreachable!("word models take uint256 and uint64 arguments, not {other:?}"),
        };
        if args.iter().zip(self.inputs()).any(|(v, ty)| !fits(v, ty)) {
            return None;
        }
        let product = |a: &BigUint, b: &BigUint| Some(a * b).filter(|p| *p <= max);
        let quotient = |a: &BigUint, d: &BigUint| (*d != BigUint::from(0u8)).then(|| a / d);
        match (self, args) {
            (Words::Transfer | Words::TransferSwapped, [s, d, a]) => {
                if a > s {
                    return None;
                }
                let credited = d + a;
                if credited > max {
                    return None;
                }
                let debited = s - a;
                Some(if self == Words::Transfer { vec![debited, credited] } else { vec![credited, debited] })
            }
            (Words::Covers, [s, a]) => Some(vec![BigUint::from(u8::from(a <= s))]),
            (Words::Spend, [x, a]) => (a <= x).then(|| vec![x - a]),
            (Words::Mul, [a, b]) => product(a, b).map(|p| vec![p]),
            (Words::Div, [a, d]) => quotient(a, d).map(|q| vec![q]),
            (Words::Select | Words::SelectSwapped, [k, a, b, d]) => {
                let (first, second) = (BigUint::from(0u8), BigUint::from(1u8));
                let (mul_on, div_on) = if self == Words::Select { (first, second) } else { (second, first) };
                if *k == mul_on {
                    product(a, b).map(|p| vec![p])
                } else if *k == div_on {
                    quotient(a, d).map(|q| vec![q])
                } else {
                    Some(vec![a.clone()])
                }
            }
            (Words::DivMod | Words::DivModSwapped, [a, b]) => {
                let q = quotient(a, b)?;
                let r = a % b;
                Some(if self == Words::DivMod { vec![q, r] } else { vec![r, q] })
            }
            (Words::PoolQuote, [x, y, d]) => pool_math::quote(x, y, d).map(|(num, den)| vec![num, den]),
            (Words::PoolSwap | Words::PoolSwapFeeless, _) => {
                pool_math::swap(args.try_into().expect("six words"), self == Words::PoolSwap)
            }
            (Words::PoolSeed, [a, b]) => pool_math::seed(a, b),
            (Words::PoolJoinTerms, [total, s, r]) => pool_math::join_terms(total, s, r),
            (Words::PoolJoin, _) => pool_math::join(args.try_into().expect("eleven words")),
            (Words::PoolExitTerms, [total, s, r]) => pool_math::exit_terms(total, s, r),
            (Words::PoolExit, _) => pool_math::exit(args.try_into().expect("eleven words")),
            _ => unreachable!("expand gives one word per input"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(s: &str) -> BigUint {
        s.parse().unwrap()
    }

    #[test]
    fn transfer_matches_the_rfc_table() {
        let m = n("115792089237316195423570985008687907853269984665640564039457584007913129639935");
        let w = n("340282366920938463463374607431768211456");
        let t = |s: &BigUint, d: &BigUint, a: &BigUint| Words::Transfer.eval(&[s.clone(), d.clone(), a.clone()]);
        assert_eq!(t(&n("7"), &n("3"), &n("2")), Some(vec![n("5"), n("5")]));
        assert_eq!(t(&w, &n("0"), &n("1")), Some(vec![&w - 1u8, n("1")]));
        assert_eq!(t(&m, &n("0"), &m), Some(vec![n("0"), m.clone()]));
        assert_eq!(t(&n("0"), &n("1"), &n("1")), None);
        assert_eq!(t(&n("1"), &m, &n("1")), None);
        assert_eq!(t(&n("7"), &n("3"), &n("8")), None);
        let swapped = Words::TransferSwapped.eval(&[n("7"), n("3"), n("2")]);
        assert_eq!(swapped, Some(vec![n("5"), n("5")]));
        assert_eq!(Words::TransferSwapped.eval(&[w.clone(), n("0"), n("1")]), Some(vec![n("1"), &w - 1u8]));
        assert_eq!(Words::Covers.eval(&[n("1"), n("2")]), Some(vec![n("0")]));
        assert_eq!(Words::Covers.eval(&[m.clone(), m.clone()]), Some(vec![n("1")]));
        assert_eq!(Words::Spend.eval(&[n("7"), n("2")]), Some(vec![n("5")]));
        assert_eq!(Words::Spend.eval(&[w.clone(), n("1")]), Some(vec![&w - 1u8]));
        assert_eq!(Words::Spend.eval(&[m.clone(), m]), Some(vec![n("0")]));
        assert_eq!(Words::Spend.eval(&[n("2"), n("3")]), None);
    }

    /// RFC 0017's rows: `M × 1` is `M`, `M × 2` reverts, `7 / 2` is 3, division by zero reverts, and neither
    /// failure matters in an unselected case.
    #[test]
    fn arithmetic_matches_the_rfc_rows() {
        let m = n("115792089237316195423570985008687907853269984665640564039457584007913129639935");
        let two64 = n("18446744073709551616");
        assert_eq!(Words::Mul.eval(&[m.clone(), n("1")]), Some(vec![m.clone()]));
        assert_eq!(Words::Mul.eval(&[m.clone(), n("2")]), None);
        assert_eq!(Words::Mul.eval(&[n("0"), m.clone()]), Some(vec![n("0")]));
        assert_eq!(Words::Div.eval(&[n("7"), n("2")]), Some(vec![n("3")]));
        assert_eq!(Words::Div.eval(&[n("7"), n("0")]), None);
        assert_eq!(Words::Div.eval(&[m.clone(), &two64 - 1u8]), Some(vec![&m / (&two64 - 1u8)]));
        assert_eq!(Words::Div.eval(&[n("7"), two64.clone()]), None, "not a uint64");
        let select = |k: &str, a: &BigUint, b: &str, d: &str| Words::Select.eval(&[n(k), a.clone(), n(b), n(d)]);
        assert_eq!(select("1", &m, "2", "2"), Some(vec![&m / 2u8]), "M × 2 is not selected");
        assert_eq!(select("0", &m, "1", "0"), Some(vec![m.clone()]), "division by zero is not selected");
        assert_eq!(select("2", &m, "2", "0"), Some(vec![m.clone()]), "neither is selected");
        assert_eq!(select("0", &m, "2", "1"), None);
        assert_eq!(select("1", &n("7"), "1", "0"), None);
        let swapped = Words::SelectSwapped.eval(&[n("0"), n("7"), n("3"), n("2")]);
        assert_eq!(swapped, Some(vec![n("3")]));
        assert_eq!(Words::SelectSwapped.eval(&[n("1"), n("7"), n("3"), n("2")]), Some(vec![n("21")]));
    }

    /// RFC 0018's row: `M / 2²⁵⁵` has quotient 1 and remainder `2²⁵⁵ − 1`, and a zero divisor reverts.
    #[test]
    fn divmod_matches_the_rfc_row() {
        let m = n("115792089237316195423570985008687907853269984665640564039457584007913129639935");
        let half = n("57896044618658097711785492504343953926634992332820282019728792003956564819968");
        assert_eq!(Words::DivMod.eval(&[m.clone(), half.clone()]), Some(vec![n("1"), &half - 1u8]));
        assert_eq!(Words::DivModSwapped.eval(&[m.clone(), half.clone()]), Some(vec![&half - 1u8, n("1")]));
        assert_eq!(Words::DivMod.eval(&[n("7"), n("0")]), None);
        assert_eq!(Words::DivMod.eval(&[n("7"), m.clone()]), Some(vec![n("0"), n("7")]));
        assert_eq!(Words::DivMod.eval(&[m.clone(), m.clone()]), Some(vec![n("1"), n("0")]));
        assert_eq!(Words::DivMod.eval(&[m.clone() + 1u8, n("1")]), None, "not a word");
    }
}
