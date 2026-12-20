//! RFC 0010: the independent model of a word-profile example, over arbitrary-precision naturals.
//!
//! It never reads MIR, a plan or an artifact, and it shares no code or strategy with the limb arithmetic: it
//! works on whole words and checks each result against `2²⁵⁶ − 1` once.

use num_bigint::BigUint;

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
}

impl Words {
    pub fn parse(keyword: &str) -> Option<Words> {
        Some(match keyword {
            "transfer" => Words::Transfer,
            "transfer_swapped" => Words::TransferSwapped,
            "covers" => Words::Covers,
            "spend" => Words::Spend,
            _ => return None,
        })
    }

    /// The number of argument words.
    pub fn arity(self) -> usize {
        match self {
            Words::Transfer | Words::TransferSwapped => 3,
            Words::Covers | Words::Spend => 2,
        }
    }

    /// Whether some input is outside the endpoint's domain, so a vector set must reach a revert.
    pub fn partial(self) -> bool {
        !matches!(self, Words::Covers)
    }

    /// The returned words, or `None` where the endpoint must revert.
    pub fn eval(self, args: &[BigUint]) -> Option<Vec<BigUint>> {
        let max = (BigUint::from(1u8) << 256u32) - 1u8;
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
            _ => unreachable!("checked against arity"),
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
}
