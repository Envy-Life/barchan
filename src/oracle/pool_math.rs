//! RFC 0018: the independent model of the pool's arithmetic endpoints, over arbitrary-precision naturals.
//!
//! It states the pool's rules as RFC 0018 writes them, on whole amounts: a cap of `2¹¹² − 1` on every amount,
//! the swap quote `⌊997·d·y / (1000·x + 997·d)⌋`, and liquidity costs and payouts rounded up and down. A
//! certificate argument `(q, r)` stands for what the `divmod` builtin computes, so the model accepts exactly
//! the quotient and remainder that it computes itself. It never reads MIR, a plan or an artifact, and shares no
//! arithmetic with the items: it works on whole words, not limbs, and never forms a digit or a limb.

use std::sync::LazyLock;

use num_bigint::BigUint;

/// The largest amount, reserve or share total: `2¹¹² − 1`.
pub static CAP: LazyLock<BigUint> = LazyLock::new(|| (BigUint::from(1u8) << 112u32) - 1u8);

/// The quotient and remainder of `num / den` that a certificate must name, `den > 0`.
fn divmod(num: &BigUint, den: &BigUint) -> (BigUint, BigUint) {
    (num / den, num % den)
}

/// `(x, y, d) ↦ (997·d·y, 1000·x + 997·d)`: the swap's numerator and denominator, defined for positive
/// reserves `x` and `y` and a positive input `d` with `x + d` and `y` at most the cap.
pub fn quote(x: &BigUint, y: &BigUint, d: &BigUint) -> Option<(BigUint, BigUint)> {
    let ok = *x > BigUint::ZERO && *y > BigUint::ZERO && *d > BigUint::ZERO && x + d <= *CAP && *y <= *CAP;
    ok.then(|| (BigUint::from(997u16) * d * y, BigUint::from(1000u16) * x + BigUint::from(997u16) * d))
}

/// `(x, y, d, minOut, q, r) ↦ (out, x + d, y − out)` with `out` the quote, defined where `quote` is, `(q, r)`
/// is the quote's quotient and remainder, `out > 0` and `out ≥ minOut`. With `fee` false the quote is the
/// fee-less `⌊d·y / (x + d)⌋`: a mutant that the vectors must tell apart.
pub fn swap(args: &[BigUint; 6], fee: bool) -> Option<Vec<BigUint>> {
    let [x, y, d, min_out, q, r] = args;
    let (num, den) = quote(x, y, d)?;
    let (num, den) = if fee { (num, den) } else { (d * y, x + d) };
    let (out, rem) = divmod(&num, &den);
    let ok = (q, r) == (&out, &rem) && out > BigUint::ZERO && out >= *min_out;
    ok.then(|| vec![out.clone(), x + d, y - &out])
}

/// `(a, b) ↦ a`: the shares the first deposit mints, defined for positive amounts at most the cap.
pub fn seed(a: &BigUint, b: &BigUint) -> Option<Vec<BigUint>> {
    let ok = *a > BigUint::ZERO && *a <= *CAP && *b > BigUint::ZERO && *b <= *CAP;
    ok.then(|| vec![a.clone()])
}

/// `(S, s, r) ↦ (s·r + S − 1, S)`: the terms of `⌈s·r / S⌉`, defined for positive `S` and `s` with `S + s`
/// and `r` at most the cap.
pub fn join_terms(total: &BigUint, s: &BigUint, r: &BigUint) -> Option<Vec<BigUint>> {
    let ok = *total > BigUint::ZERO && *s > BigUint::ZERO && total + s <= *CAP && *r <= *CAP;
    ok.then(|| vec![s * r + total - 1u8, total.clone()])
}

/// `(S, s, r) ↦ (s·r, S)`: the terms of `⌊s·r / S⌋`, defined for `0 < s ≤ S` with `S` and `r` at most the cap.
pub fn exit_terms(total: &BigUint, s: &BigUint, r: &BigUint) -> Option<Vec<BigUint>> {
    let ok = *s > BigUint::ZERO && s <= total && *total <= *CAP && *r <= *CAP;
    ok.then(|| vec![s * r, total.clone()])
}

/// Adding `s` shares to `S` costs `⌈s·r / S⌉` of a reserve `r`: the cost and its certificate `(q, rem)` for the
/// numerator `s·r + S − 1`. The ceiling is taken from the floor and a nonzero remainder.
fn cost(total: &BigUint, s: &BigUint, r: &BigUint) -> (BigUint, BigUint) {
    let (floor, rem) = divmod(&(s * r), total);
    let c = if rem == BigUint::ZERO { floor } else { floor + 1u8 };
    let certificate_rem = s * r + total - 1u8 - &c * total;
    (c, certificate_rem)
}

/// `(S, o, s, rx, ry, maxX, maxY, qx, ex, qy, ey) ↦ (cx, cy, rx + cx, ry + cy, S + s, o + s)`: a provider that
/// owns `o` of `S` shares adds `s`, paying `c = ⌈s·r / S⌉` of each reserve. Defined for `S > 0`, `s > 0`,
/// `o ≤ S`, `S + s` and each `r + c` at most the cap, each cost at most its maximum, and certificates that
/// name each cost with its remainder.
pub fn join(args: &[BigUint; 11]) -> Option<Vec<BigUint>> {
    let [total, owned, s, rx, ry, max_x, max_y, qx, ex, qy, ey] = args;
    join_terms(total, s, rx)?;
    join_terms(total, s, ry)?;
    if owned > total {
        return None;
    }
    let (cx, rem_x) = cost(total, s, rx);
    let (cy, rem_y) = cost(total, s, ry);
    let ok = (qx, ex) == (&cx, &rem_x)
        && (qy, ey) == (&cy, &rem_y)
        && cx <= *max_x
        && cy <= *max_y
        && rx + &cx <= *CAP
        && ry + &cy <= *CAP;
    ok.then(|| vec![cx.clone(), cy.clone(), rx + &cx, ry + &cy, total + s, owned + s])
}

/// `(S, o, s, rx, ry, minX, minY, qx, ex, qy, ey) ↦ (px, py, rx − px, ry − py, S − s, o − s)`: a provider that
/// owns `o` of `S` shares burns `s`, receiving `p = ⌊s·r / S⌋` of each reserve. Defined for `0 < s ≤ o ≤ S`
/// with `S` and each reserve at most the cap, positive payouts at least their minima, and certificates that
/// name each payout with its remainder.
pub fn exit(args: &[BigUint; 11]) -> Option<Vec<BigUint>> {
    let [total, owned, s, rx, ry, min_x, min_y, qx, ex, qy, ey] = args;
    exit_terms(total, s, rx)?;
    exit_terms(total, s, ry)?;
    if s > owned || owned > total {
        return None;
    }
    let (px, rem_x) = divmod(&(s * rx), total);
    let (py, rem_y) = divmod(&(s * ry), total);
    let ok = (qx, ex) == (&px, &rem_x)
        && (qy, ey) == (&py, &rem_y)
        && px > BigUint::ZERO
        && py > BigUint::ZERO
        && px >= *min_x
        && py >= *min_y;
    ok.then(|| vec![px.clone(), py.clone(), rx - &px, ry - &py, total - s, owned - s])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(v: u128) -> BigUint {
        BigUint::from(v)
    }

    fn ns<const N: usize>(vs: [u128; N]) -> [BigUint; N] {
        vs.map(n)
    }

    /// The swap's certificate for `(x, y, d)`, by the definition.
    fn certificate(x: u128, y: u128, d: u128) -> (u128, u128) {
        let (num, den) = (997 * d * y, 1000 * x + 997 * d);
        (num / den, num % den)
    }

    /// RFC 0018's acceptance rows: 100 X pays 906 Y and the product rises to 10,003,400; a minimum of 907, a
    /// fee-less payout of 909 and wrong certificates revert; 100 Y pays 9 X and 1 Y pays nothing.
    #[test]
    fn swaps_match_the_rfc_rows() {
        let (q, r) = certificate(1000, 10000, 100);
        assert_eq!((q, r), (906, 671_800));
        let s = |args: [u128; 6]| swap(&ns(args), true);
        assert_eq!(s([1000, 10000, 100, 906, q, r]), Some(vec![n(906), n(1100), n(9094)]));
        assert_eq!(1100 * 9094, 10_003_400);
        assert_eq!(s([1000, 10000, 100, 907, q, r]), None, "minOut above the output");
        assert_eq!(s([1000, 10000, 100, 0, q + 1, r]), None, "quotient one too high");
        assert_eq!(s([1000, 10000, 100, 0, q - 1, r + 1_099_700]), None, "remainder not below the denominator");
        assert_eq!(s([1000, 10000, 100, 0, 909, 100]), None, "the fee-less payout");
        let feeless = swap(&ns([1000, 10000, 100, 0, 909, 100]), false);
        assert_eq!(feeless, Some(vec![n(909), n(1100), n(9091)]), "the mutant pays 909 on its own certificate");
        let (q, r) = certificate(10000, 1000, 100);
        assert_eq!(s([10000, 1000, 100, 0, q, r]), Some(vec![n(9), n(10100), n(991)]));
        let (q, r) = certificate(10000, 1000, 1);
        assert_eq!(q, 0);
        assert_eq!(s([10000, 1000, 1, 0, q, r]), None, "the output rounds to zero");
    }

    /// Reserves of 2⁸⁰ X and 1,997 Y: 2⁸⁰ X pays 997 Y and one unit less pays 996, with denominators above 2⁶⁴.
    #[test]
    fn wide_denominators_match_the_rfc_rows() {
        let x = 1u128 << 80;
        for (d, out) in [(x, 997), (x - 1, 996)] {
            let (q, r) = certificate(x, 1997, d);
            assert_eq!(q, out);
            assert!(1000 * x + 997 * d > u128::from(u64::MAX));
            assert_eq!(swap(&ns([x, 1997, d, out, q, r]), true), Some(vec![n(out), n(x + d), n(1997 - out)]));
        }
    }

    /// After the 906 swap a second provider adds 10 shares for (11, 91) and burns them for (11, 90); the first
    /// then burns all 1,000 for the whole reserves.
    #[test]
    fn liquidity_matches_the_rfc_rows() {
        let joined = join(&ns([1000, 0, 10, 1100, 9094, 11, 91, 11, 999, 91, 939]));
        assert_eq!(joined, Some(ns([11, 91, 1111, 9185, 1010, 10]).to_vec()));
        assert_eq!(join(&ns([1000, 0, 10, 1100, 9094, 10, 91, 11, 999, 91, 939])), None, "cost above maxX");
        assert_eq!(join(&ns([1000, 0, 10, 1100, 9094, 11, 91, 12, 0, 91, 939])), None, "a wrong certificate");
        let exited = exit(&ns([1010, 10, 10, 1111, 9185, 11, 90, 11, 0, 90, 950]));
        assert_eq!(exited, Some(ns([11, 90, 1100, 9095, 1000, 0]).to_vec()));
        assert_eq!(exit(&ns([1010, 9, 10, 1111, 9185, 0, 0, 11, 0, 90, 950])), None, "more than owned");
        let all = exit(&ns([1000, 1000, 1000, 1100, 9095, 0, 0, 1100, 0, 9095, 0]));
        assert_eq!(all, Some(ns([1100, 9095, 0, 0, 0, 0]).to_vec()));
    }

    #[test]
    fn amounts_up_to_the_cap_are_accepted() {
        let c = CAP.clone();
        assert_eq!(seed(&c, &c), Some(vec![c.clone()]));
        assert_eq!(seed(&(&c + 1u8), &n(1)), None);
        assert_eq!(seed(&n(0), &n(1)), None);
        assert!(quote(&(&c - 1u8), &c, &n(1)).is_some());
        assert!(quote(&c, &c, &n(1)).is_none());
        assert!(join_terms(&(&c - 1u8), &n(1), &c).is_some());
        assert!(join_terms(&c, &n(1), &c).is_none());
    }
}
