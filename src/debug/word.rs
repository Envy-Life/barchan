//! The EVM's arithmetic on big-endian words, for `replay`.

use std::cmp::Ordering;

use num_bigint::BigUint;

use super::op;
use super::trace::Word;
use crate::word::to_word;

/// The word zero, which is also false.
pub const ZERO: Word = [0; 32];

/// `n` as a word.
pub fn of(n: usize) -> Word {
    let mut out = ZERO;
    out[24..].copy_from_slice(&(n as u64).to_be_bytes());
    out
}

/// `word` as a size or an offset, if a call could pay for that much memory.
pub fn small(word: &Word) -> Option<usize> {
    word[..28].iter().all(|b| *b == 0).then(|| u32::from_be_bytes(word[28..].try_into().expect("four bytes")) as usize)
}

fn halves(w: &Word) -> (u128, u128) {
    let half = |b: &[u8]| u128::from_be_bytes(b.try_into().expect("16 bytes"));
    (half(&w[..16]), half(&w[16..]))
}

fn joined(high: u128, low: u128) -> Word {
    let mut out = ZERO;
    out[..16].copy_from_slice(&high.to_be_bytes());
    out[16..].copy_from_slice(&low.to_be_bytes());
    out
}

fn add(a: &Word, b: &Word) -> Word {
    let ((ah, al), (bh, bl)) = (halves(a), halves(b));
    let (low, carry) = al.overflowing_add(bl);
    joined(ah.wrapping_add(bh).wrapping_add(u128::from(carry)), low)
}

fn not(a: &Word) -> Word {
    a.map(|b| !b)
}

fn negated(a: &Word) -> Word {
    add(&not(a), &of(1))
}

pub fn is_negative(a: &Word) -> bool {
    a[0] & 0x80 != 0
}

/// The size of a signed word, whatever its sign.
fn size(a: &Word) -> BigUint {
    BigUint::from_bytes_be(&if is_negative(a) { negated(a) } else { *a })
}

/// `a` against `b`, both signed or both not.
pub fn compare(a: &Word, b: &Word, signed: bool) -> Ordering {
    if signed && is_negative(a) != is_negative(b) {
        return b[0].cmp(&a[0]);
    }
    a.cmp(b)
}

fn shifted_right(a: &Word, by: &Word, fill: u8) -> Word {
    let by = small(by).filter(|n| *n < 256).unwrap_or(256);
    let (bytes, bits) = (by / 8, by % 8);
    let at = |i: isize| usize::try_from(i).map_or(fill, |i| a[i]);
    std::array::from_fn(|i| {
        let i = i as isize - bytes as isize;
        let pair = u16::from_be_bytes([at(i - 1), at(i)]);
        (pair >> bits) as u8
    })
}

/// What the instruction `code` computes from `args`, the top of the stack first. `None` if it does more than compute.
pub fn compute(code: u8, args: &[Word]) -> Option<Word> {
    let big = |i: usize| BigUint::from_bytes_be(&args[i]);
    let zero = BigUint::ZERO;
    let divided = |n: BigUint, by: BigUint| if by == zero { ZERO } else { to_word(&(n / by)) };
    let rest = |n: BigUint, by: BigUint| if by == zero { ZERO } else { to_word(&(n % by)) };
    let signed = |w: Word, negative: bool| if negative { negated(&w) } else { w };
    let truth = |b: bool| of(usize::from(b));
    let each = |f: fn(u8, u8) -> u8| std::array::from_fn(|i| f(args[0][i], args[1][i]));
    Some(match code {
        op::ADD => add(&args[0], &args[1]),
        op::MUL => to_word(&(big(0) * big(1))),
        op::SUB => add(&args[0], &negated(&args[1])),
        op::DIV => divided(big(0), big(1)),
        op::SDIV => signed(divided(size(&args[0]), size(&args[1])), is_negative(&args[0]) != is_negative(&args[1])),
        op::MOD => rest(big(0), big(1)),
        op::SMOD => signed(rest(size(&args[0]), size(&args[1])), is_negative(&args[0])),
        op::ADDMOD => rest(big(0) + big(1), big(2)),
        op::MULMOD => rest(big(0) * big(1), big(2)),
        op::EXP => to_word(&big(0).modpow(&big(1), &(BigUint::from(1u8) << 256u32))),
        op::SIGNEXTEND => match small(&args[0]).filter(|n| *n < 31) {
            Some(last) => {
                let fill = if args[1][31 - last] & 0x80 == 0 { 0 } else { 0xff };
                std::array::from_fn(|i| if i < 31 - last { fill } else { args[1][i] })
            }
            None => args[1],
        },
        op::LT => truth(args[0] < args[1]),
        op::GT => truth(args[0] > args[1]),
        op::SLT => truth(compare(&args[0], &args[1], true).is_lt()),
        op::SGT => truth(compare(&args[0], &args[1], true).is_gt()),
        op::EQ => truth(args[0] == args[1]),
        op::ISZERO => truth(args[0] == ZERO),
        op::AND => each(|a, b| a & b),
        op::OR => each(|a, b| a | b),
        op::XOR => each(|a, b| a ^ b),
        op::NOT => not(&args[0]),
        op::BYTE => small(&args[0]).filter(|n| *n < 32).map_or(ZERO, |n| of(usize::from(args[1][n]))),
        op::SHL => match small(&args[0]).filter(|n| *n < 256) {
            Some(by) => to_word(&(big(1) << by)),
            None => ZERO,
        },
        op::SHR => shifted_right(&args[1], &args[0], 0),
        op::SAR => shifted_right(&args[1], &args[0], if is_negative(&args[1]) { 0xff } else { 0 }),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The word of `n`, in two's complement.
    fn w(n: i128) -> Word {
        joined(if n < 0 { u128::MAX } else { 0 }, n as u128)
    }

    #[test]
    fn instructions_compute_what_the_evm_says() {
        let lowest = std::array::from_fn(|i| if i == 0 { 0x80 } else { 0 });
        let carry = joined(0, u128::MAX);
        // By hand, from the yellow paper.
        let cases: &[(u8, &[Word], Word)] = &[
            (op::ADD, &[carry, w(1)], joined(1, 0)),
            (op::ADD, &[w(-1), w(1)], ZERO),
            (op::SUB, &[w(3), w(5)], w(-2)),
            (op::MUL, &[w(-3), w(5)], w(-15)),
            (op::DIV, &[w(7), w(2)], w(3)),
            (op::DIV, &[w(7), ZERO], ZERO),
            (op::SDIV, &[w(-7), w(2)], w(-3)),
            (op::SDIV, &[lowest, w(-1)], lowest),
            (op::SMOD, &[w(-7), w(3)], w(-1)),
            (op::SMOD, &[w(7), w(-3)], w(1)),
            (op::ADDMOD, &[w(-1), w(2), w(10)], w(7)),
            (op::MULMOD, &[w(-1), w(-1), w(12)], w(9)),
            (op::EXP, &[w(3), w(4)], w(81)),
            (op::SIGNEXTEND, &[ZERO, w(0x1ff)], w(-1)),
            (op::SIGNEXTEND, &[w(1), w(0x1_7fff)], w(0x7fff)),
            (op::SLT, &[w(-1), ZERO], w(1)),
            (op::SGT, &[w(-1), w(-2)], w(1)),
            (op::LT, &[w(-1), ZERO], ZERO),
            (op::BYTE, &[w(30), w(0x1234)], w(0x12)),
            (op::BYTE, &[w(32), w(-1)], ZERO),
            (op::SHL, &[w(12), w(-1)], w(-4096)),
            (op::SHL, &[w(256), w(-1)], ZERO),
            (op::SHR, &[w(12), w(0x12345)], w(0x12)),
            (op::SHR, &[w(255), w(-1)], w(1)),
            (op::SHR, &[w(256), w(-1)], ZERO),
            (op::SAR, &[w(1), w(-8)], w(-4)),
            (op::SAR, &[w(300), w(-8)], w(-1)),
            (op::NOT, &[ZERO], w(-1)),
        ];
        for (code, args, want) in cases {
            assert_eq!(compute(*code, args), Some(*want), "{code:#x} {args:?}");
        }
        assert_eq!(compute(op::SLOAD, &[ZERO]), None);
    }
}
