//! Compile-time values: exact arithmetic on literals, and the evaluation of constant expressions.

use num_bigint::{BigInt, BigUint, Sign};

use crate::lang::ir::{BinOp, Expr, ExprKind, Ty, UnOp};
use crate::lang::source::{Diag, Span};

/// The most bits a literal may have, in any intermediate result. Solidity has the same limit.
const LITERAL_BITS: u64 = 4096;

fn is_zero(v: &BigInt) -> bool {
    v.sign() == Sign::NoSign
}

fn is_negative(v: &BigInt) -> bool {
    v.sign() == Sign::Minus
}

/// An integer that has no type yet.
#[derive(Debug, Clone)]
pub struct Literal {
    pub value: BigInt,
    /// The digit count of a hex literal as written. The result of an operation has none.
    pub hex: Option<usize>,
    pub span: Span,
}

impl Literal {
    /// The value for a message, unless it is too long to read.
    pub fn show(&self) -> String {
        let text = self.value.to_string();
        if text.len() > 80 { "the literal".to_owned() } else { format!("`{text}`") }
    }
}

/// Computes an operation on literals, exactly.
pub fn fold_unary(op: UnOp, v: &BigInt) -> BigInt {
    match op {
        UnOp::Neg | UnOp::NegWrapping => -v,
        UnOp::BitNot => -v - 1,
        UnOp::Not => unreachable!("`!` has no literal operand"),
    }
}

/// Computes an arithmetic, shift or bitwise operation on literals, exactly. `span` is the whole operation.
pub fn fold_binary(op: BinOp, a: &BigInt, b: &BigInt, span: Span) -> Result<BigInt, Diag> {
    let fail = |message: &str| Err(Diag::new(span, message));
    let value = match op {
        BinOp::Add | BinOp::AddWrapping => a + b,
        BinOp::Sub | BinOp::SubWrapping => a - b,
        BinOp::Mul | BinOp::MulWrapping => a * b,
        BinOp::Div | BinOp::DivWrapping | BinOp::Rem if is_zero(b) => return fail("division by zero"),
        BinOp::Div | BinOp::DivWrapping => {
            if !is_zero(&(a % b)) {
                return fail("this literal division is not exact");
            }
            a / b
        }
        BinOp::Rem => a % b,
        BinOp::Shl | BinOp::Shr if is_negative(b) => return fail("a shift amount cannot be negative"),
        BinOp::Shl => match u64::try_from(b) {
            _ if is_zero(a) => BigInt::ZERO,
            Ok(n) if n <= LITERAL_BITS => a << n,
            _ => return fail("this literal is too large"),
        },
        BinOp::Shr => shift_right(a, b),
        BinOp::BitAnd => a & b,
        BinOp::BitOr => a | b,
        BinOp::BitXor => a ^ b,
        _ => unreachable!("not an operation with an integer result"),
    };
    if value.bits() > LITERAL_BITS { fail("this literal is too large") } else { Ok(value) }
}

/// Rounds down. The amount is not negative.
fn shift_right(a: &BigInt, amount: &BigInt) -> BigInt {
    match u64::try_from(amount) {
        Ok(n) if n < a.bits() => a >> n,
        _ if is_negative(a) => BigInt::from(-1),
        _ => BigInt::ZERO,
    }
}

pub fn compare(op: BinOp, a: &BigInt, b: &BigInt) -> bool {
    match op {
        BinOp::Eq => a == b,
        BinOp::Ne => a != b,
        BinOp::Lt => a < b,
        BinOp::Le => a <= b,
        BinOp::Gt => a > b,
        BinOp::Ge => a >= b,
        _ => unreachable!("not a comparison"),
    }
}

/// A word type's width in bits. A `bytesN` counts its own bytes, without the padding.
pub fn width(ty: &Ty) -> u64 {
    match ty {
        Ty::Uint(n) | Ty::Int(n) => u64::from(*n),
        Ty::Bool => 1,
        Ty::Address | Ty::Contract(_) => 160,
        Ty::Bytes(n) => 8 * u64::from(*n),
        Ty::Enum(_) => 8,
        Ty::DynBytes | Ty::String | Ty::Struct(_) | Ty::Array(..) | Ty::Unit | Ty::Tuple(_) => {
            unreachable!("not a word type")
        }
    }
}

/// The least and greatest value of a word type. A `bytesN` is the number its bytes spell.
pub fn bounds(ty: &Ty) -> (BigInt, BigInt) {
    let one = BigInt::from(1);
    match ty {
        Ty::Int(n) => {
            let half: BigInt = &one << (n - 1);
            (-&half, half - one)
        }
        _ => (BigInt::ZERO, (&one << width(ty)) - one),
    }
}

pub fn fits(value: &BigInt, ty: &Ty) -> bool {
    let (min, max) = bounds(ty);
    min <= *value && *value <= max
}

/// Reduces a value to the type's width.
fn wrap(value: BigInt, ty: &Ty) -> BigInt {
    let modulus = BigInt::from(1) << width(ty);
    let low = ((value % &modulus) + &modulus) % &modulus;
    if fits(&low, ty) { low } else { low - modulus }
}

/// The word that represents a value which fits the type.
pub fn encode(value: &BigInt, ty: &Ty) -> BigUint {
    let word = match ty {
        Ty::Bytes(n) => value << (256 - 8 * u32::from(*n)),
        _ if value.sign() == Sign::Minus => value + (BigInt::from(1) << 256),
        _ => value.clone(),
    };
    word.to_biguint().expect("a value of a word type fits a word")
}

/// The value that a canonical word represents.
fn decode(word: &BigUint, ty: &Ty) -> BigInt {
    match ty {
        Ty::Bytes(n) => BigInt::from(word >> (256 - 8 * u32::from(*n))),
        Ty::Int(_) => {
            let value = BigInt::from(word.clone());
            if word.bits() == 256 { value - (BigInt::from(1) << 256) } else { value }
        }
        _ => BigInt::from(word.clone()),
    }
}

/// Why an expression has no compile-time value.
#[derive(Debug)]
pub enum Stop {
    /// It depends on the call.
    Runtime(Span),
    /// It would panic.
    Fails(Diag),
}

/// Evaluates a checked expression of word type. `variants` gives the number of variants of an enum.
pub fn eval(e: &Expr, variants: &dyn Fn(usize) -> usize) -> Result<BigInt, Stop> {
    let value = |e: &Expr| eval(e, variants);
    let bool_of = |b: bool| BigInt::from(u8::from(b));
    let fails = |message: String| Err(Stop::Fails(Diag::new(e.span, message)));
    let checked = |v: BigInt| {
        if fits(&v, &e.ty) { Ok(v) } else { fails(format!("this constant overflows {} bits", width(&e.ty))) }
    };
    match &e.kind {
        ExprKind::Const(word) => Ok(decode(word, &e.ty)),
        ExprKind::Unary(op, a) => {
            let a = value(a)?;
            match op {
                UnOp::Neg => checked(-a),
                UnOp::NegWrapping => Ok(wrap(-a, &e.ty)),
                UnOp::BitNot => Ok(wrap(-a - 1, &e.ty)),
                UnOp::Not => Ok(BigInt::from(1) - a),
            }
        }
        ExprKind::Binary(op @ (BinOp::And | BinOp::Or), a, b) => {
            let a = value(a)?;
            if is_zero(&a) == (*op == BinOp::And) { Ok(a) } else { value(b) }
        }
        ExprKind::Binary(op, a, b) => {
            let (a, b) = (value(a)?, value(b)?);
            match op {
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    Ok(bool_of(compare(*op, &a, &b)))
                }
                BinOp::Div | BinOp::DivWrapping | BinOp::Rem if is_zero(&b) => fails("division by zero".to_owned()),
                BinOp::Add => checked(a + b),
                BinOp::Sub => checked(a - b),
                BinOp::Mul => checked(a * b),
                BinOp::Div => checked(a / b),
                BinOp::Rem => Ok(a % b),
                BinOp::AddWrapping => Ok(wrap(a + b, &e.ty)),
                BinOp::SubWrapping => Ok(wrap(a - b, &e.ty)),
                BinOp::MulWrapping => Ok(wrap(a * b, &e.ty)),
                BinOp::DivWrapping => Ok(wrap(a / b, &e.ty)),
                BinOp::Shl => match u64::try_from(&b) {
                    Ok(n) if n < width(&e.ty) => Ok(wrap(a << n, &e.ty)),
                    _ => Ok(BigInt::ZERO),
                },
                BinOp::Shr => Ok(shift_right(&a, &b)),
                BinOp::BitAnd => Ok(a & b),
                BinOp::BitOr => Ok(a | b),
                BinOp::BitXor => Ok(a ^ b),
                BinOp::And | BinOp::Or => unreachable!("matched above"),
            }
        }
        ExprKind::Conditional(c, a, b) => {
            if is_zero(&value(c)?) {
                value(b)
            } else {
                value(a)
            }
        }
        ExprKind::Convert(a) => {
            let v = value(a)?;
            match (&a.ty, &e.ty) {
                (Ty::Bytes(from), Ty::Bytes(to)) if to >= from => Ok(v << (8 * u32::from(to - from))),
                (Ty::Bytes(from), Ty::Bytes(to)) => Ok(v >> (8 * u32::from(from - to))),
                (_, Ty::Enum(i)) if v >= BigInt::from(variants(*i)) => {
                    fails(format!("the enum has no variant with index {v}"))
                }
                _ => Ok(wrap(v, &e.ty)),
            }
        }
        _ => Err(Stop::Runtime(e.span)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn constant(value: i64, ty: Ty) -> Expr {
        Expr { kind: ExprKind::Const(encode(&BigInt::from(value), &ty)), ty, span: Span::default() }
    }

    fn run(op: BinOp, a: Expr, b: Expr) -> Option<i64> {
        let ty = a.ty.clone();
        let e = Expr { kind: ExprKind::Binary(op, Box::new(a), Box::new(b)), ty, span: Span::default() };
        eval(&e, &|_| 0).ok().map(|v| i64::try_from(v).expect("a small value"))
    }

    #[test]
    fn evaluates_typed_operations_like_the_language() {
        let int8 = |v| constant(v, Ty::Int(8));
        let uint8 = |v| constant(v, Ty::Uint(8));
        let cases = [
            (BinOp::Shr, int8(-3), uint8(1), Some(-2)),
            (BinOp::Shr, int8(-3), uint8(200), Some(-1)),
            (BinOp::Shr, uint8(3), uint8(200), Some(0)),
            (BinOp::Shl, int8(127), uint8(1), Some(-2)),
            (BinOp::Shl, uint8(255), uint8(8), Some(0)),
            (BinOp::Div, int8(-3), int8(2), Some(-1)),
            (BinOp::Rem, int8(-3), int8(2), Some(-1)),
            (BinOp::Div, int8(-128), int8(-1), None),
            (BinOp::DivWrapping, int8(-128), int8(-1), Some(-128)),
            (BinOp::Rem, int8(-128), int8(-1), Some(0)),
            (BinOp::DivWrapping, int8(1), int8(0), None),
            (BinOp::Add, uint8(255), uint8(1), None),
            (BinOp::AddWrapping, uint8(255), uint8(1), Some(0)),
            (BinOp::SubWrapping, uint8(0), uint8(1), Some(255)),
            (BinOp::MulWrapping, uint8(200), uint8(3), Some(88)),
            (BinOp::BitXor, int8(-1), int8(1), Some(-2)),
        ];
        for (op, a, b, expected) in cases {
            let name = format!("{op:?} {:?} {:?}", a.kind, b.kind);
            assert_eq!(run(op, a, b), expected, "{name}");
        }
    }

    #[test]
    fn casts_keep_low_bits_of_integers_and_first_bytes_of_bytes() {
        let cast = |value: i64, from: Ty, to: Ty| {
            let e = Expr { kind: ExprKind::Convert(Box::new(constant(value, from))), ty: to, span: Span::default() };
            i64::try_from(eval(&e, &|_| 2).expect("a constant")).expect("a small value")
        };
        assert_eq!(cast(0x1234, Ty::Uint(16), Ty::Uint(8)), 0x34);
        assert_eq!(cast(0x1234, Ty::Bytes(2), Ty::Bytes(1)), 0x12);
        assert_eq!(cast(0x12, Ty::Bytes(1), Ty::Bytes(2)), 0x1200);
        assert_eq!(cast(200, Ty::Uint(8), Ty::Int(8)), -56);
        assert_eq!(cast(-1, Ty::Int(8), Ty::Uint(8)), 255);
        assert_eq!(cast(-1, Ty::Int(16), Ty::Int(8)), -1);
    }

    #[test]
    fn folds_literals_exactly() {
        let fold = |op, a: i64, b: i64| fold_binary(op, &a.into(), &b.into(), Span::default()).ok();
        assert_eq!(fold(BinOp::Div, 7, 2), None);
        assert_eq!(fold(BinOp::Div, -6, 2), Some((-3).into()));
        assert_eq!(fold(BinOp::Shr, -3, 1), Some((-2).into()));
        assert_eq!(fold(BinOp::Shr, -3, 500), Some((-1).into()));
        assert_eq!(fold(BinOp::Shl, 0, i64::MAX), Some(0.into()));
        assert_eq!(fold(BinOp::Shl, 1, 5000), None);
        assert_eq!(fold(BinOp::Shl, 1, -1), None);
        assert_eq!(fold(BinOp::BitAnd, -1, 6), Some(6.into()));
        assert_eq!(fold(BinOp::Rem, 5, 0), None);
    }
}
