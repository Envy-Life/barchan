//! Generated value tables: for each width, one function per operation in both languages, and what exact integer
//! arithmetic says it returns.

use num_bigint::{BigInt, Sign};

use crate::lang_support::{Expect, Rng};

/// A type whose values the table computes with. An integer's value is itself. A byte string's is its big-endian
/// number, which the word holds in its high bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ty {
    Uint(u32),
    Int(u32),
    Bytes(u32),
    Bool,
}

pub fn two_to(bits: u32) -> BigInt {
    BigInt::from(1) << bits
}

impl Ty {
    /// The name in both languages.
    pub fn name(self) -> String {
        match self {
            Ty::Uint(n) => format!("uint{n}"),
            Ty::Int(n) => format!("int{n}"),
            Ty::Bytes(n) => format!("bytes{n}"),
            Ty::Bool => "bool".to_owned(),
        }
    }

    fn min(self) -> BigInt {
        if let Ty::Int(n) = self { -two_to(n - 1) } else { BigInt::ZERO }
    }

    fn max(self) -> BigInt {
        match self {
            Ty::Uint(n) => two_to(n) - 1,
            Ty::Int(n) => two_to(n - 1) - 1,
            Ty::Bytes(n) => two_to(8 * n) - 1,
            Ty::Bool => 1.into(),
        }
    }

    fn holds(self, v: &BigInt) -> bool {
        self.min() <= *v && *v <= self.max()
    }

    fn bits(self) -> u32 {
        match self {
            Ty::Uint(n) | Ty::Int(n) => n,
            Ty::Bytes(n) => 8 * n,
            Ty::Bool => 1,
        }
    }

    /// The value in range that is congruent to `v` modulo 2^bits.
    pub fn wrap(self, v: &BigInt) -> BigInt {
        let modulus = two_to(self.bits());
        let low = ((v % &modulus) + &modulus) % &modulus;
        if low > self.max() { low - modulus } else { low }
    }

    pub fn word(self, v: &BigInt) -> [u8; 32] {
        assert!(self.holds(v), "{v} is not a {}", self.name());
        let v = match self {
            Ty::Bytes(n) => v << (256 - 8 * n),
            _ if v.sign() == Sign::Minus => v + two_to(256),
            _ => v.clone(),
        };
        let bytes = v.to_biguint().expect("not negative").to_bytes_be();
        let mut word = [0; 32];
        word[32 - bytes.len()..].copy_from_slice(&bytes);
        word
    }

    /// Values where a wrong width, limb or sign shows: the bounds, small numbers, and both sides of byte and limb
    /// boundaries, then random ones.
    fn values(self, rng: &mut Rng) -> Vec<BigInt> {
        let mut all = vec![self.min(), self.min() + 1, self.max(), self.max() - 1];
        all.extend([-2, -1, 0, 1, 2, 3].map(BigInt::from));
        let mut powers = vec![self.bits() - 1, 127, 128, 255];
        powers.extend((0..3).map(|_| 8 * (1 + rng.below(31) as u32)));
        for p in powers {
            all.extend([two_to(p) - 1, two_to(p), -two_to(p)]);
        }
        all.extend((0..4).map(|_| self.wrap(&BigInt::from(rng.bits(256)))));
        // A short random value makes most sums and products fit.
        all.push(self.wrap(&BigInt::from(rng.bits(256) >> (256 - self.bits() / 2))));
        all.retain(|v| self.holds(v));
        all.sort();
        all.dedup();
        all
    }
}

type Rule = Box<dyn Fn(&[BigInt]) -> Expected + Send + Sync>;

/// A result: an exact value or a panic.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expected {
    Value(BigInt),
    Panic(u8),
}

/// One function of a generated contract.
pub struct Op {
    pub name: String,
    params: Vec<Ty>,
    result: Ty,
    barchan: String,
    solidity: String,
    /// Whether Solidity needs an `unchecked` block.
    unchecked: bool,
    rule: Rule,
    /// Argument lists.
    pub inputs: Vec<Vec<BigInt>>,
}

impl Op {
    pub fn signature(&self) -> String {
        format!("{}({})", self.name, self.params.iter().map(|t| t.name()).collect::<Vec<_>>().join(","))
    }

    pub fn args(&self, input: &[BigInt]) -> Vec<[u8; 32]> {
        self.params.iter().zip(input).map(|(t, v)| t.word(v)).collect()
    }

    pub fn expect(&self, input: &[BigInt]) -> Expect {
        match (self.rule)(input) {
            Expected::Value(v) => Expect::Returns(self.result.word(&v).to_vec()),
            Expected::Panic(code) => Expect::Panics(code),
        }
    }
}

/// One contract of the table.
pub struct Table {
    pub name: String,
    pub ops: Vec<Op>,
}

impl Table {
    pub fn barchan(&self) -> String {
        let functions: String = self
            .ops
            .iter()
            .map(|op| {
                let params: Vec<String> =
                    op.params.iter().zip(["a", "b"]).map(|(t, p)| format!("{p}: {}", t.name())).collect();
                format!(
                    "    fn {}({}) external pure -> {} {{ return {}; }}\n",
                    op.name,
                    params.join(", "),
                    op.result.name(),
                    op.barchan
                )
            })
            .collect();
        format!("contract {} {{\n{functions}}}\n", self.name)
    }

    pub fn solidity(&self) -> String {
        let functions: String = self
            .ops
            .iter()
            .map(|op| {
                let params: Vec<String> =
                    op.params.iter().zip(["a", "b"]).map(|(t, p)| format!("{} {p}", t.name())).collect();
                let body = format!("return {};", op.solidity);
                let body = if op.unchecked { format!("unchecked {{ {body} }}") } else { body };
                format!(
                    "    function {}({}) external pure returns ({}) {{ {body} }}\n",
                    op.name,
                    params.join(", "),
                    op.result.name()
                )
            })
            .collect();
        format!("pragma solidity 0.8.30;\ncontract {} {{\n{functions}}}\n", self.name)
    }
}

const OVERFLOW: u8 = 0x11;
const DIVISION: u8 = 0x12;

fn fits(ty: Ty, v: BigInt) -> Expected {
    if ty.holds(&v) { Expected::Value(v) } else { Expected::Panic(OVERFLOW) }
}

/// Division that rounds toward zero, stated through magnitudes.
fn quotient(a: &BigInt, b: &BigInt) -> BigInt {
    let size = BigInt::from(a.magnitude() / b.magnitude());
    if a.sign() == b.sign() { size } else { -size }
}

fn truth(b: bool) -> Expected {
    Expected::Value(BigInt::from(u8::from(b)))
}

/// Argument pairs: every special pair, then random ones from the pool.
fn pairs(ty: Ty, rng: &mut Rng) -> Vec<Vec<BigInt>> {
    let pool = ty.values(rng);
    let mut all: Vec<Vec<BigInt>> = vec![
        vec![ty.max(), 1.into()],
        vec![ty.min(), 1.into()],
        vec![0.into(), ty.max()],
        vec![ty.max(), ty.max()],
        vec![ty.max(), 0.into()],
        vec![0.into(), 0.into()],
    ];
    if let Ty::Int(_) = ty {
        all.extend([vec![ty.min(), (-1).into()], vec![ty.min(), 0.into()], vec![(-3).into(), 2.into()]]);
        all.push(vec![(-1).into(), ty.min()]);
    }
    all.extend((0..5).map(|_| vec![rng.pick(&pool).clone(), rng.pick(&pool).clone()]));
    all
}

/// Shift amounts around the width, and ones whose low bits alone would shift.
fn amounts(bits: u32, rng: &mut Rng) -> Vec<BigInt> {
    let mut all: Vec<BigInt> = [0, 1, 7, 8, bits - 1, bits, bits + 1, 255, 256, 257].map(BigInt::from).into();
    all.extend([two_to(128) + 1, two_to(256) - 1, two_to(255), BigInt::from(rng.below(bits as usize))]);
    all
}

fn op(name: &str, params: &[Ty], result: Ty, text: &str, rule: Rule, inputs: Vec<Vec<BigInt>>) -> Op {
    Op {
        name: name.to_owned(),
        params: params.to_vec(),
        result,
        barchan: text.to_owned(),
        solidity: text.to_owned(),
        unchecked: false,
        rule,
        inputs,
    }
}

/// Every operator on `ty`.
pub fn operators(ty: Ty, rng: &mut Rng) -> Vec<Op> {
    let tag = ty.name();
    let mut ops = vec![];
    let mut binary = |name: &str, symbol: &str, result: Ty, rule: Rule, rng: &mut Rng| {
        ops.push(op(&format!("{name}_{tag}"), &[ty, ty], result, &format!("a {symbol} b"), rule, pairs(ty, rng)));
    };
    let compare = |f: fn(&BigInt, &BigInt) -> bool| -> Rule { Box::new(move |v| truth(f(&v[0], &v[1]))) };
    binary("lt", "<", Ty::Bool, compare(|a, b| a < b), rng);
    binary("le", "<=", Ty::Bool, compare(|a, b| a <= b), rng);
    binary("gt", ">", Ty::Bool, compare(|a, b| a > b), rng);
    binary("ge", ">=", Ty::Bool, compare(|a, b| a >= b), rng);
    binary("eq", "==", Ty::Bool, compare(|a, b| a == b), rng);
    binary("ne", "!=", Ty::Bool, compare(|a, b| a != b), rng);
    // `BigInt`'s bitwise operators act on the infinite two's complement, so their results are in range.
    binary("and", "&", ty, Box::new(|v| Expected::Value(&v[0] & &v[1])), rng);
    binary("or", "|", ty, Box::new(|v| Expected::Value(&v[0] | &v[1])), rng);
    binary("xor", "^", ty, Box::new(|v| Expected::Value(&v[0] ^ &v[1])), rng);
    let mut unary =
        vec![("not", "~", "~", false, Box::new(move |v: &[BigInt]| Expected::Value(ty.wrap(&(-&v[0] - 1)))) as Rule)];
    if !matches!(ty, Ty::Bytes(_)) {
        binary("add", "+", ty, Box::new(move |v| fits(ty, &v[0] + &v[1])), rng);
        binary("sub", "-", ty, Box::new(move |v| fits(ty, &v[0] - &v[1])), rng);
        binary("mul", "*", ty, Box::new(move |v| fits(ty, &v[0] * &v[1])), rng);
        let divide = move |v: &[BigInt], end: fn(Ty, BigInt) -> Expected| {
            if v[1] == BigInt::ZERO { Expected::Panic(DIVISION) } else { end(ty, quotient(&v[0], &v[1])) }
        };
        binary("div", "/", ty, Box::new(move |v| divide(v, fits)), rng);
        let rest = move |v: &[BigInt]| {
            if v[1] == BigInt::ZERO {
                return Expected::Panic(DIVISION);
            }
            Expected::Value(&v[0] - quotient(&v[0], &v[1]) * &v[1])
        };
        binary("rem", "%", ty, Box::new(rest), rng);
        let wrapped = |ty: Ty, v: BigInt| Expected::Value(ty.wrap(&v));
        let wrapping: [(&str, &str, Rule); 4] = [
            ("add", "+", Box::new(move |v| wrapped(ty, &v[0] + &v[1]))),
            ("sub", "-", Box::new(move |v| wrapped(ty, &v[0] - &v[1]))),
            ("mul", "*", Box::new(move |v| wrapped(ty, &v[0] * &v[1]))),
            ("div", "/", Box::new(move |v| divide(v, wrapped))),
        ];
        for (name, symbol, rule) in wrapping {
            let mut wrapping =
                op(&format!("{name}w_{tag}"), &[ty, ty], ty, &format!("a {symbol}% b"), rule, pairs(ty, rng));
            wrapping.solidity = format!("a {symbol} b");
            wrapping.unchecked = true;
            ops.push(wrapping);
        }
        if let Ty::Int(_) = ty {
            unary.push(("neg", "-", "-", false, Box::new(move |v| fits(ty, -&v[0]))));
            unary.push(("negw", "-%", "-", true, Box::new(move |v| wrapped(ty, -&v[0]))));
        }
    }
    for (name, barchan, solidity, unchecked, rule) in unary {
        let inputs = ty.values(rng).into_iter().map(|v| vec![v]).collect();
        let mut unary = op(&format!("{name}_{tag}"), &[ty], ty, &format!("{barchan}a"), rule, inputs);
        unary.solidity = format!("{solidity}a");
        unary.unchecked = unchecked;
        ops.push(unary);
    }
    for (name, symbol) in [("shl", "<<"), ("shr", ">>")] {
        let left = name == "shl";
        // Past 512 bits every shift has already dropped or repeated everything.
        let rule: Rule = Box::new(move |v| {
            let by = u32::try_from(&v[1]).unwrap_or(512).min(512);
            Expected::Value(if left { ty.wrap(&(&v[0] << by)) } else { floor_shift(&v[0], by) })
        });
        let pool = ty.values(rng);
        let mut inputs: Vec<Vec<BigInt>> =
            amounts(ty.bits(), rng).into_iter().map(|by| vec![rng.pick(&pool).clone(), by]).collect();
        for edge in [ty.min(), ty.max()] {
            inputs.extend([1, ty.bits() - 1, ty.bits()].map(|by| vec![edge.clone(), by.into()]));
        }
        ops.push(op(&format!("{name}_{tag}"), &[ty, Ty::Uint(256)], ty, &format!("a {symbol} b"), rule, inputs));
    }
    ops
}

/// `v / 2^by`, rounded down.
fn floor_shift(v: &BigInt, by: u32) -> BigInt {
    let modulus = two_to(by);
    let low = ((v % &modulus) + &modulus) % &modulus;
    (v - low) / modulus
}

/// What a narrowing or widening conversion keeps. A byte string keeps its first bytes, everything else its low bits.
pub fn convert(from: Ty, to: Ty, v: &BigInt) -> BigInt {
    match (from, to) {
        (Ty::Bytes(n), Ty::Bytes(m)) if m < n => v >> (8 * (n - m)),
        (Ty::Bytes(n), Ty::Bytes(m)) => v << (8 * (m - n)),
        _ => to.wrap(v),
    }
}

/// The conversions out of `bits`-bit types: to five other widths of the same kind, and to the types of equal width.
pub fn conversions(bits: u32, rng: &mut Rng) -> Vec<Op> {
    let bytes = bits / 8;
    let mut widths = vec![1, bytes.max(2) - 1, (bytes + 1).min(32), 32, 1 + rng.below(32) as u32];
    widths.sort_unstable();
    widths.dedup();
    let mut kinds: Vec<(Ty, Ty)> = vec![
        (Ty::Uint(bits), Ty::Int(bits)),
        (Ty::Int(bits), Ty::Uint(bits)),
        (Ty::Uint(bits), Ty::Bytes(bytes)),
        (Ty::Bytes(bytes), Ty::Uint(bits)),
    ];
    for m in widths {
        kinds.push((Ty::Uint(bits), Ty::Uint(8 * m)));
        kinds.push((Ty::Int(bits), Ty::Int(8 * m)));
        kinds.push((Ty::Bytes(bytes), Ty::Bytes(m)));
    }
    kinds
        .into_iter()
        .map(|(from, to)| {
            let inputs = from.values(rng).into_iter().map(|v| vec![v]).collect();
            let rule: Rule = Box::new(move |v| Expected::Value(convert(from, to, &v[0])));
            let name = format!("{}_to_{}", from.name(), to.name());
            op(&name, &[from], to, &format!("{}(a)", to.name()), rule, inputs)
        })
        .collect()
}

/// The tables for one width: its operators, then its conversions.
pub fn tables(bits: u32, rng: &mut Rng) -> Vec<Table> {
    let mut bytes = operators(Ty::Bytes(bits / 8), rng);
    bytes.extend(conversions(bits, rng));
    let table = |kind: &str, ops: Vec<Op>| Table { name: format!("{kind}{bits}"), ops };
    vec![
        table("Unsigned", operators(Ty::Uint(bits), rng)),
        table("Signed", operators(Ty::Int(bits), rng)),
        table("Bytes", bytes),
    ]
}
