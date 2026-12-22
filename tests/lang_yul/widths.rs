//! Every integer and `bytesN` width at its boundaries, against exact arithmetic on `BigInt`.

use std::fmt::Write;

use num_bigint::{BigInt, BigUint};

use crate::lang_common::Expect;
use crate::{Case, Suite, big, returns};

/// Two-operand functions, by selector argument. Shift amounts are `uint256`.
const OPS: [&str; 9] = ["+", "-", "*", "/", "%", "+%", "-%", "*%", "/%"];
const BITS: [&str; 3] = ["&", "|", "^"];
const COMPARISONS: [&str; 6] = ["<", "<=", ">", ">=", "==", "!="];

fn widths() -> impl Iterator<Item = u32> {
    (1..=32).map(|k| 8 * k)
}

fn pow2(n: u32) -> BigInt {
    BigInt::from(1u8) << n
}

/// The value's 256-bit two's complement word.
fn encode(v: &BigInt) -> BigUint {
    let m = pow2(256);
    (((v % &m) + &m) % &m).to_biguint().unwrap()
}

/// `v` reduced to the type's range.
fn wrapped(v: &BigInt, bits: u32, signed: bool) -> BigInt {
    let m = pow2(bits);
    let low = ((v % &m) + &m) % &m;
    if signed && low >= pow2(bits - 1) { low - m } else { low }
}

fn range(bits: u32, signed: bool) -> (BigInt, BigInt) {
    if signed { (-pow2(bits - 1), pow2(bits - 1) - 1) } else { (big(0).into(), pow2(bits) - 1) }
}

fn chain(out: &mut String, header: &str, arms: impl Iterator<Item = (usize, String)>) {
    writeln!(out, "    fn {header} {{").unwrap();
    for (i, arm) in arms {
        writeln!(out, "        if op == {i} {{ return {arm}; }}").unwrap();
    }
    writeln!(out, "        revert();\n    }}").unwrap();
}

/// One contract with the operators of the given integer types.
fn source(types: &[(u32, bool)]) -> String {
    let mut out = String::from("contract Widths {\n");
    for (bits, signed) in types {
        let t = format!("{}{bits}", if *signed { "int" } else { "uint" });
        let binary = OPS.iter().chain(&BITS).enumerate().map(|(i, op)| (i, format!("a {op} b")));
        chain(&mut out, &format!("math_{t}(op: uint8, a: {t}, b: {t}) external pure -> {t}"), binary);
        let compare = COMPARISONS.iter().enumerate().map(|(i, op)| (i, format!("a {op} b")));
        chain(&mut out, &format!("test_{t}(op: uint8, a: {t}, b: {t}) external pure -> bool"), compare);
        let negate = if *signed { vec!["~a", "-%a", "-a"] } else { vec!["~a"] };
        let shift = ["a << n", "a >> n"].into_iter().chain(negate).map(str::to_owned).enumerate();
        chain(&mut out, &format!("bits_{t}(op: uint8, a: {t}, n: uint256) external pure -> {t}"), shift);
        let twin = format!("{}{bits}", if *signed { "uint" } else { "int" });
        writeln!(out, "    fn flip_{t}(a: {t}) external pure -> {twin} {{ return {twin}(a); }}").unwrap();
    }
    out + "}\n"
}

fn expected(op: &str, a: &BigInt, b: &BigInt, bits: u32, signed: bool) -> Expect {
    let zero = BigInt::from(0);
    if ["/", "%", "/%"].contains(&op) && *b == zero {
        return Expect::Panics(0x12);
    }
    // `BigInt` division truncates toward zero, and its remainder takes the dividend's sign.
    let exact = match op.trim_end_matches(if op == "%" { ' ' } else { '%' }) {
        "+" => a + b,
        "-" => a - b,
        "*" => a * b,
        "/" => a / b,
        "%" => a % b,
        "&" => a & b,
        "|" => a | b,
        "^" => a ^ b,
        other => panic!("{other}"),
    };
    let (min, max) = range(bits, signed);
    if op.len() == 2 {
        returns(&[encode(&wrapped(&exact, bits, signed))])
    } else if exact < min || exact > max {
        Expect::Panics(0x11)
    } else {
        returns(&[encode(&exact)])
    }
}

fn cases(bits: u32, signed: bool) -> Vec<Case> {
    let t = format!("{}{bits}", if signed { "int" } else { "uint" });
    let (min, max) = range(bits, signed);
    let half = pow2(bits / 2);
    let mut values = vec![BigInt::from(0), 1.into(), 3.into(), max.clone(), &max - 1, half.clone(), &half - 1];
    if signed {
        values.extend([min.clone(), &min + 1, (-1).into(), (-3).into(), -&half]);
    } else {
        values.push(&half + 1);
    }
    values.retain(|v| *v >= min && *v <= max);
    let mut out = vec![];
    let full = [8, 16, 64, 128, 136, 248, 256].contains(&bits);
    for (i, a) in values.iter().enumerate() {
        for (j, b) in values.iter().enumerate() {
            // Every pair at the widths where the lowering changes, and a changing third elsewhere.
            if !full && !(i + 2 * j + bits as usize / 8).is_multiple_of(5) {
                continue;
            }
            for (k, op) in OPS.iter().chain(&BITS).enumerate() {
                let want = expected(op, a, b, bits, signed);
                out.push(Case::new(&format!("math_{t}(uint8,{t},{t})"), &[big(k), encode(a), encode(b)], want));
            }
            let tests = [a < b, a <= b, a > b, a >= b, a == b, a != b];
            for (k, holds) in tests.into_iter().enumerate() {
                let want = returns(&[big(usize::from(holds))]);
                out.push(Case::new(&format!("test_{t}(uint8,{t},{t})"), &[big(k), encode(a), encode(b)], want));
            }
        }
        let bits_call = |k: usize, n: BigUint, want| {
            Case::new(&format!("bits_{t}(uint8,{t},uint256)"), &[big(k), encode(a), n], want)
        };
        for n in [0, 1, 7, bits - 1, bits, bits + 1, 255, 256, 257] {
            let left = wrapped(&(a << n), bits, signed);
            // `BigInt`'s shift rounds toward negative infinity, as an arithmetic shift does.
            let right = a >> n;
            out.push(bits_call(0, big(n as usize), returns(&[encode(&left)])));
            out.push(bits_call(1, big(n as usize), returns(&[encode(&right)])));
        }
        let huge = encode(&BigInt::from(-1));
        out.push(bits_call(0, huge.clone(), returns(&[big(0)])));
        let sign = if *a < BigInt::from(0) { BigInt::from(-1) } else { BigInt::from(0) };
        out.push(bits_call(1, huge, returns(&[encode(&sign)])));
        let not = if signed { -a - 1 } else { &max - a };
        out.push(bits_call(2, big(0), returns(&[encode(&not)])));
        if signed {
            out.push(bits_call(3, big(0), returns(&[encode(&wrapped(&-a, bits, signed))])));
            out.push(bits_call(4, big(0), if *a == min { Expect::Panics(0x11) } else { returns(&[encode(&-a)]) }));
        }
        let flipped = encode(&wrapped(a, bits, !signed));
        out.push(Case::new(&format!("flip_{t}({t})"), &[encode(a)], returns(&[flipped])));
    }
    if bits < 256 {
        for v in [&max + 1, &min - 1, pow2(255)] {
            let word = encode(&v);
            out.push(Case::new(&format!("flip_{t}({t})"), &[word], Expect::Rejects));
        }
    }
    out
}

/// The narrowing conversions to every width, and `bytesN` with its operators.
fn conversions() -> Suite {
    let mut source = String::from("contract Conversions {\n");
    let arms = |f: &dyn Fn(u32) -> String| widths().map(|n| (n as usize / 8, f(n))).collect::<Vec<_>>().into_iter();
    chain(&mut source, "low(op: uint8, x: uint256) external pure -> uint256", arms(&|n| format!("uint{n}(x)")));
    chain(&mut source, "low_signed(op: uint8, x: int256) external pure -> int256", arms(&|n| format!("int{n}(x)")));
    chain(
        &mut source,
        "first(op: uint8, x: bytes32) external pure -> bytes32",
        arms(&|n| format!("bytes{}(x)", n / 8)),
    );
    chain(
        &mut source,
        "to_uint(op: uint8, x: bytes32) external pure -> uint256",
        arms(&|n| format!("uint{n}(bytes{}(x))", n / 8)),
    );
    chain(
        &mut source,
        "to_bytes(op: uint8, x: uint256) external pure -> bytes32",
        arms(&|n| format!("bytes{}(uint{n}(x))", n / 8)),
    );
    let on = |f: &'static str| move |n: u32| f.replace('$', &format!("bytes{}(x)", n / 8));
    chain(&mut source, "invert(op: uint8, x: bytes32) external pure -> bytes32", arms(&on("~$")));
    chain(&mut source, "left(op: uint8, x: bytes32, s: uint16) external pure -> bytes32", arms(&on("$ << s")));
    chain(&mut source, "right(op: uint8, x: bytes32, s: uint16) external pure -> bytes32", arms(&on("$ >> s")));
    source.push_str("}\n");

    let top = |n: u32| (pow2(256) - pow2(256 - n)).to_biguint().unwrap();
    let mut cases = vec![];
    let pattern =
        BigUint::parse_bytes(b"8123456789abcdeffedcba98765432100f1e2d3c4b5a69788796a5b4c3d2e1f0", 16).unwrap();
    let ones = encode(&BigInt::from(-1));
    for n in widths() {
        let op = big(n as usize / 8);
        for x in [&pattern, &ones] {
            let mut case =
                |name: &str, want: BigUint| cases.push(Case::new(name, &[op.clone(), x.clone()], returns(&[want])));
            let signed = wrapped(&BigInt::from(x.clone()), n, true);
            case("low(uint8,uint256)", x % pow2(n).to_biguint().unwrap());
            case("low_signed(uint8,int256)", encode(&signed));
            case("first(uint8,bytes32)", x & top(n));
            case("to_uint(uint8,bytes32)", x >> (256 - n));
            case("to_bytes(uint8,uint256)", (x << (256 - n)) & top(256));
            case("invert(uint8,bytes32)", (x ^ &ones) & top(n));
            for s in [0u32, 1, 8, n - 1, n, 256, 65535] {
                let args = [op.clone(), x.clone(), big(s as usize)];
                let held = x & top(n);
                let left = if s >= 256 { big(0) } else { (&held << s) & top(256) };
                cases.push(Case::new("left(uint8,bytes32,uint16)", &args, returns(&[left])));
                cases.push(Case::new("right(uint8,bytes32,uint16)", &args, returns(&[(held >> s) & top(n)])));
            }
        }
    }
    Suite { source, cases }
}

pub fn suites() -> Vec<Suite> {
    let types: Vec<(u32, bool)> = widths().flat_map(|n| [(n, false), (n, true)]).collect();
    let mut out: Vec<Suite> = types
        .chunks(4)
        .map(|c| Suite { source: source(c), cases: c.iter().flat_map(|(n, s)| cases(*n, *s)).collect() })
        .collect();
    out.push(conversions());
    out
}
