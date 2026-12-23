//! Random nested types in every place that takes a value: storage, mappings, lists, events, errors, `abi`, locals,
//! conditionals and results. Each program has two types and random paths into the first.

use std::fmt::Write;

use num_bigint::BigUint;

use barchan::word::to_word;

use crate::lang_common::{Rng, abi_tuple};

#[derive(Debug, Clone, PartialEq)]
pub enum Shape {
    /// The type's name here, and its size in bits. A `bytesN` is in the high bits of its word.
    Word(String, usize),
    Text(&'static str),
    List(Box<Shape>),
    Fixed(Box<Shape>, usize),
    /// The number of the struct, and its fields.
    Struct(usize, Vec<Shape>),
}

pub struct Shapes {
    pub source: String,
    /// The calls of one round: the entry point's name, and its signature's types.
    calls: Vec<(String, Vec<Shape>)>,
}

/// The struct types of a program.
#[derive(Default)]
pub struct Types {
    declared: String,
    structs: usize,
}

impl Types {
    /// Their declarations.
    pub fn declared(self) -> String {
        self.declared
    }

    pub fn random(&mut self, rng: &mut Rng, depth: usize) -> Shape {
        match rng.below(if depth == 0 { 6 } else { 12 }) {
            0..5 => Shape::word(rng),
            5 => Shape::Text(rng.pick::<&str>(&["string", "bytes"])),
            6..8 => Shape::List(Box::new(self.random(rng, depth - 1))),
            8 | 9 => Shape::Fixed(Box::new(self.random(rng, depth - 1)), 1 + rng.below(4)),
            _ => {
                let fields: Vec<Shape> = (0..=rng.below(4)).map(|_| self.random(rng, depth - 1)).collect();
                let id = self.structs;
                self.structs += 1;
                let list: Vec<String> = fields.iter().enumerate().map(|(i, f)| format!("f{i}: {}", f.name())).collect();
                writeln!(self.declared, "struct S{id} {{ {} }}", list.join(", ")).unwrap();
                Shape::Struct(id, fields)
            }
        }
    }
}

impl Shape {
    /// A random word type.
    pub fn word(rng: &mut Rng) -> Shape {
        let bits = 8 * *rng.pick(&[1, 2, 3, 5, 8, 9, 16, 20, 31, 32]);
        match rng.below(7) {
            0 | 1 => Shape::Word(format!("uint{bits}"), bits),
            2 | 3 => Shape::Word(format!("int{bits}"), bits),
            4 => Shape::Word(format!("bytes{}", bits / 8), bits),
            5 => Shape::Word("bool".to_owned(), 1),
            _ => Shape::Word("address".to_owned(), 160),
        }
    }

    /// The type as a program spells it.
    pub fn name(&self) -> String {
        match self {
            Shape::Word(name, _) => name.clone(),
            Shape::Text(name) => (*name).to_owned(),
            Shape::List(t) => format!("[{}]", t.name()),
            Shape::Fixed(t, len) => format!("[{}; {len}]", t.name()),
            Shape::Struct(id, _) => format!("S{id}"),
        }
    }

    fn is_dynamic(&self) -> bool {
        match self {
            Shape::Word(..) => false,
            Shape::Text(_) | Shape::List(_) => true,
            Shape::Fixed(t, _) => t.is_dynamic(),
            Shape::Struct(_, fields) => fields.iter().any(Shape::is_dynamic),
        }
    }

    /// A random way down, which may stop anywhere. Indexes of lists are sometimes out of range.
    fn path(&self, rng: &mut Rng) -> String {
        let stop = rng.below(4) == 0;
        match self {
            _ if stop => String::new(),
            Shape::Word(..) | Shape::Text(_) => String::new(),
            Shape::List(t) => format!("[{}]{}", rng.pick(&["0", "0", "0", "i % 2", "1"]), t.path(rng)),
            Shape::Fixed(t, len) => match rng.below(2) {
                0 => format!("[{}]{}", rng.below(*len), t.path(rng)),
                _ => format!("[i % {len}]{}", t.path(rng)),
            },
            Shape::Struct(_, fields) => {
                let i = rng.below(fields.len());
                format!(".f{i}{}", fields[i].path(rng))
            }
        }
    }

    fn encode(&self, rng: &mut Rng) -> Vec<u8> {
        match self {
            Shape::Word(name, bits) => {
                let value = match rng.below(3) {
                    0 => (BigUint::from(1u8) << *bits) - 1u8,
                    _ => rng.bits(*bits),
                };
                let ones = (BigUint::from(1u8) << 256u32) - 1u8;
                to_word(&match name.as_bytes()[0] {
                    b'b' if name != "bool" => value << (256 - bits),
                    b'i' if value.bit(*bits as u64 - 1) => value + (ones - ((BigUint::from(1u8) << *bits) - 1u8)),
                    _ => value,
                })
                .to_vec()
            }
            Shape::Text(_) => {
                let len: usize = *rng.pick(&[0, 3, 31, 32, 33, 70]);
                let mut out = to_word(&BigUint::from(len)).to_vec();
                out.extend((0..len).map(|_| rng.next() as u8));
                out.resize(out.len().next_multiple_of(32), 0);
                out
            }
            Shape::List(t) => {
                let len: usize = *rng.pick(&[0, 1, 2, 2, 3, 5]);
                [to_word(&BigUint::from(len)).to_vec(), tuple(&vec![(**t).clone(); len], rng)].concat()
            }
            Shape::Fixed(t, len) => tuple(&vec![(**t).clone(); *len], rng),
            Shape::Struct(_, fields) => tuple(fields, rng),
        }
    }
}

fn tuple(types: &[Shape], rng: &mut Rng) -> Vec<u8> {
    let parts: Vec<_> = types.iter().map(|t| (t.is_dynamic(), t.encode(rng))).collect();
    abi_tuple(&parts)
}

impl Shapes {
    pub fn random(rng: &mut Rng) -> Shapes {
        let mut types = Types::default();
        let (t, u) = (types.random(rng, 3), types.random(rng, 2));
        let paths: Vec<String> = (0..8).map(|_| t.path(rng)).collect();
        let [p, q, r, s, v, w, y, z] = &paths[..] else { unreachable!() };
        let (tn, un) = (t.name(), u.name());
        let source = format!(
            "{}error Bad(x: T, y: U);
interface IFuzz {{ fn give(x: T, y: U) external pure -> (T, U); fn fail(x: T, y: U, c: bool) external pure; }}
contract Fuzz layout packed {{
    storage pre: uint8; storage a: T; storage mid: uint16; storage b: U; storage list: [T];
    storage map: uint8 => T; storage named: string => U; storage post: uint8;
    event Seen(x: T indexed, y: U, z: U indexed);
    event Quiet(x: T, i: U indexed, n: uint8 indexed, y: U, z: T indexed) anonymous;
    fn set(x: T, y: U) external {{ pre = 1; a = x; mid = 2; b = y; post = 3; }}
    fn get() external view -> (T, uint8, U) {{ return (a, pre, b); }}
    fn wipe() external {{ delete a; delete b; }}
    fn add(x: T) external {{ list.push(x); list.push(); list.push(a); }}
    fn drop() external {{ list.pop(); }}
    fn all() external view -> ([T], uint256) {{ return (list, list.length); }}
    fn put(k: uint8, n: string, x: T, y: U) external {{ map[k % 3] = x; named[n] = y; }}
    fn read(k: uint8, n: string) external view -> (U, T) {{ return (named[n], map[k % 3]); }}
    fn shift(k: uint8) external {{ map[k % 2] = map[k % 3]; a = list[k % 3]; list[0] = a; }}
    fn part(i: uint256, x: T) external {{ a{p} = x{p}; list[i % 3]{q} = a{q}; map[1]{r} = list[0]{r}; }}
    fn erase(i: uint256) external {{ delete a{s}; delete list[0]{p}; }}
    fn log(x: T, y: U) external {{ emit Seen(x, y, y); emit Quiet(x, y, 9, y, x); emit Seen(a, b, b); }}
    fn fail(x: T, y: U, c: bool) external pure {{ if c {{ revert Bad(x, y); }} }}
    fn code(x: T, y: U) external pure -> (T, U, bytes, uint256) {{
        let d = abi.encode(y, x, uint8(7));
        let (v, w, z) = abi.decode(d, U, T, uint8);
        return (w, v, d, d.length + z);
    }}
    fn decoded(x: T, y: U) external pure -> (U, T) {{ return abi.decode(abi.encode(y, x), U, T); }}
    fn give(x: T, y: U) external pure -> (T, U) {{ return (x, y); }}
    fn passed(x: T, y: U) external view -> (T, U) {{ return IFuzz(this).give(x, y); }}
    fn caught(x: T, y: U) external view -> bytes {{
        try IFuzz(this).fail(x, y, true) {{ return \"\"; }} catch (why) {{ return why; }}
    }}
    fn one(x: T) external pure -> (T, bytes32) {{ let e = abi.decode(abi.encode(x), T); return (e, keccak256(abi.encode(e, e))); }}
    fn choose(c: bool, x: T, y: T, u: U) external pure -> (U, T, T) {{
        let mut m = c ? x : y;
        let k = m;
        m = c ? y : k;
        return (u, m, c ? k : x);
    }}
    fn lists(x: T, y: T, n: uint8) external pure -> ([T], [T; 2], [[T]], uint256) {{
        let mut l: [T] = [x; n % 4];
        let mut f: [T; 2] = [y, x];
        let g: [[T]] = [[x, y], l];
        if l.length > 1 {{ l[1] = y; l[0] = l[1]; f[1] = l[0]; }}
        return (l, f, g, g[1].length);
    }}
    fn alter(i: uint256, x: T, y: T) external pure -> (T, T, T, T) {{
        let mut m = x;
        let k = m;
        m{v} = y{v};
        let mut o = m;
        o{w} = k{w};
        m{y} = o{y};
        return (m, k, o, x);
    }}
    fn turn(mut x: T, y: U, i: uint256, o: T) internal pure -> (U, T) {{ x{z} = o{z}; return (y, x); }}
    fn calls(i: uint256, x: T, y: U, o: T) external pure -> (T, U, T) {{
        let (p, q) = turn(x, y, i, o);
        let (r, s) = turn(q, p, i, x);
        return (s, r, q);
    }}
    fn each(x: [T], i: uint256) external pure -> (uint256, T) {{
        let mut n: uint256 = 0;
        let mut last = x[0];
        for e in x {{ n += 1; last{v} = e{v}; }}
        return (n, last);
    }}
    fn copied(i: uint256, x: T) external -> (T, T) {{
        a = x;
        let mut m = a;
        m{q} = x{q};
        a{w} = m{w};
        list.push(m);
        return (m, list[list.length - 1]);
    }}
    fn swap(x: T) external -> T {{ let old = a; (a, map[2]) = (x, old); return old; }}
}}
",
            types.declared()
        );
        // `T` and `U` stand alone in the template, and no other name there is one letter in upper case.
        let source = replace_name(&replace_name(&source, "T", &tn), "U", &un);
        let word = |name: &str, bits| Shape::Word(name.to_owned(), bits);
        let (i, small, text) = (word("uint256", 256), word("uint8", 8), Shape::Text("string"));
        let list = Shape::List(Box::new(t.clone()));
        let t = || t.clone();
        let u = || u.clone();
        let entries = vec![
            ("set", vec![t(), u()]),
            ("get", vec![]),
            ("add", vec![t()]),
            ("wipe", vec![]),
            ("add", vec![t()]),
            ("all", vec![]),
            ("drop", vec![]),
            ("put", vec![small.clone(), text.clone(), t(), u()]),
            ("read", vec![small.clone(), text]),
            ("set", vec![t(), u()]),
            ("shift", vec![small.clone()]),
            ("part", vec![i.clone(), t()]),
            ("erase", vec![i.clone()]),
            ("log", vec![t(), u()]),
            ("fail", vec![t(), u(), word("bool", 1)]),
            ("code", vec![t(), u()]),
            ("decoded", vec![t(), u()]),
            ("passed", vec![t(), u()]),
            ("caught", vec![t(), u()]),
            ("one", vec![t()]),
            ("choose", vec![word("bool", 1), t(), t(), u()]),
            ("lists", vec![t(), t(), small]),
            ("alter", vec![i.clone(), t(), t()]),
            ("calls", vec![i.clone(), t(), u(), t()]),
            ("each", vec![list, i.clone()]),
            ("copied", vec![i, t()]),
            ("swap", vec![t()]),
        ];
        Shapes::new(source, entries.into_iter().map(|(name, types)| (name.to_owned(), types)).collect())
    }

    pub fn new(source: String, calls: Vec<(String, Vec<Shape>)>) -> Shapes {
        Shapes { source, calls }
    }

    /// The number of calls in a round.
    pub fn len(&self) -> usize {
        self.calls.len()
    }

    /// The entry point's name of call `i`, and random arguments for it.
    pub fn call(&self, i: usize, rng: &mut Rng) -> (&str, Vec<u8>) {
        let (name, types) = &self.calls[i];
        (name, tuple(types, rng))
    }
}

/// `text` with every whole word `name` replaced.
fn replace_name(text: &str, name: &str, with: &str) -> String {
    let mut out = String::new();
    let word = |c: Option<char>| c.is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
    let mut rest = text;
    while let Some(at) = rest.find(name) {
        let whole = !word(rest[..at].chars().next_back()) && !word(rest[at + name.len()..].chars().next());
        out += &rest[..at];
        out += if whole { with } else { name };
        rest = &rest[at + name.len()..];
    }
    out + rest
}
