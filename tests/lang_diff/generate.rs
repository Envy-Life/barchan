//! Random well-typed Barchan programs for the differential test.
//!
//! A program is a fixed set of types, storage fields and events, then random pure helpers, internal functions and
//! entry points. Loops run at most five times and nest twice, and recursion goes at most three calls deep, so every
//! call ends well within its gas.

mod calls;
mod expressions;

use std::collections::BTreeMap;
use std::ops::RangeInclusive;

use num_bigint::{BigInt, BigUint, Sign};

use barchan::lang::ir::{Program, Ty};

use crate::lang_common::{Rng, check_files, checked};
use crate::peer;

pub use calls::CHILD;

/// The types that every program shares. `S` is `Ty::Struct(0)`, `Q` is `Ty::Struct(1)` and `Mode` is `Ty::Enum(0)`.
const PRELUDE: &str = "enum Mode { Off, On, Auto }
struct S { a: uint8, b: int16, c: bytes4 }
struct Q { s: S, xs: [uint128; 3], m: Mode, f: [[int8; 2]; 2], on: bool }
fn flipped(mut q: Q) pure -> uint128 { q.xs[1] = ~q.xs[1]; return q.xs[1]; }
";

const STATE: &str = "    storage small: uint8;
    storage wide: int256;
    storage mode: Mode;
    storage tag: bytes4;
    storage total: uint256;
    storage by: uint16 => uint128;
    storage two: address => int8 => int136;
    immutable low: uint8;
    immutable kept: int136;
    immutable kind: Mode;
    immutable mark: bytes4;
    immutable top: uint256;
    event Seen(a: uint256, b: int16 indexed, c: bytes4);
    event Flag(m: Mode indexed, who: address indexed, ok: bool);
    event Tick(k: uint8);
    event Nothing();
    event Four(a: uint8, b: int256, c: address, d: bytes2);
    event Full(a: int8 indexed, b: bytes4 indexed, c: uint128 indexed, d: bool, e: int64, f: uint256);
    fn tick(k: uint8) internal -> uint8 { emit Tick(k); total = (total *% 31) +% k; return k; }
";

/// The storage places by type, with the types of their keys.
fn fields() -> Vec<(&'static str, Vec<Ty>, Ty)> {
    vec![
        ("small", vec![], Ty::Uint(8)),
        ("wide", vec![], Ty::Int(256)),
        ("mode", vec![], Ty::Enum(0)),
        ("tag", vec![], Ty::Bytes(4)),
        ("total", vec![], Ty::Uint(256)),
        ("by", vec![Ty::Uint(16)], Ty::Uint(128)),
        ("two", vec![Ty::Address, Ty::Int(8)], Ty::Int(136)),
    ]
}

/// The immutables by type.
fn immutables() -> Vec<(&'static str, Vec<Ty>, Ty)> {
    vec![
        ("low", vec![], Ty::Uint(8)),
        ("kept", vec![], Ty::Int(136)),
        ("kind", vec![], Ty::Enum(0)),
        ("mark", vec![], Ty::Bytes(4)),
        ("top", vec![], Ty::Uint(256)),
    ]
}

/// The fields of the events that every function may emit.
fn events() -> Vec<(&'static str, Vec<Ty>)> {
    let full = vec![Ty::Int(8), Ty::Bytes(4), Ty::Uint(128), Ty::Bool, Ty::Int(64), Ty::Uint(256)];
    vec![
        ("Seen", vec![Ty::Uint(256), Ty::Int(16), Ty::Bytes(4)]),
        ("Flag", vec![Ty::Enum(0), Ty::Address, Ty::Bool]),
        ("Nothing", vec![]),
        ("Four", vec![Ty::Uint(8), Ty::Int(256), Ty::Address, Ty::Bytes(2)]),
        ("Full", full),
    ]
}

const VARIANTS: [&str; 3] = ["Off", "On", "Auto"];

fn struct_fields(index: usize) -> Vec<(&'static str, Ty)> {
    let array = |ty: Ty, n| Ty::Array(Box::new(ty), n);
    match index {
        0 => vec![("a", Ty::Uint(8)), ("b", Ty::Int(16)), ("c", Ty::Bytes(4))],
        _ => vec![
            ("s", Ty::Struct(0)),
            ("xs", array(Ty::Uint(128), 3)),
            ("m", Ty::Enum(0)),
            ("f", array(array(Ty::Int(8), 2), 2)),
            ("on", Ty::Bool),
        ],
    }
}

/// Whether a generated entry point may take or give the type.
fn crosses(ty: &Ty) -> bool {
    ty.is_word() || ty.is_dynamic()
}

pub fn spell(ty: &Ty) -> String {
    match ty {
        Ty::Uint(n) => format!("uint{n}"),
        Ty::Int(n) => format!("int{n}"),
        Ty::Bool => "bool".to_owned(),
        Ty::Address => "address".to_owned(),
        Ty::Bytes(n) => format!("bytes{n}"),
        Ty::Enum(_) => "Mode".to_owned(),
        Ty::Struct(i) => ["S", "Q"][*i].to_owned(),
        Ty::Array(ty, n) => format!("[{}; {n}]", spell(ty)),
        Ty::DynBytes => "bytes".to_owned(),
        Ty::String => "string".to_owned(),
        Ty::Contract(_) | Ty::List(_) => unreachable!("not generated"),
        Ty::Unit | Ty::Tuple(_) | Ty::Map(..) => unreachable!("not a value type"),
    }
}

/// Every word type the programs use. The widths sit on and beside the byte, limb and word boundaries.
fn word_type(rng: &mut Rng) -> Ty {
    match rng.below(10) {
        0..4 => Ty::Uint(*rng.pick(&[8, 16, 64, 120, 128, 136, 160, 248, 256])),
        4..7 => Ty::Int(*rng.pick(&[8, 16, 64, 128, 136, 248, 256])),
        7 => Ty::Bytes(*rng.pick(&[1, 2, 4, 16, 20, 31, 32])),
        8 => Ty::Bool,
        _ => rng.pick(&[Ty::Address, Ty::Enum(0)]).clone(),
    }
}

/// A type that can cross a call.
fn entry_type(rng: &mut Rng) -> Ty {
    if rng.below(5) == 0 { rng.pick(&[Ty::DynBytes, Ty::String]).clone() } else { word_type(rng) }
}

fn any_type(rng: &mut Rng) -> Ty {
    let array = |ty: Ty, n| Ty::Array(Box::new(ty), n);
    match rng.below(19) {
        16 | 17 => Ty::DynBytes,
        18 => Ty::String,
        14 => array(Ty::Struct(1), 1 + rng.below(2)),
        15 => array(array(Ty::Struct(0), 2), 2),
        0 | 7 => Ty::Struct(0),
        1 | 8 => Ty::Struct(1),
        2 => array(Ty::Struct(0), 2),
        3 | 9 => array(word_type(rng), 1 + rng.below(4)),
        _ => word_type(rng),
    }
}

/// An integer of the type, usually near one of its boundaries or a limb's.
fn number(rng: &mut Rng, ty: &Ty) -> BigInt {
    let power = |bits: usize| BigInt::from(1) << bits;
    let (min, end) = match ty {
        Ty::Uint(n) => (BigInt::ZERO, power(usize::from(*n))),
        Ty::Int(n) => (-power(usize::from(*n) - 1), power(usize::from(*n) - 1)),
        other => unreachable!("{other:?} is not an integer"),
    };
    let near = rng.below(3) as i32;
    let n = match rng.below(8) {
        0..3 => BigInt::from(near),
        3 => &end - 1 - near,
        4 => &min + near,
        5 => power(*rng.pick(&[7, 8, 15, 64, 127, 128, 255])) - near,
        6 => BigInt::from(-1 - near),
        _ => BigInt::from_biguint(Sign::Plus, rng.bits(256)) >> rng.below(256),
    };
    if n >= min && n < end { n } else { BigInt::from(near) }
}

/// The ABI word of a random canonical value.
pub fn argument(rng: &mut Rng, ty: &Ty) -> BigUint {
    match ty {
        Ty::Uint(_) | Ty::Int(_) => {
            let n = number(rng, ty);
            let n = if n.sign() == Sign::Minus { n + (BigInt::from(1) << 256) } else { n };
            n.to_biguint().expect("not negative")
        }
        Ty::Bool => BigUint::from(rng.below(2)),
        Ty::Address => rng.bits(160),
        Ty::Bytes(n) => rng.bits(usize::from(*n) * 8) << (256 - usize::from(*n) * 8),
        Ty::Enum(_) => BigUint::from(rng.below(VARIANTS.len())),
        _ => unreachable!("not a word type"),
    }
}

/// The fewest locals of a wide function. The EVM reaches 16 words.
const WIDE: usize = 17;

/// An entry point.
#[derive(Clone)]
pub struct Entry {
    pub name: String,
    pub params: Vec<Ty>,
    results: Vec<Ty>,
    pub payable: bool,
}

pub struct Generated {
    pub source: String,
    /// The constructor's parameter types.
    pub constructor: Vec<Ty>,
    pub payable_constructor: bool,
    pub entries: Vec<Entry>,
    /// How often each shape in `SHAPES` occurs.
    pub shapes: BTreeMap<&'static str, usize>,
}

impl Generated {
    pub fn check(&self) -> Result<Program, String> {
        check_files(&[("contract.barchan", &self.source), ("child.barchan", CHILD)])
    }

    /// The child as a program of its own.
    pub fn child(&self) -> Result<Program, String> {
        checked(CHILD)
    }
}

/// Shapes that lowering treats specially, or that once went wrong. The test checks that all of them occur.
pub const SHAPES: [&str; 36] = [
    // Once ran both arms of an `if`.
    "a wide function changes a condition that it tests",
    "a function calls itself",
    "two functions call each other",
    "arguments in memory",
    "a function without a result",
    "a call as a statement",
    "results assigned to places",
    "results returned directly",
    "a part of a value in no place",
    "a loop condition with effects",
    "an entry read and written",
    "an entry whose key changes",
    "a copy whose source changes",
    "an argument that its function changes",
    "an encoding",
    "a packed encoding",
    "a decoding",
    "a hash",
    "a recovered signer",
    "a read of the sent value",
    "a read of the block",
    "a revert with data",
    "a condition whose failure has data",
    "a payable entry point",
    "a receive function",
    "a fallback function",
    "a call of the contract itself",
    "a call of the peer",
    "a call of an address without code",
    "a callback through the peer",
    "a try statement",
    "a low-level call",
    "a delegated call",
    "a static call that may write",
    "a creation",
    "a creation with a salt",
];

struct Callable {
    name: String,
    /// The first is the guard, a `uint8`, if the function may call itself. Only a guard above 0 modulo 3 does.
    params: Vec<Ty>,
    results: Vec<Ty>,
    pure_fn: bool,
    guarded: bool,
}

struct Var {
    name: String,
    ty: Ty,
    mutable: bool,
}

struct Gen<'r> {
    rng: &'r mut Rng,
    callables: Vec<Callable>,
    scope: Vec<Var>,
    /// The function being generated may touch no state.
    /// Inside `receive`, which has no `msg.data`.
    in_receive: bool,
    pure_fn: bool,
    /// The constructor, which alone assigns immutables.
    in_constructor: bool,
    /// The function may read `this`. The constructor may not: a failed creation has no address to compare with.
    reads_this: bool,
    /// The function may read `msg.value`: a payable entry point, or an internal function.
    reads_value: bool,
    /// The function may name the contract's own errors.
    in_contract: bool,
    /// The function may call other contracts, and entry points of this one.
    calls_out: bool,
    calls_this: bool,
    /// The entry points so far.
    entries: Vec<Entry>,
    results: Vec<Ty>,
    /// The function starts with `WIDE` locals or more, so its words live in memory.
    wide: bool,
    loops: usize,
    /// The index of the function under construction. It may call the ones before it.
    current: usize,
    /// The functions it may call, itself included, that may call it back, and how many such calls it may still have.
    cycle: Vec<usize>,
    cycle_calls: usize,
    /// How many expressions enclose the next one.
    nesting: usize,
    shapes: BTreeMap<&'static str, usize>,
    names: usize,
    out: String,
    indent: usize,
}

/// Whether a line of a body assigns to storage. Locals are named `v0`, `v1` and so on.
fn writes_storage(line: &str) -> bool {
    let line = line.trim_start();
    let first = line.split(|c: char| !c.is_alphanumeric()).find(|word| !word.is_empty()).unwrap_or("");
    let assigned = line.split("= ").next().unwrap_or("");
    !["let", "if", "while", "for", "return", "require", "assert", "emit", "try", "else"].contains(&first)
        && line.contains("= ")
        && fields().iter().any(|(name, ..)| assigned.split(|c: char| !c.is_alphanumeric()).any(|word| word == *name))
}

/// Makes each function that assigns to storage log first. A write fails in a static call, but solc's optimizer drops one
/// that stores the value already there, and the failure with it. It keeps every log. Solidity code behaves alike.
fn log_before_writes(source: &str) -> String {
    let mut out = String::new();
    // The header of the function being read, and its body so far.
    let mut open: Option<(&str, String)> = None;
    for line in source.split_inclusive('\n') {
        let starts = ["    fn ", "    receive(", "    fallback("].iter().any(|start| line.starts_with(start));
        match &mut open {
            None if starts && line.ends_with("{\n") => open = Some((line, String::new())),
            None => out.push_str(line),
            Some((header, body)) => {
                body.push_str(line);
                if line == "    }\n" {
                    let log = if body.lines().any(writes_storage) { "        emit Nothing();\n" } else { "" };
                    out.extend([*header, log, body]);
                    open = None;
                }
            }
        }
    }
    assert!(open.is_none(), "a function does not end");
    out
}

pub fn program(rng: &mut Rng, entries: usize) -> Generated {
    let mut g = Gen {
        rng,
        callables: vec![],
        scope: vec![],
        pure_fn: true,
        in_receive: false,
        in_constructor: false,
        reads_this: true,
        reads_value: false,
        in_contract: false,
        calls_out: false,
        calls_this: false,
        entries: vec![],
        results: vec![],
        wide: false,
        loops: 0,
        current: 0,
        cycle: vec![],
        cycle_calls: 0,
        nesting: 0,
        shapes: BTreeMap::new(),
        names: 0,
        out: calls::prelude() + PRELUDE,
        indent: 0,
    };
    // Known from the start, since the two of a pair may call each other.
    for name in ["h0", "h1", "h2", "h3", "g0", "g1"] {
        let guarded = g.chance(60);
        let mut params = g.types(any_type, 0..=3, 4..=10);
        if guarded {
            params.insert(0, Ty::Uint(8));
        }
        let results = g.results(any_type);
        g.callables.push(Callable { name: name.to_owned(), params, results, pure_fn: name.starts_with('h'), guarded });
    }
    for i in 0..4 {
        g.function(i, "pure");
    }
    g.out.push_str("contract Fuzz layout whole {\n");
    g.out.push_str(STATE);
    g.out.push_str(calls::ERRORS);
    g.indent = 1;
    g.in_contract = true;
    // Before the internal functions, which may read `this`.
    (g.current, g.cycle) = (4, vec![]);
    let (constructor, payable_constructor) = g.constructor();
    g.special_functions();
    (g.calls_out, g.reads_value) = (true, true);
    for i in 4..6 {
        g.function(i, "internal");
    }
    g.calls_this = true;
    for i in 0..entries {
        let name = format!("f{i}");
        let (params, results) = (g.types(entry_type, 0..=3, 4..=10), g.results(entry_type));
        let pure_fn = g.chance(10);
        let payable = !pure_fn && g.chance(35);
        let mutability = match (pure_fn, payable) {
            (true, _) => "external pure",
            (_, true) => {
                g.count("a payable entry point");
                "external payable"
            }
            _ => "external",
        };
        g.reads_value = payable;
        g.callables.push(Callable { name: name.clone(), params, results, pure_fn, guarded: false });
        g.function(6, mutability);
        let f = g.callables.pop().expect("just pushed");
        g.entries.push(Entry { name, params: f.params, results: f.results, payable });
    }
    g.out.push_str("}\n");
    Generated {
        source: log_before_writes(&g.out),
        constructor,
        payable_constructor,
        entries: g.entries,
        shapes: g.shapes,
    }
}

impl Gen<'_> {
    fn chance(&mut self, percent: usize) -> bool {
        self.rng.below(100) < percent
    }

    fn fresh(&mut self) -> String {
        self.names += 1;
        format!("v{}", self.names)
    }

    fn line(&mut self, text: &str) {
        self.out.push_str(&"    ".repeat(self.indent));
        self.out.push_str(text);
        self.out.push('\n');
    }

    fn count(&mut self, shape: &'static str) {
        assert!(SHAPES.contains(&shape), "{shape} is not listed");
        *self.shapes.entry(shape).or_default() += 1;
    }

    /// Mostly a `few` types, sometimes `many`.
    fn types(&mut self, one: fn(&mut Rng) -> Ty, few: RangeInclusive<usize>, many: RangeInclusive<usize>) -> Vec<Ty> {
        let range = if self.chance(25) { many } else { few };
        let count = range.start() + self.rng.below(range.end() - range.start() + 1);
        (0..count).map(|_| one(self.rng)).collect()
    }

    /// A new function's results. Some are those of another function, so that it can return a call of that one.
    fn results(&mut self, one: fn(&mut Rng) -> Ty) -> Vec<Ty> {
        // An entry point's results all cross a call. Those of an internal function may.
        let cross = crosses(&one(self.rng));
        let several = |f: &&Callable| f.results.len() > 1 && (!cross || f.results.iter().all(crosses));
        let others: Vec<Vec<Ty>> = self.callables.iter().filter(several).map(|f| f.results.clone()).collect();
        if !others.is_empty() && self.chance(40) {
            self.rng.pick(&others).clone()
        } else {
            self.types(one, 0..=2, 3..=5)
        }
    }

    /// Generates function `i` of `callables`.
    fn function(&mut self, i: usize, qualifiers: &str) {
        let Callable { name, params, results, pure_fn, guarded } = &self.callables[i];
        let (name, params, guarded) = (name.clone(), params.clone(), *guarded);
        (self.current, self.pure_fn, self.results) = (i, *pure_fn, results.clone());
        self.cycle.clear();
        if guarded {
            // Functions pair up, so no other cycle exists. Two guarded ones may call each other.
            self.cycle = [i, i ^ 1].into_iter().filter(|j| self.callables[*j].guarded).collect();
        }
        let mut spelled = self.bind_params(&params);
        if guarded {
            self.scope[0].mutable = false;
            spelled = spelled.trim_start_matches("mut ").to_owned();
        }
        let results: Vec<String> = self.results.iter().map(spell).collect();
        let results = match results.as_slice() {
            [] => {
                self.count("a function without a result");
                String::new()
            }
            [one] => format!(" -> {one}"),
            many => format!(" -> ({})", many.join(", ")),
        };
        self.line(&format!("fn {name}({spelled}) {qualifiers}{results} {{"));
        self.wide = self.chance(12);
        if self.wide {
            self.indent += 1;
            for _ in 0..WIDE + self.rng.below(4) {
                let ty = word_type(self.rng);
                self.bind(&ty, 0);
            }
            self.flip();
            self.indent -= 1;
        }
        let count = 2 + self.rng.below(4);
        self.statements(count);
        self.indent += 1;
        if guarded {
            self.recurse();
        }
        self.return_values();
        self.indent -= 1;
        self.line("}");
    }

    /// Calls along the function's cycle while its guard is above 0. The guard falls with each call.
    fn recurse(&mut self) {
        self.line(&format!("if {} % 3 > 0 {{", self.scope[0].name));
        self.cycle_calls = 2;
        let outer = self.scope.len();
        let to = *self.rng.pick(&self.cycle);
        self.indent += 1;
        self.use_results(to);
        self.indent -= 1;
        self.statements(1);
        self.leave();
        self.cycle_calls = 0;
        self.scope.truncate(outer);
        self.line("}");
    }

    /// Starts a function's scope with its parameters, and spells them.
    fn bind_params(&mut self, params: &[Ty]) -> String {
        self.scope.clear();
        let mut spelled = vec![];
        for ty in params {
            let name = self.fresh();
            let mutable = self.chance(40);
            spelled.push(format!("{}{name}: {}", if mutable { "mut " } else { "" }, spell(ty)));
            self.scope.push(Var { name, ty: ty.clone(), mutable });
        }
        spelled.join(", ")
    }

    fn constructor(&mut self) -> (Vec<Ty>, bool) {
        let params = vec![word_type(self.rng), entry_type(self.rng)];
        let payable = self.chance(50);
        self.reads_value = payable;
        self.results.clear();
        self.pure_fn = false;
        (self.reads_this, self.in_constructor) = (false, true);
        self.wide = false;
        let spelled = self.bind_params(&params);
        self.line(&format!("constructor({spelled}){} {{", if payable { " payable" } else { "" }));
        self.statements(4);
        self.line("}");
        (self.reads_this, self.in_constructor) = (true, false);
        (params, payable)
    }

    /// Generates statements one level deeper. The caller drops the names they bind with `scoped`.
    fn statements(&mut self, count: usize) {
        self.indent += 1;
        for _ in 0..count {
            self.statement();
        }
        self.indent -= 1;
    }

    fn scoped(&mut self, count: usize) {
        let outer = self.scope.len();
        self.statements(count);
        self.scope.truncate(outer);
    }

    fn return_values(&mut self) {
        let types = self.results.clone();
        if types.is_empty() {
            self.line("return;");
            return;
        }
        let same = self.callable(|results| results == types);
        if types.len() > 1 && !same.is_empty() && self.chance(60) {
            self.count("results returned directly");
            let i = *self.rng.pick(&same);
            let call = self.call(i, 1);
            self.line(&format!("return {call};"));
            return;
        }
        let values: Vec<String> = types.iter().map(|ty| self.expr(ty, 2)).collect();
        let values = if values.len() == 1 { values[0].clone() } else { format!("({})", values.join(", ")) };
        self.line(&format!("return {values};"));
    }

    fn statement(&mut self) {
        match self.rng.below(100) {
            0..4 => return self.flip(),
            4..10 => return self.change_copied(),
            10..25 => return self.external(),
            _ => {}
        }
        match self.rng.below(20) {
            0..5 => {
                let ty = any_type(self.rng);
                self.bind(&ty, 3);
            }
            5..9 => {
                let ty = any_type(self.rng);
                if let Some(place) = self.place(&ty, true) {
                    let value = self.expr(&ty, 3);
                    self.line(&format!("{place} = {value};"));
                }
            }
            9..11 => self.compound_assignment(),
            11 => self.swap(),
            12 => {
                let functions = self.callable(|_| true);
                if !functions.is_empty() {
                    let i = *self.rng.pick(&functions);
                    self.use_results(i);
                }
            }
            13..15 => {
                let cond = self.expr(&Ty::Bool, 2);
                self.line(&format!("if {cond} {{"));
                self.scoped(2);
                self.leave();
                if self.chance(50) {
                    self.line("} else {");
                    self.scoped(1);
                }
                self.line("}");
            }
            15..17 if self.loops < 2 => self.a_loop(),
            17 => {
                // Mostly true, so that later statements usually run.
                let cond = self.expr(&Ty::Bool, 1);
                let check = *self.rng.pick(&["require", "assert"]);
                let key = self.expr(&Ty::Uint(8), 1);
                let cond = format!("{cond} || ({key} != 7)");
                if self.chance(40) {
                    self.require_with_data(&cond);
                } else {
                    self.line(&format!("{check}({cond});"));
                }
            }
            _ if !self.pure_fn => self.effect(),
            _ => {}
        }
    }

    fn bind(&mut self, ty: &Ty, depth: usize) {
        let value = self.expr(ty, depth);
        let name = self.fresh();
        let mutable = self.chance(70);
        self.line(&format!("let {}{name}: {} = {value};", if mutable { "mut " } else { "" }, spell(ty)));
        self.scope.push(Var { name, ty: ty.clone(), mutable });
    }

    /// An `if`, or an `else if` chain, whose arms change the local it tests. Its arms count themselves and an
    /// assertion follows, so running two of them, or none, changes the outcome of the call.
    fn flip(&mut self) {
        let (name, count) = (self.fresh(), self.fresh());
        let (ty, path) = match self.rng.below(4) {
            0 => (Ty::Array(Box::new(Ty::Bool), 2), format!("{name}[{}]", self.rng.below(2))),
            1 => (Ty::Struct(1), format!("{name}.on")),
            _ => (Ty::Bool, name.clone()),
        };
        let value = self.expr(&ty, 1);
        self.line(&format!("let mut {name}: {} = {value};", spell(&ty)));
        self.line(&format!("let mut {count}: uint8 = 0;"));
        self.scope.push(Var { name, ty, mutable: true });
        let chain = self.chance(40);
        if chain {
            let first = self.expr(&Ty::Bool, 1);
            self.line(&format!("if {first} {{"));
            self.flip_arm(&path, &count);
            self.line(&format!("}} else if {path} {{"));
        } else {
            self.line(&format!("if {path} {{"));
        }
        self.flip_arm(&path, &count);
        self.line("} else {");
        self.flip_arm(&path, &count);
        self.line("}");
        self.line(&format!("assert({count} == 1);"));
        if self.wide {
            self.count("a wide function changes a condition that it tests");
        }
    }

    /// Copies a struct or array, changes a part of the original and checks the copy.
    fn change_copied(&mut self) {
        let (ty, path, part) = match self.rng.below(3) {
            0 => (Ty::Struct(0), ".a", Ty::Uint(8)),
            1 => (Ty::Struct(1), ".xs[1]", Ty::Uint(128)),
            _ => (Ty::Array(Box::new(Ty::Struct(1)), 2), "[1].s.b", Ty::Int(16)),
        };
        let [source, copy, old] = [(); 3].map(|()| self.fresh());
        let value = self.expr(&ty, 1);
        self.line(&format!("let mut {source}: {} = {value};", spell(&ty)));
        self.line(&format!("let {copy} = {source};"));
        self.line(&format!("let {old} = {source}{path};"));
        if ty == Ty::Struct(1) {
            // The function changes its own copy.
            self.count("an argument that its function changes");
            self.line(&format!("assert(flipped({source}) == ~{old});"));
            self.line(&format!("assert({source}{path} == {old});"));
        }
        self.line(&format!("{source}{path} = ~{old};"));
        self.line(&format!("assert({copy}{path} == {old} && {source}{path} != {old});"));
        self.count("a copy whose source changes");
        self.scope.push(Var { name: source, ty: ty.clone(), mutable: true });
        self.scope.push(Var { name: copy, ty, mutable: false });
        self.scope.push(Var { name: old, ty: part, mutable: false });
    }

    fn flip_arm(&mut self, path: &str, count: &str) {
        self.indent += 1;
        self.line(&format!("{path} = !{path};"));
        self.line(&format!("{count} += 1;"));
        self.indent -= 1;
        if self.chance(40) {
            self.scoped(1);
        }
    }

    /// Sometimes ends the enclosing block early.
    fn leave(&mut self) {
        self.indent += 1;
        match self.rng.below(12) {
            0 => self.return_values(),
            1 if self.chance(50) => self.line("revert();"),
            1 => self.fail(),
            2..4 if self.loops > 0 => self.line("break;"),
            4..6 if self.loops > 0 => self.line("continue;"),
            _ => {}
        }
        self.indent -= 1;
    }

    fn compound_assignment(&mut self) {
        let ty = self.integer();
        let Some(place) = self.place(&ty, true) else { return };
        let op = *self.rng.pick(&["+", "-", "*", "/", "%", "+%", "-%", "*%", "/%", "&", "|", "^", "<<", ">>"]);
        let value = match op {
            "<<" | ">>" => self.amount(2),
            "/" | "%" | "/%" => self.divisor(&ty, 2),
            _ => self.expr(&ty, 2),
        };
        self.line(&format!("{place} {op}= {value};"));
    }

    fn swap(&mut self) {
        let (a, b) = (any_type(self.rng), any_type(self.rng));
        let (Some(x), Some(y)) = (self.place(&a, true), self.place(&b, true)) else { return };
        let (p, q) = (self.expr(&a, 2), self.expr(&b, 2));
        self.line(&format!("({x}, {y}) = ({p}, {q});"));
    }

    /// Calls function `i` in a statement of its own: for its effects, into places or into new locals.
    fn use_results(&mut self, i: usize) {
        let results = self.callables[i].results.clone();
        let way = self.rng.below(if results.is_empty() { 1 } else { 5 });
        if way == 0 {
            self.count("a call as a statement");
            let call = self.call(i, 2);
            self.line(&format!("{call};"));
        } else if way < 3 {
            let place = |g: &mut Self, ty: &Ty| if g.chance(80) { g.place(ty, true) } else { None };
            let places: Vec<Option<String>> = results.iter().map(|ty| place(self, ty)).collect();
            let call = self.call(i, 2);
            if places.iter().all(Option::is_none) {
                self.line(&format!("{call};"));
                return;
            }
            self.count("results assigned to places");
            let places: Vec<String> = places.into_iter().map(|p| p.unwrap_or("_".to_owned())).collect();
            let places = if places.len() == 1 { places[0].clone() } else { format!("({})", places.join(", ")) };
            self.line(&format!("{places} = {call};"));
        } else {
            let call = self.call(i, 2);
            let mut names = vec![];
            for ty in results {
                if !names.is_empty() && self.chance(20) {
                    names.push("_".to_owned());
                    continue;
                }
                let (name, mutable) = (self.fresh(), self.chance(50));
                names.push(format!("{}{name}", if mutable { "mut " } else { "" }));
                self.scope.push(Var { name, ty, mutable });
            }
            let names = if names.len() == 1 { names[0].clone() } else { format!("({})", names.join(", ")) };
            self.line(&format!("let {names} = {call};"));
        }
    }

    fn a_loop(&mut self) {
        let outer = self.scope.len();
        let name = self.fresh();
        match self.rng.below(4) {
            0 => {
                let ty = Ty::Array(Box::new(self.element_type()), 1 + self.rng.below(3));
                let array = self.expr(&ty, 2);
                self.line(&format!("for {name} in {array} {{"));
                let Ty::Array(element, _) = ty else { unreachable!() };
                self.scope.push(Var { name, ty: *element, mutable: false });
            }
            1 => {
                // A range that ends at the type's maximum.
                let ty = Ty::Uint(*self.rng.pick(&[8, 64, 128, 256]));
                let from = self.expr(&ty, 1);
                let spelled = spell(&ty);
                self.line(&format!("for {name} in ({spelled}.max - ({from} % 5))..{spelled}.max {{"));
                self.scope.push(Var { name, ty, mutable: false });
            }
            2 => {
                let count = self.expr(&Ty::Uint(8), 1);
                self.line(&format!("let mut {name}: uint8 = {count} % 5;"));
                // The last test of the count runs what comes before it, and not what comes after.
                let also = if !self.pure_fn && self.chance(60) {
                    format!("tick({name}) < {}", self.expr(&Ty::Uint(8), 1))
                } else {
                    self.expr(&Ty::Bool, 1)
                };
                let cond = match self.rng.below(3) {
                    0 => format!("{name} > 0"),
                    1 => format!("{name} > 0 && ({also})"),
                    _ => format!("(({also}) || true) && {name} > 0"),
                };
                if cond.contains("tick(") {
                    self.count("a loop condition with effects");
                }
                self.line(&format!("while {cond} {{"));
                self.indent += 1;
                self.line(&format!("{name} -= 1;"));
                self.indent -= 1;
                // Readable in the body, but not assignable, or the loop might not end.
                self.scope.push(Var { name, ty: Ty::Uint(8), mutable: false });
            }
            _ => {
                let ty = Ty::Uint(*self.rng.pick(&[8, 16, 136, 256]));
                let (from, to) = (self.expr(&ty, 1), self.expr(&ty, 1));
                self.line(&format!("for {name} in ({from} % 3)..({to} % 5) {{"));
                self.scope.push(Var { name, ty, mutable: false });
            }
        }
        self.loops += 1;
        self.scoped(2);
        self.leave();
        self.loops -= 1;
        self.line("}");
        self.scope.truncate(outer);
    }

    /// The places outside of the function that it may assign, or else read.
    fn state(&self, assign: bool) -> Vec<(&'static str, Vec<Ty>, Ty)> {
        let mut places = fields();
        if self.in_constructor || !assign {
            places.extend(immutables());
        }
        places
    }

    /// A store or an event.
    fn effect(&mut self) {
        match self.rng.below(10) {
            0 | 1 => {
                // Every part logs, so the logs show the order of the value and the keys.
                let op = *self.rng.pick(&["", "", "+", "+%", "^"]);
                let [a, b] = [(); 2].map(|()| self.expr(&Ty::Uint(8), 1));
                self.line(&format!("by[tick({a})] {op}= tick({b});"));
            }
            2..5 => {
                let (name, fields) = self.rng.pick(&events()).clone();
                let args: Vec<String> = fields.iter().map(|ty| self.expr(ty, 2)).collect();
                self.line(&format!("emit {name}({});", args.join(", ")));
            }
            5 | 6 => self.reuse_entry(),
            _ => {
                let places = self.state(true);
                let (name, keys, ty) = self.rng.pick(&places).clone();
                let value = self.expr(&ty, 2);
                let place = self.field(name, &keys);
                self.line(&format!("{place} = {value};"));
            }
        }
    }

    /// An assignment that reads and writes the same mapping entry, or two whose key changes between.
    fn reuse_entry(&mut self) {
        let (key, other) = (self.fresh(), self.fresh());
        let [a, b] = [(); 2].map(|()| self.expr(&Ty::Uint(8), 1));
        let value = self.expr(&Ty::Uint(8), 1);
        self.line(&format!("let mut {key}: uint16 = {a} % 4;"));
        self.line(&format!("let {other}: uint16 = {b} % 4;"));
        match self.rng.below(3) {
            0 => {
                self.count("an entry read and written");
                self.line(&format!("by[{other}] = by[{other}] /% 2 +% {value};"));
            }
            1 => {
                self.count("an entry read and written");
                self.line(&format!("(by[{key}], by[{other}]) = (by[{other}], by[{key}] +% {value});"));
            }
            _ => {
                // The first target is the key of the second.
                self.count("an entry whose key changes");
                self.line(&format!("({key}, by[{key}]) = ({other}, by[{key}] +% {value} +% 1);"));
            }
        }
        self.scope.push(Var { name: key, ty: Ty::Uint(16), mutable: true });
        self.scope.push(Var { name: other, ty: Ty::Uint(16), mutable: false });
    }
}
