//! A small interpreter for the Yul that contract plans lower to.
//!
//! It runs one code block on 256-bit words and records every effect in order. What the block cannot decide itself
//! (storage it did not write, the answer of a called contract) comes from a `World`, so that two versions of a
//! contract can meet the same one. A construct it does not know panics.

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use barchan::codegen::abi::keccak256;
use num_bigint::BigUint;

/// What the code sees of the chain.
pub struct World<'a> {
    pub calldata: &'a [u8],
    /// ABI words that follow the creation code.
    pub arguments: &'a [u8],
    pub caller: BigUint,
    pub this: BigUint,
    /// The initial word of a storage slot.
    pub storage: &'a dyn Fn(&BigUint) -> BigUint,
    /// Success and return data of the `n`th external call.
    pub answer: &'a dyn Fn(usize) -> (bool, Vec<u8>),
    /// Whether an address has code.
    pub has_code: &'a dyn Fn(&BigUint) -> bool,
}

/// How a run ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Run {
    pub returned: bool,
    pub data: Vec<u8>,
    /// Every storage write, log and external call, in order. A failed run keeps the ones it made, so that a
    /// check moved past one is seen.
    pub effects: Vec<Effect>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Effect {
    Write(BigUint, BigUint),
    Log(Vec<BigUint>, Vec<u8>),
    Call { to: BigUint, value: BigUint, data: Vec<u8> },
}

#[derive(Debug, Clone)]
pub enum Expr {
    Word(BigUint),
    Name(String),
    /// The name of a data object.
    Text,
    Call(String, Vec<Expr>),
}

#[derive(Debug, Clone)]
enum Stmt {
    Set(Vec<String>, Expr),
    Do(Expr),
    If(Expr, Vec<Stmt>),
    Switch(Expr, Vec<(Option<BigUint>, Vec<Stmt>)>),
    Leave,
}

#[derive(Debug)]
struct Function {
    params: Vec<String>,
    results: Vec<String>,
    body: Vec<Stmt>,
}

/// One `code` block.
pub struct Code {
    body: Vec<Stmt>,
    functions: HashMap<String, Rc<Function>>,
}

/// The creation and runtime code of a contract's Yul.
pub fn parse(yul: &str) -> (Code, Code) {
    let mut p = Parser { tokens: tokens(yul), at: 0 };
    p.expect("object");
    p.next();
    p.expect("{");
    let creation = p.code();
    p.expect("object");
    p.next();
    p.expect("{");
    let runtime = p.code();
    (creation, runtime)
}

fn tokens(yul: &str) -> Vec<String> {
    let mut out = vec![];
    for line in yul.lines() {
        let line = line.split("//").next().unwrap();
        let mut rest = line.trim_start();
        while let Some(first) = rest.chars().next() {
            let n = match first {
                '"' => rest[1..].find('"').unwrap() + 2,
                ':' | '-' => 2,
                c if c.is_ascii_alphanumeric() || c == '_' => {
                    rest.find(|c: char| !c.is_ascii_alphanumeric() && c != '_').unwrap_or(rest.len())
                }
                _ => 1,
            };
            out.push(rest[..n].to_owned());
            rest = rest[n..].trim_start();
        }
    }
    out
}

fn number(token: &str) -> Option<BigUint> {
    match token.strip_prefix("0x") {
        Some(hex) => BigUint::parse_bytes(hex.as_bytes(), 16),
        None => token.parse().ok(),
    }
}

struct Parser {
    tokens: Vec<String>,
    at: usize,
}

impl Parser {
    fn peek(&self) -> &str {
        &self.tokens[self.at]
    }

    fn next(&mut self) -> String {
        self.at += 1;
        self.tokens[self.at - 1].clone()
    }

    fn eat(&mut self, token: &str) -> bool {
        let found = self.peek() == token;
        self.at += usize::from(found);
        found
    }

    fn expect(&mut self, token: &str) {
        let context =
            || self.tokens[self.at.saturating_sub(8)..].iter().take(16).cloned().collect::<Vec<_>>().join(" ");
        assert!(self.peek() == token, "expected `{token}` in `{}`", context());
        self.at += 1;
    }

    fn code(&mut self) -> Code {
        self.expect("code");
        let mut functions = HashMap::new();
        let body = self.block(&mut functions);
        Code { body, functions }
    }

    fn block(&mut self, functions: &mut HashMap<String, Rc<Function>>) -> Vec<Stmt> {
        self.expect("{");
        let mut out = vec![];
        while !self.eat("}") {
            match self.next().as_str() {
                "function" => {
                    let name = self.next();
                    self.expect("(");
                    let params = self.names(")");
                    let results = if self.eat("->") { self.names("{") } else { vec![] };
                    if !results.is_empty() {
                        self.at -= 1;
                    }
                    let body = self.block(functions);
                    functions.insert(name, Rc::new(Function { params, results, body }));
                }
                "let" => {
                    let names = self.targets();
                    let value = if self.eat(":=") { self.expr() } else { Expr::Word(BigUint::ZERO) };
                    out.push(Stmt::Set(names, value));
                }
                "if" => {
                    let condition = self.expr();
                    out.push(Stmt::If(condition, self.block(functions)));
                }
                "switch" => {
                    let value = self.expr();
                    let mut arms = vec![];
                    loop {
                        if self.eat("case") {
                            let case = number(&self.next()).expect("a number");
                            arms.push((Some(case), self.block(functions)));
                        } else if self.eat("default") {
                            arms.push((None, self.block(functions)));
                        } else {
                            break;
                        }
                    }
                    out.push(Stmt::Switch(value, arms));
                }
                "leave" => out.push(Stmt::Leave),
                "{" => {
                    self.at -= 1;
                    out.push(Stmt::If(Expr::Word(1u8.into()), self.block(functions)));
                }
                _ => {
                    self.at -= 1;
                    if self.tokens[self.at + 1] == "(" {
                        out.push(Stmt::Do(self.expr()));
                    } else {
                        let names = self.targets();
                        self.expect(":=");
                        out.push(Stmt::Set(names, self.expr()));
                    }
                }
            }
        }
        out
    }

    /// Names separated by commas, up to and with `end`.
    fn names(&mut self, end: &str) -> Vec<String> {
        let mut out = vec![];
        while !self.eat(end) {
            out.push(self.next());
            self.eat(",");
        }
        out
    }

    fn targets(&mut self) -> Vec<String> {
        let mut out = vec![self.next()];
        while self.eat(",") {
            out.push(self.next());
        }
        out
    }

    fn expr(&mut self) -> Expr {
        let token = self.next();
        if let Some(n) = number(&token) {
            return Expr::Word(n);
        }
        if token.starts_with('"') {
            return Expr::Text;
        }
        if !self.eat("(") {
            return Expr::Name(token);
        }
        let mut args = vec![];
        while !self.eat(")") {
            args.push(self.expr());
            self.eat(",");
        }
        Expr::Call(token, args)
    }
}

/// Why a block stopped early.
enum Stop {
    Leave,
    End { returned: bool, data: Vec<u8> },
}

type Env = HashMap<String, BigUint>;

struct Machine<'a> {
    code: &'a Code,
    world: &'a World<'a>,
    memory: Vec<u8>,
    storage: BTreeMap<BigUint, BigUint>,
    returndata: Vec<u8>,
    calls: usize,
    effects: Vec<Effect>,
}

/// The offset of the runtime in the creation code and its size, which only have to be consistent.
const RUNTIME: (u32, u32) = (1000, 500);

impl Code {
    pub fn run(&self, world: &World<'_>) -> Run {
        let mut m = Machine {
            code: self,
            world,
            memory: vec![0; 256],
            storage: BTreeMap::new(),
            returndata: vec![],
            calls: 0,
            effects: vec![],
        };
        let (returned, data) = match m.block(&self.body, &mut Env::new()) {
            Err(Stop::End { returned, data }) => (returned, data),
            _ => (true, vec![]),
        };
        Run { returned, data, effects: m.effects }
    }
}

fn wrap(n: BigUint) -> BigUint {
    n % (BigUint::from(1u8) << 256)
}

fn small(n: &BigUint) -> usize {
    n.try_into().expect("a small number")
}

fn bytes(n: &BigUint) -> [u8; 32] {
    let raw = n.to_bytes_be();
    let mut out = [0; 32];
    out[32 - raw.len()..].copy_from_slice(&raw);
    out
}

impl Machine<'_> {
    fn block(&mut self, body: &[Stmt], env: &mut Env) -> Result<(), Stop> {
        for s in body {
            match s {
                Stmt::Set(names, value) => {
                    let values = match value {
                        Expr::Call(f, args) if self.code.functions.contains_key(f) => self.user(f, args, env)?,
                        _ => vec![self.value(value, env)?],
                    };
                    // `let a, b` without a value is zero for each.
                    for (i, name) in names.iter().enumerate() {
                        env.insert(name.clone(), values.get(i).cloned().unwrap_or_default());
                    }
                }
                Stmt::Do(Expr::Call(f, args)) if self.code.functions.contains_key(f) => {
                    self.user(f, args, env)?;
                }
                Stmt::Do(Expr::Call(op, args)) => self.effect(op, args, env)?,
                Stmt::Do(e) => panic!("not a statement: {e:?}"),
                Stmt::If(c, then) => {
                    if self.value(c, env)? != BigUint::ZERO {
                        self.block(then, env)?;
                    }
                }
                Stmt::Switch(e, arms) => {
                    let v = self.value(e, env)?;
                    if let Some((_, arm)) = arms.iter().find(|(case, _)| case.as_ref().is_none_or(|c| *c == v)) {
                        self.block(arm, env)?;
                    }
                }
                Stmt::Leave => return Err(Stop::Leave),
            }
        }
        Ok(())
    }

    fn user(&mut self, name: &str, args: &[Expr], env: &mut Env) -> Result<Vec<BigUint>, Stop> {
        let f = self.code.functions[name].clone();
        assert_eq!(f.params.len(), args.len(), "arguments of {name}");
        let values = self.values(args, env)?;
        let mut inner: Env = f.params.iter().cloned().zip(values).collect();
        inner.extend(f.results.iter().map(|r| (r.clone(), BigUint::ZERO)));
        match self.block(&f.body, &mut inner) {
            Ok(()) | Err(Stop::Leave) => Ok(f.results.iter().map(|r| inner[r].clone()).collect()),
            Err(end) => Err(end),
        }
    }

    /// The values of `args`, evaluated from right to left as the EVM does.
    fn values(&mut self, args: &[Expr], env: &mut Env) -> Result<Vec<BigUint>, Stop> {
        let mut out = args.iter().rev().map(|a| self.value(a, env)).collect::<Result<Vec<_>, _>>()?;
        out.reverse();
        Ok(out)
    }

    fn memory(&mut self, offset: usize, size: usize) -> &mut [u8] {
        let end = offset + size;
        if self.memory.len() < end {
            self.memory.resize(end, 0);
        }
        &mut self.memory[offset..end]
    }

    fn effect(&mut self, op: &str, args: &[Expr], env: &mut Env) -> Result<(), Stop> {
        if op == "datacopy" {
            return Ok(());
        }
        let v = self.values(args, env)?;
        match (op, v.as_slice()) {
            ("mstore", [at, w]) => self.memory(small(at), 32).copy_from_slice(&bytes(w)),
            ("sstore", [slot, w]) => {
                self.storage.insert(slot.clone(), w.clone());
                self.effects.push(Effect::Write(slot.clone(), w.clone()));
            }
            ("returndatacopy", [to, from, size]) => {
                let (from, size) = (small(from), small(size));
                let data = self.returndata[from..from + size].to_vec();
                self.memory(small(to), size).copy_from_slice(&data);
            }
            ("codecopy", [to, from, size]) => {
                assert_eq!(small(from), (RUNTIME.0 + RUNTIME.1) as usize, "only the arguments are read");
                let data = self.world.arguments[..small(size)].to_vec();
                self.memory(small(to), data.len()).copy_from_slice(&data);
            }
            ("return" | "revert", [at, size]) => {
                let data = self.memory(small(at), small(size)).to_vec();
                return Err(Stop::End { returned: op == "return", data });
            }
            (log, [at, size, topics @ ..])
                if log.strip_prefix("log").is_some_and(|n| n == topics.len().to_string()) =>
            {
                let data = self.memory(small(at), small(size)).to_vec();
                self.effects.push(Effect::Log(topics.to_vec(), data));
            }
            _ => panic!("unknown statement `{op}` of {} arguments", v.len()),
        }
        Ok(())
    }

    fn value(&mut self, e: &Expr, env: &mut Env) -> Result<BigUint, Stop> {
        let (op, args) = match e {
            Expr::Word(n) => return Ok(n.clone()),
            Expr::Name(n) => return Ok(env.get(n).unwrap_or_else(|| panic!("`{n}` is not defined")).clone()),
            Expr::Text => panic!("text is not a value"),
            Expr::Call(op, args) => (op.as_str(), args),
        };
        if self.code.functions.contains_key(op) {
            let mut results = self.user(op, args, env)?;
            assert_eq!(results.len(), 1, "results of {op}");
            return Ok(results.remove(0));
        }
        match op {
            "dataoffset" => return Ok(RUNTIME.0.into()),
            "datasize" => return Ok(RUNTIME.1.into()),
            _ => {}
        }
        let v = self.values(args, env)?;
        let bit = |b: bool| BigUint::from(u8::from(b));
        Ok(match (op, v.as_slice()) {
            ("add", [a, b]) => wrap(a + b),
            ("sub", [a, b]) => wrap((BigUint::from(1u8) << 256) + a - b),
            ("mul", [a, b]) => wrap(a * b),
            ("div" | "mod", [_, b]) if *b == BigUint::ZERO => BigUint::ZERO,
            ("div", [a, b]) => a / b,
            ("mod", [a, b]) => a % b,
            ("lt", [a, b]) => bit(a < b),
            ("gt", [a, b]) => bit(a > b),
            ("eq", [a, b]) => bit(a == b),
            ("iszero", [a]) => bit(*a == BigUint::ZERO),
            ("and", [a, b]) => a & b,
            ("or", [a, b]) => a | b,
            ("xor", [a, b]) => a ^ b,
            ("not", [a]) => (BigUint::from(1u8) << 256) - 1u8 - a,
            ("shr" | "shl", [k, _]) if *k >= 256u32.into() => BigUint::ZERO,
            ("shr", [k, a]) => a >> small(k),
            ("shl", [k, a]) => wrap(a << small(k)),
            ("callvalue", []) => BigUint::ZERO,
            ("caller", []) => self.world.caller.clone(),
            ("address", []) => self.world.this.clone(),
            ("calldatasize", []) => self.world.calldata.len().into(),
            ("codesize", []) => (RUNTIME.0 as usize + RUNTIME.1 as usize + self.world.arguments.len()).into(),
            ("calldataload", [at]) => {
                let mut word = [0; 32];
                let tail = self.world.calldata.iter().skip(small(at));
                word.iter_mut().zip(tail).for_each(|(w, b)| *w = *b);
                BigUint::from_bytes_be(&word)
            }
            ("mload", [at]) => BigUint::from_bytes_be(self.memory(small(at), 32)),
            ("keccak256", [at, size]) => BigUint::from_bytes_be(&keccak256(self.memory(small(at), small(size)))),
            ("sload", [slot]) => self.storage.get(slot).cloned().unwrap_or_else(|| (self.world.storage)(slot)),
            ("gas", []) => BigUint::from(1_000_000u32),
            ("extcodesize", [a]) => bit((self.world.has_code)(a)),
            ("returndatasize", []) => self.returndata.len().into(),
            ("call", [_, to, value, at, size, out, out_size]) => {
                assert_eq!(*out_size, BigUint::ZERO, "return data is copied explicitly, to {out}");
                let data = self.memory(small(at), small(size)).to_vec();
                self.effects.push(Effect::Call { to: to.clone(), value: value.clone(), data });
                let (ok, answer) = (self.world.answer)(self.calls);
                self.calls += 1;
                self.returndata = answer;
                bit(ok)
            }
            _ => panic!("unknown function `{op}` of {} arguments", v.len()),
        })
    }
}
