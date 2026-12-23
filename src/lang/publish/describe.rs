//! What a checked program says about itself: its ABI, storage, entry points, call graph and proof coverage. Every
//! value here is derived from the program alone, so a published directory can be checked against its sources.

use std::collections::BTreeSet;

use num_bigint::BigUint;
use serde_json::{Value, json};

use super::meaning::meanings;
use crate::artifacts::sha256_hex;
use crate::codegen::abi::selector;
use crate::lang::ir::{Expr, ExprKind, FnId, Function, Mutability, Place, Program, Projection, Stmt, StmtKind, Ty};

/// The functions and items that code can call, by index.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Calls {
    pub functions: BTreeSet<FnId>,
    pub items: BTreeSet<usize>,
}

impl Calls {
    /// What the body of `f` calls itself.
    pub fn direct(f: &Function) -> Calls {
        let mut calls = Calls::default();
        calls.block(&f.body);
        calls
    }

    /// `root` and everything it calls, at any depth.
    pub fn reached(program: &Program, root: FnId) -> Calls {
        let mut out = Calls::default();
        let mut pending = vec![root];
        while let Some(f) = pending.pop() {
            if out.functions.insert(f) {
                let direct = Calls::direct(&program.functions[f]);
                pending.extend(direct.functions);
                out.items.extend(direct.items);
            }
        }
        out
    }

    fn block(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            self.stmt(s);
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Let { value, .. } | StmtKind::LetTuple { value, .. } => self.expr(value),
            StmtKind::Assign { place, value } | StmtKind::OpAssign { place, value, .. } => {
                self.expr(value);
                self.place(place);
            }
            StmtKind::AssignTuple { places, value } => {
                self.expr(value);
                places.iter().flatten().for_each(|p| self.place(p));
            }
            StmtKind::Expr(e) | StmtKind::Require(e) | StmtKind::Assert(e) | StmtKind::RevertWith(e) => self.expr(e),
            StmtKind::Try(t) => {
                self.expr(&t.call);
                self.block(&t.body);
                t.catches().for_each(|c| self.block(&c.body));
            }
            StmtKind::If { cond, then_body, else_body } => {
                self.expr(cond);
                self.block(then_body);
                self.block(else_body);
            }
            StmtKind::While { cond, body } => {
                self.expr(cond);
                self.block(body);
            }
            StmtKind::ForRange { start, end, body, .. } => {
                self.expr(start);
                self.expr(end);
                self.block(body);
            }
            StmtKind::ForEach { array, body, .. } => {
                self.expr(array);
                self.block(body);
            }
            StmtKind::Return(value) => value.iter().for_each(|e| self.expr(e)),
            StmtKind::Emit { args, .. } => self.exprs(args),
            StmtKind::Break | StmtKind::Continue | StmtKind::Revert => {}
        }
    }

    fn place(&mut self, p: &Place) {
        match p {
            Place::Local { path, .. } => path.iter().for_each(|p| self.projection(p)),
            Place::Storage { keys, .. } => self.exprs(keys),
        }
    }

    fn projection(&mut self, p: &Projection) {
        if let Projection::Index { index, .. } = p {
            self.expr(index);
        }
    }

    fn exprs(&mut self, es: &[Expr]) {
        es.iter().for_each(|e| self.expr(e));
    }

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Const(_) | ExprKind::Caller | ExprKind::This => {}
            ExprKind::Load(place) => self.place(place),
            ExprKind::Project(value, projection) => {
                self.expr(value);
                self.projection(projection);
            }
            ExprKind::Unary(_, a) | ExprKind::Convert(a) | ExprKind::Repeat(a) => self.expr(a),
            ExprKind::Binary(_, a, b) => {
                self.expr(a);
                self.expr(b);
            }
            ExprKind::Conditional(c, a, b) => {
                self.expr(c);
                self.expr(a);
                self.expr(b);
            }
            ExprKind::Struct(fields) => fields.iter().for_each(|(_, e)| self.expr(e)),
            ExprKind::Array(es) | ExprKind::Tuple(es) => self.exprs(es),
            ExprKind::Call { function, args } => {
                self.functions.insert(*function);
                self.exprs(args);
            }
            ExprKind::Builtin { args, .. } => self.exprs(args),
            ExprKind::Item { item, args } => {
                self.items.insert(*item);
                self.exprs(args);
            }
        }
    }
}

fn mutability(m: Mutability) -> &'static str {
    match m {
        Mutability::Pure => "pure",
        Mutability::View => "view",
        Mutability::Nonpayable => "nonpayable",
        Mutability::Payable => "payable",
    }
}

/// The word types a function returns, in order.
fn results(ty: &Ty) -> Vec<&Ty> {
    match ty {
        Ty::Unit => vec![],
        Ty::Tuple(types) => types.iter().collect(),
        other => vec![other],
    }
}

/// The function's parameters as `(name, type)`.
fn params(f: &Function) -> impl Iterator<Item = (&str, &Ty)> {
    f.params.iter().map(|p| (f.locals[*p].name.as_str(), &f.locals[*p].ty))
}

/// A word type as the program spells it: an enum by its name.
fn spelled(program: &Program, ty: &Ty) -> String {
    match ty {
        Ty::Enum(i) => program.enums[*i].name.clone(),
        other => program.abi_name(other),
    }
}

/// The Solidity ABI JSON: the entry points, then the constructor and events if any. Unlike a plan's, it names the
/// parameters.
pub fn abi(program: &Program) -> Value {
    let param = |name: &str, ty: &Ty| json!({ "name": name, "type": program.abi_name(ty), "internalType": program.internal_name(ty) });
    let inputs = |f: &Function| params(f).map(|(name, ty)| param(name, ty)).collect::<Vec<_>>();
    let mut out: Vec<Value> = program
        .entries
        .iter()
        .map(|e| {
            let f = &program.functions[e.function];
            let outputs: Vec<Value> = results(&f.result).iter().map(|t| param("", t)).collect();
            json!({
                "type": "function",
                "name": e.name,
                "stateMutability": mutability(e.mutability),
                "inputs": inputs(f),
                "outputs": outputs,
            })
        })
        .collect();
    if let Some(c) = program.constructor {
        let f = &program.functions[c];
        out.push(json!({ "type": "constructor", "stateMutability": "nonpayable", "inputs": inputs(f) }));
    }
    for e in &program.events {
        let fields: Vec<Value> = e
            .fields
            .iter()
            .map(|f| {
                let mut p = param(&f.name, &f.ty);
                p["indexed"] = f.indexed.into();
                p
            })
            .collect();
        out.push(json!({ "type": "event", "name": e.name, "inputs": fields, "anonymous": false }));
    }
    Value::Array(out)
}

/// The entry points' signatures and selectors, in ABI order.
pub fn selectors(program: &Program) -> Vec<(String, String)> {
    let hex_selector = |s: &str| format!("0x{}", hex::encode(selector(s)));
    program
        .entries
        .iter()
        .map(|e| {
            let signature = program.signature(e);
            let selector = hex_selector(&signature);
            (signature, selector)
        })
        .collect()
}

/// A function's qualified name, its place and the digest of its text.
pub fn implementation(program: &Program, f: FnId) -> Value {
    let (f, sources) = (&program.functions[f], &program.sources);
    json!({
        "function": f.name,
        "file": sources.file(f.span).path,
        "line": sources.line_col(f.span).0,
        "sha256": sha256_hex(sources.text(f.span).as_bytes()),
    })
}

/// A function's parameters, as an endpoint or the constructor lists them.
fn inputs(program: &Program, f: &Function) -> Vec<Value> {
    params(f).map(|(name, ty)| json!({ "name": name, "type": program.abi_name(ty) })).collect()
}

fn names(program: &Program, calls: &Calls) -> Value {
    let mut functions: Vec<&str> = calls.functions.iter().map(|f| program.functions[*f].name.as_str()).collect();
    functions.sort_unstable();
    let items: Vec<&str> = calls.items.iter().map(|i| program.items[*i].name.as_str()).collect();
    json!({ "functions": functions, "items": items })
}

fn endpoints(program: &Program) -> Value {
    program
        .entries
        .iter()
        .zip(selectors(program))
        .map(|(e, (signature, selector))| {
            let f = &program.functions[e.function];
            json!({
                "name": e.name,
                "signature": signature,
                "selector": selector,
                "inputs": inputs(program, f),
                "outputs": results(&f.result).iter().map(|t| program.abi_name(t)).collect::<Vec<_>>(),
                "mutability": mutability(e.mutability),
                "implementation": implementation(program, e.function),
                "reaches": names(program, &Calls::reached(program, e.function)),
            })
        })
        .collect()
}

/// A slot as a number, or as a decimal string when a JSON reader could round it.
fn slot(slot: &BigUint) -> Value {
    u32::try_from(slot).map_or_else(|_| slot.to_string().into(), Value::from)
}

fn storage(program: &Program) -> Value {
    program
        .storage
        .iter()
        .map(|f| {
            json!({
                "name": f.name,
                "contract": f.contract,
                "slot": slot(&f.slot),
                "keys": f.keys.iter().map(|k| spelled(program, k)).collect::<Vec<_>>(),
                "type": spelled(program, &f.ty),
            })
        })
        .collect()
}

/// The manifest sections that follow from the program's sources, in manifest order.
pub fn sections(program: &Program) -> Vec<(&'static str, Value)> {
    let constructor = program.constructor.map(|c| {
        json!({
            "inputs": inputs(program, &program.functions[c]),
            "implementation": implementation(program, c),
            "reaches": names(program, &Calls::reached(program, c)),
        })
    });
    let functions: Value = meanings(program)
        .into_iter()
        .enumerate()
        .map(|(f, meaning)| {
            let mut v = implementation(program, f);
            v["meaning_sha256"] = meaning.reached.into();
            v
        })
        .collect();
    vec![
        ("linearization", json!(program.linearization)),
        ("storage", storage(program)),
        ("endpoints", endpoints(program)),
        ("constructor", constructor.unwrap_or(Value::Null)),
        ("functions", functions),
    ]
}

/// What is proved about the program and what isn't. `items` is the status of the declared items' source and guard
/// proofs. No proof covers the program's own functions, and a build runs none of them.
pub fn coverage(program: &Program, items: &str) -> Value {
    let status = if program.items.is_empty() { "none" } else { items };
    let item_names: Vec<&str> = program.items.iter().map(|i| i.name.as_str()).collect();
    let functions: Vec<&str> = program.functions.iter().map(|f| f.name.as_str()).collect();
    json!({
        "rattle_source_proof": { "status": status, "items": item_names },
        "guard_proof": { "status": status, "items": item_names },
        "program_code": { "status": "unproved", "functions": functions },
        "execution": { "status": "not recorded", "note": "a build does not run the contract" },
        "lean_runtime_theorem": { "status": "none" },
    })
}
