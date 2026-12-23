//! What a checked program says about itself: its ABI, storage, entry points, errors, call graph, the contracts it
//! creates and proof coverage. Every value here is derived from the program alone, so a published directory can be
//! checked against its sources.

use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigUint;
use serde_json::{Map, Value, json};

use super::layout::{self, is_partial};
use super::meaning::{contract_meaning, meanings};
use crate::artifacts::sha256_hex;
use crate::codegen::abi::selector;
use crate::lang::ir::{
    Builtin, ErrorDef, Expr, ExprKind, FnId, Function, Immutable, Mutability, Place, Program, Projection, Region, Stmt,
    StmtKind, Ty,
};

/// The functions and items that code can call, the contracts it can create or whose creation code it reads, and the
/// events it can log, by index.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Calls {
    pub functions: BTreeSet<FnId>,
    pub items: BTreeSet<usize>,
    pub children: BTreeSet<usize>,
    pub events: BTreeSet<usize>,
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
                out.children.extend(direct.children);
                out.events.extend(direct.events);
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
            StmtKind::Push { place, value } => {
                value.iter().for_each(|e| self.expr(e));
                self.place(place);
            }
            StmtKind::Pop(place) | StmtKind::Delete(place) => self.place(place),
            StmtKind::ForEach { array, body, .. } => {
                self.expr(array);
                self.block(body);
            }
            StmtKind::Return(value) => value.iter().for_each(|e| self.expr(e)),
            StmtKind::Emit { event, args } => {
                self.events.insert(*event);
                self.exprs(args);
            }
            StmtKind::Break | StmtKind::Continue | StmtKind::Revert => {}
        }
    }

    fn place(&mut self, p: &Place) {
        match p {
            Place::Local { path, .. } => path.iter().for_each(|p| self.projection(p)),
            Place::Storage { keys, path, .. } => {
                self.exprs(keys);
                path.iter().for_each(|p| self.projection(p));
            }
            Place::Immutable(_) => {}
        }
    }

    fn projection(&mut self, p: &Projection) {
        match p {
            Projection::Index { index: e, .. } | Projection::Element(e) | Projection::Key(e) => self.expr(e),
            Projection::Field(_) => {}
        }
    }

    fn exprs(&mut self, es: &[Expr]) {
        es.iter().for_each(|e| self.expr(e));
    }

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Const(_) | ExprKind::Caller | ExprKind::This => {}
            ExprKind::Load(place) | ExprKind::StoredLength(place) => self.place(place),
            ExprKind::Project(value, projection) => {
                self.expr(value);
                self.projection(projection);
            }
            ExprKind::Unary(_, a) | ExprKind::Convert(a) | ExprKind::Repeat(a) => self.expr(a),
            ExprKind::Binary(_, a, b) | ExprKind::RepeatList(a, b) => {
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
            ExprKind::Builtin { op, args } => {
                if let Builtin::Create { child, .. } | Builtin::CreationCode(child) = op {
                    self.children.insert(*child);
                }
                self.exprs(args);
            }
            ExprKind::Item { item, args } => {
                self.items.insert(*item);
                self.exprs(args);
            }
        }
    }
}

/// The function's parameters as `(name, type)`.
fn params(f: &Function) -> impl Iterator<Item = (&str, &Ty)> {
    f.params.iter().map(|p| (f.locals[*p].name.as_str(), &f.locals[*p].ty))
}

/// A stored type: a word as the program spells it, an enum by its name, and any other type as solc labels it.
pub(super) fn spelled(program: &Program, ty: &Ty) -> String {
    match ty {
        Ty::Enum(i) => program.enums[*i].name.clone(),
        word if word.is_word() => program.abi_name(word),
        compound => program.internal_name(compound),
    }
}

/// A type as the ABI JSON spells it: a struct is a `tuple`, and its fields are in `components`.
fn json_type(program: &Program, ty: &Ty) -> String {
    match ty {
        Ty::Struct(_) => "tuple".to_owned(),
        Ty::Array(element, len) => format!("{}[{len}]", json_type(program, element)),
        Ty::List(element) => format!("{}[]", json_type(program, element)),
        other => program.abi_name(other),
    }
}

/// One parameter, result, field or component of the ABI JSON.
fn abi_param(program: &Program, name: &str, ty: &Ty) -> Value {
    let mut out = json!({ "name": name, "type": json_type(program, ty), "internalType": program.internal_name(ty) });
    let mut element = ty;
    while let Ty::Array(inner, _) | Ty::List(inner) = element {
        element = inner;
    }
    if let Ty::Struct(i) = element {
        let fields = program.structs[*i].fields.iter();
        out["components"] = fields.map(|(name, ty)| abi_param(program, name, ty)).collect();
    }
    out
}

/// The Solidity ABI JSON: the errors, which solc puts first too, the entry points, then the constructor, events,
/// `receive` and `fallback` if any. Unlike a plan's, it names the parameters, but as in solc's those of a getter have no
/// names. The errors are those that the contract or a base declares or that its own code reverts with; an error of a
/// contract that it creates or calls is not among them.
pub fn abi(program: &Program) -> Value {
    let param = |name: &str, ty: &Ty| abi_param(program, name, ty);
    let inputs = |f: &Function| params(f).map(|(name, ty)| param(name, ty)).collect::<Vec<_>>();
    let error = |e: &ErrorDef| {
        let fields: Vec<Value> = e.fields.iter().map(|(name, ty)| param(name, ty)).collect();
        json!({ "type": "error", "name": e.name, "inputs": fields })
    };
    let mut out: Vec<Value> = program.errors.iter().map(error).collect();
    out.extend(program.entries.iter().map(|e| {
        let f = &program.functions[e.function];
        let inputs = match &e.getter {
            Some(_) => params(f).map(|(_, ty)| param("", ty)).collect(),
            None => inputs(f),
        };
        let mut names = e.getter.iter().flatten().map(String::as_str);
        let results = f.result.components().iter();
        let outputs: Vec<Value> = results.map(|t| param(names.next().unwrap_or_default(), t)).collect();
        json!({
            "type": "function",
            "name": e.name,
            "stateMutability": e.mutability.keyword(),
            "inputs": inputs,
            "outputs": outputs,
        })
    }));
    if let Some(c) = program.constructor {
        let f = &program.functions[c];
        let mutability = if program.payable_constructor { Mutability::Payable } else { Mutability::Nonpayable };
        out.push(json!({ "type": "constructor", "stateMutability": mutability.keyword(), "inputs": inputs(f) }));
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
        out.push(json!({ "type": "event", "name": e.name, "inputs": fields, "anonymous": e.anonymous }));
    }
    if program.receive.is_some() {
        out.push(json!({ "type": "receive", "stateMutability": Mutability::Payable.keyword() }));
    }
    if let Some((_, mutability)) = program.fallback {
        out.push(json!({ "type": "fallback", "stateMutability": mutability.keyword() }));
    }
    Value::Array(out)
}

fn hex_selector(signature: &str) -> String {
    format!("0x{}", hex::encode(selector(signature)))
}

/// The entry points' signatures and selectors, in ABI order.
pub fn selectors(program: &Program) -> Vec<(String, String)> {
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

/// The type as solc labels it, with the file of each struct, enum or contract that `needs_file`, as in
/// `struct shapes.barchan:Pair[2]`.
fn type_label(program: &Program, ty: &Ty, needs_file: &dyn Fn(&Ty) -> bool) -> String {
    let file = match ty {
        Ty::Array(element, len) => return format!("{}[{len}]", type_label(program, element, needs_file)),
        Ty::List(element) => return format!("{}[]", type_label(program, element, needs_file)),
        Ty::Map(key, value) => {
            let [key, value] = [key, value].map(|ty| type_label(program, ty, needs_file));
            return format!("mapping({key} => {value})");
        }
        Ty::Struct(i) => program.structs[*i].file,
        Ty::Enum(i) => program.enums[*i].file,
        Ty::Contract(i) => program.contracts[*i].file,
        _ => return program.internal_name(ty),
    };
    let label = program.internal_name(ty);
    match label.split_once(' ') {
        Some((kind, name)) if needs_file(ty) => format!("{kind} {}:{name}", program.sources.files[file].path),
        _ => label,
    }
}

fn type_labels(program: &Program, f: FnId, needs_file: &dyn Fn(&Ty) -> bool) -> String {
    let types: Vec<String> = params(&program.functions[f]).map(|(_, ty)| type_label(program, ty, needs_file)).collect();
    format!("({})", types.join(","))
}

/// The types of the function's parameters, each struct, enum and contract with its file. No other function of the same
/// name and file has these.
pub fn located_parameter_types(program: &Program, f: FnId) -> String {
    type_labels(program, f, &|_| true)
}

/// The types of the function's parameters by their names alone, which overloads may share.
pub fn short_parameter_types(program: &Program, f: FnId) -> String {
    type_labels(program, f, &|_| false)
}

/// The types of the function's parameters, which tell overloads apart, as `(uint256,enum Side)`. If another overload has
/// types of the same names from other files, those that share a name also have their files.
pub fn parameter_types(program: &Program, f: FnId) -> String {
    let types = short_parameter_types(program, f);
    let base = overloaded_name(&program.functions[f]);
    let clashes = |g: FnId| {
        g != f && overloaded_name(&program.functions[g]) == base && short_parameter_types(program, g) == types
    };
    if !(0..program.functions.len()).any(clashes) {
        return types;
    }
    let mut labels: BTreeMap<String, usize> = BTreeMap::new();
    let declared = (0..program.structs.len()).map(Ty::Struct).chain((0..program.enums.len()).map(Ty::Enum));
    for ty in declared.chain((0..program.contracts.len()).map(Ty::Contract)) {
        *labels.entry(program.internal_name(&ty)).or_default() += 1;
    }
    type_labels(program, f, &|ty| labels[&program.internal_name(ty)] > 1)
}

/// The function's name without the number that tells overloads apart.
fn overloaded_name(f: &Function) -> &str {
    f.name.split("$$").next().unwrap_or_default()
}

/// The function's name in a manifest or report. An overloaded one has its parameter types, as in `Token.mint(uint256)`,
/// in place of the number that the checker gives each overload after the first, as in `Token.mint$$2`.
fn function_name(program: &Program, f: FnId) -> String {
    let function = &program.functions[f];
    let name = overloaded_name(function);
    let is_overload =
        name != function.name || program.functions.iter().filter(|g| overloaded_name(g) == name).count() > 1;
    if is_overload { format!("{name}{}", parameter_types(program, f)) } else { name.to_owned() }
}

fn function_names(program: &Program) -> impl Iterator<Item = String> {
    (0..program.functions.len()).map(|f| function_name(program, f))
}

/// A function's qualified name, its place and the digest of its text.
pub fn implementation(program: &Program, f: FnId) -> Value {
    let name = function_name(program, f);
    let (f, sources) = (&program.functions[f], &program.sources);
    json!({
        "function": name,
        "file": sources.file(f.span).path,
        "line": sources.line_col(f.span).0,
        "sha256": sha256_hex(sources.text(f.span).as_bytes()),
    })
}

/// Parameters or fields, as an endpoint, the constructor or an error lists them.
fn inputs<'a>(program: &Program, params: impl Iterator<Item = (&'a str, &'a Ty)>) -> Vec<Value> {
    params.map(|(name, ty)| json!({ "name": name, "type": program.abi_name(ty) })).collect()
}

fn names(program: &Program, calls: &Calls) -> Value {
    let mut functions: Vec<String> = calls.functions.iter().map(|f| function_name(program, *f)).collect();
    functions.sort_unstable();
    let items: Vec<&str> = calls.items.iter().map(|i| program.items[*i].name.as_str()).collect();
    let mut out = json!({ "functions": functions, "items": items });
    if !calls.children.is_empty() {
        out["creates"] = calls.children.iter().map(|c| program.children[*c].name.as_str()).collect();
    }
    out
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
                "inputs": inputs(program, params(f)),
                "outputs": f.result.components().iter().map(|t| program.abi_name(t)).collect::<Vec<_>>(),
                "mutability": e.mutability.keyword(),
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
            let mut row = json!({
                "name": f.name,
                "contract": f.contract,
                "slot": slot(&f.slot),
                "keys": f.keys.iter().map(|k| spelled(program, k)).collect::<Vec<_>>(),
                "type": spelled(program, &f.ty),
            });
            // `spelled` names an enum, which says neither its word nor which of the word's values are variants.
            let enums: Map<String, Value> = (f.keys.iter().chain([&f.ty]))
                .filter_map(|ty| match ty {
                    Ty::Enum(i) => {
                        let variants = program.enums[*i].variants.len();
                        Some((spelled(program, ty), json!({ "type": program.abi_name(ty), "variants": variants })))
                    }
                    _ => None,
                })
                .collect();
            if !enums.is_empty() {
                row["enums"] = enums.into();
            }
            // Without an offset, a word is the value of its whole slot.
            if is_partial(f) {
                row["offset"] = f.offset.into();
            }
            if f.region == Region::Transient {
                row["region"] = "transient".into();
            }
            row
        })
        .collect()
}

/// Where in the code each immutable is follows from the compiled bytes, so `immutableReferences` has it.
fn immutables(program: &Program) -> Value {
    let row = |i: &Immutable| json!({ "name": i.name, "contract": i.contract, "type": spelled(program, &i.ty) });
    program.immutables.iter().map(row).collect()
}

/// The parts of a function that runs without a selector: its declaration and what it reaches.
fn special(program: &Program, f: FnId) -> Map<String, Value> {
    Map::from_iter([
        ("implementation".to_owned(), implementation(program, f)),
        ("reaches".to_owned(), names(program, &Calls::reached(program, f))),
    ])
}

fn errors(program: &Program) -> Value {
    program
        .errors
        .iter()
        .map(|e| {
            let signature = program.error_signature(e);
            let inputs = inputs(program, e.fields.iter().map(|(name, ty)| (name.as_str(), ty)));
            json!({ "name": e.name, "signature": signature, "selector": hex_selector(&signature), "inputs": inputs })
        })
        .collect()
}

/// A contract that the program creates: the digest of its meaning, the files that declare its functions, state,
/// events and errors, and its own sections. Its creation code is part of the program's.
fn child(program: &Program) -> Value {
    let functions = program.functions.iter().map(|f| f.span);
    let state = program.storage.iter().map(|f| f.span).chain(program.immutables.iter().map(|i| i.span));
    let state = state.chain(program.events.iter().map(|e| e.span));
    let spans = functions.chain(state).chain(program.errors.iter().map(|e| e.span));
    let files = spans.map(|s| program.sources.file(s)).map(|f| (f.path.as_str(), sha256_hex(f.text.as_bytes())));
    let mut out = json!({
        "contract": program.name,
        "meaning_sha256": contract_meaning(program),
        "files": files.collect::<BTreeMap<_, _>>(),
    });
    for (key, value) in sections(program) {
        out[key] = value;
    }
    out
}

/// The manifest sections that follow from the program's sources, in manifest order. `immutables`, `receive`,
/// `fallback`, `errors` and `children` are absent from a program that has none.
pub fn sections(program: &Program) -> Vec<(&'static str, Value)> {
    let constructor = program.constructor.map(|c| {
        let mut v = json!({ "inputs": inputs(program, params(&program.functions[c])) });
        v.as_object_mut().expect("an object").append(&mut special(program, c));
        if program.payable_constructor {
            v["mutability"] = Mutability::Payable.keyword().into();
        }
        v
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
    let mut out = vec![
        ("linearization", json!(program.linearization)),
        ("storage", storage(program)),
        ("endpoints", endpoints(program)),
        ("constructor", constructor.unwrap_or(Value::Null)),
        ("functions", functions),
    ];
    if let Some(layout) = layout::section(program) {
        out.push(("layout", layout));
    }
    if !program.immutables.is_empty() {
        out.push(("immutables", immutables(program)));
    }
    if let Some(f) = program.receive {
        out.push(("receive", special(program, f).into()));
    }
    if let Some((f, mutability)) = program.fallback {
        let mut v = special(program, f);
        v.insert("mutability".to_owned(), mutability.keyword().into());
        v.insert("inputs".to_owned(), inputs(program, params(&program.functions[f])).into());
        out.push(("fallback", v.into()));
    }
    if !program.errors.is_empty() {
        out.push(("errors", errors(program)));
    }
    if !program.children.is_empty() {
        out.push(("children", program.children.iter().map(child).collect()));
    }
    out
}

/// The contracts that `program` creates, at any depth: each before those that it creates.
pub fn created(program: &Program) -> Vec<&Program> {
    let mut out = vec![];
    for child in &program.children {
        out.push(child);
        out.extend(created(child));
    }
    out
}

/// What the program stores, keeps in its code, takes, returns or logs that no specification can describe. In a `SPEC`,
/// a field or mapping entry is the value of a whole storage word, an argument or result is one word, and an event has a
/// signature topic.
pub fn unmodelled(program: &Program) -> Vec<String> {
    let mut out = vec![];
    for f in &program.storage {
        let name = &f.name;
        if f.region == Region::Transient {
            out.push(format!("the field `{name}` is transient"));
        } else if !f.ty.is_word() {
            out.push(format!("the field `{name}` holds `{}`, which is not one word", spelled(program, &f.ty)));
        } else if is_partial(f) {
            let what = if f.keys.is_empty() { "the field" } else { "an entry of the field" };
            out.push(format!("{what} `{name}` has only a part of its slot, from byte {}", f.offset));
        }
        if let Some(key) = f.keys.iter().find(|k| !k.is_word()) {
            out.push(format!("the field `{name}` has a `{}` key", spelled(program, key)));
        }
    }
    for i in &program.immutables {
        out.push(format!("the immutable `{}` is in the code, whose bytes differ for each deployment", i.name));
    }
    let compound = |f: &Function| params(f).any(|(_, ty)| !ty.is_word());
    for e in &program.entries {
        let f = &program.functions[e.function];
        if compound(f) || f.result.components().iter().any(|ty| !ty.is_word()) {
            out.push(format!("`{}` takes or returns a value that is not one word", program.signature(e)));
        }
    }
    if program.constructor.is_some_and(|f| compound(&program.functions[f])) {
        out.push("the constructor takes a value that is not one word".to_owned());
    }
    let logged: BTreeSet<usize> = program.functions.iter().flat_map(|f| Calls::direct(f).events).collect();
    for e in logged.into_iter().map(|e| &program.events[e]) {
        if e.anonymous {
            out.push(format!("the event `{}` is anonymous", program.event_signature(e)));
        } else if e.fields.iter().any(|f| !f.ty.is_word()) {
            out.push(format!("the event `{}` has a field that is not one word", program.event_signature(e)));
        }
    }
    out
}

/// What is proved about the program and what isn't. `items` is the status of the declared items' source and guard
/// proofs. No proof covers the program's own functions, and a build runs none of them.
pub fn coverage(program: &Program, items: &str) -> Value {
    let status = if program.items.is_empty() { "none" } else { items };
    let item_names: Vec<&str> = program.items.iter().map(|i| i.name.as_str()).collect();
    let functions: Vec<String> = function_names(program).collect();
    let mut program_code = json!({ "status": "unproved", "functions": functions });
    let mut children: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    for child in created(program) {
        children.entry(&child.name).or_default().extend(function_names(child));
    }
    if !children.is_empty() {
        program_code["children"] = json!(children);
    }
    let mut theorem = json!({ "status": "none" });
    let unmodelled = unmodelled(program);
    if !unmodelled.is_empty() {
        theorem["unmodelled"] = unmodelled.into();
    }
    json!({
        "rattle_source_proof": { "status": status, "items": item_names },
        "guard_proof": { "status": status, "items": item_names },
        "program_code": program_code,
        "execution": { "status": "not recorded", "note": "a build does not run the contract" },
        "lean_runtime_theorem": theorem,
    })
}

/// How many functions `coverage` lists as unproved, those of created contracts included.
pub fn unproved_functions(coverage: &Value) -> usize {
    let code = &coverage["program_code"];
    let count = |v: &Value| v.as_array().map_or(0, Vec::len);
    count(&code["functions"]) + code["children"].as_object().into_iter().flatten().map(|(_, v)| count(v)).sum::<usize>()
}
