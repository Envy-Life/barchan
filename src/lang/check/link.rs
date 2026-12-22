//! Assembles the deployed contract: finds the functions it reaches, and the one that each call runs.

use std::collections::HashMap;
use std::mem;

use crate::codegen::abi::keccak256;
use crate::lang::ast::{Mutability, Visibility};
use crate::lang::ir::{self, Entry, Expr, ExprKind, Field, FnId, LocalId, Place, Program, Projection, StmtKind, Ty};
use crate::lang::source::{Diag, Sources, Span};

use super::body::Constructor;
use super::call::Target;
use super::decls::{Owner, Sym};
use super::types::Cx;

/// The checked code of every function and constructor. Its calls index `Cx::calls`, and its storage fields and events
/// the tables of `Decls`.
pub struct Checked {
    /// One per entry of `Decls::fns`: its locals and body.
    pub fns: Vec<(Vec<ir::Local>, Vec<ir::Stmt>)>,
    /// By contract.
    pub constructors: HashMap<usize, Constructor>,
}

/// A function of the program.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Origin {
    Fn(usize),
    /// The constructor of a contract. The deployed contract's also runs all the others.
    Constructor(usize),
}

struct Linker<'c, 'a> {
    cx: &'c Cx<'a>,
    /// Linking a function takes its code from here.
    checked: Checked,
    deployed: usize,
    /// The slot of each storage field, and the number of each event, of the deployed contract.
    fields: HashMap<usize, usize>,
    events: HashMap<usize, usize>,
    names: HashMap<Sym, String>,
    ids: HashMap<Origin, FnId>,
    /// In the order of their ids. `link` takes them in this order, and linking one may add others.
    origins: Vec<Origin>,
    /// The first call that may not run what it finds in this contract.
    refused: Option<Diag>,
}

pub fn link(cx: &Cx, checked: Checked, deployed: usize, sources: &Sources) -> Result<Program, Diag> {
    let linear = &cx.lineages[deployed].linear;
    let mut linker = Linker {
        cx,
        checked,
        deployed,
        fields: HashMap::new(),
        events: HashMap::new(),
        names: names(cx),
        ids: HashMap::new(),
        origins: vec![],
        refused: None,
    };
    let (mut storage, mut events) = (vec![], vec![]);
    for &c in linear.iter().rev() {
        for &(name, sym) in &cx.decls.contract_members[c].list {
            match sym {
                Sym::Storage(i) => {
                    linker.fields.insert(i, storage.len());
                    let types = &cx.fields[i];
                    storage.push(Field {
                        name: name.text.clone(),
                        contract: linker.names[&Sym::Contract(c)].clone(),
                        slot: storage.len() as u64,
                        keys: types.keys.clone(),
                        ty: types.ty.clone(),
                        span: cx.decls.storage[i].ast.span,
                    });
                }
                Sym::Event(i) => {
                    linker.events.insert(i, events.len());
                    let ast = cx.decls.events[i].ast;
                    let fields = ast.fields.iter().zip(&cx.events[i]);
                    let fields = fields.map(|(f, ty)| ir::EventField {
                        name: f.name.text.clone(),
                        ty: ty.clone(),
                        indexed: f.indexed,
                    });
                    events.push(ir::Event { name: name.text.clone(), fields: fields.collect(), span: ast.span });
                }
                _ => {}
            }
        }
    }
    let entries = linker.entries();
    let has_constructor = linear.iter().any(|c| linker.checked.constructors.contains_key(c));
    let constructor = has_constructor.then(|| linker.id(Origin::Constructor(deployed)));
    let mut functions = vec![];
    while let Some(&origin) = linker.origins.get(functions.len()) {
        functions.push(match origin {
            Origin::Fn(f) => linker.function(f),
            Origin::Constructor(c) => linker.constructor(c),
        });
    }
    if let Some(refused) = linker.refused {
        return Err(refused);
    }
    let (structs, enums) = cx.type_tables(&|sym| linker.names[&sym].clone());
    let items = cx.decls.items.iter().zip(&cx.items).map(|(at, signature)| ir::Item {
        name: at.ast.name.text.clone(),
        params: signature.params.clone(),
        results: signature.result.components().to_vec(),
        span: at.ast.span,
    });
    let program = Program {
        name: linker.names[&Sym::Contract(deployed)].clone(),
        sources: sources.clone(),
        structs,
        enums,
        storage,
        events,
        items: items.collect(),
        functions,
        entries,
        constructor,
        linearization: linear.iter().map(|c| linker.names[&Sym::Contract(*c)].clone()).collect(),
    };
    check_selectors(cx, deployed, &program)?;
    Ok(program)
}

/// Gives every file-level declaration and every type a name of its own. A name that several files declare gets a
/// suffix with `$`, which no identifier contains, in every file but the first.
fn names(cx: &Cx) -> HashMap<Sym, String> {
    let decls = &cx.decls;
    // How many declarations have each name so far.
    let mut counts: HashMap<String, usize> = HashMap::new();
    let mut names: HashMap<Sym, String> = HashMap::new();
    let syms = (0..decls.contracts.len()).map(Sym::Contract).chain((0..decls.libraries.len()).map(Sym::Library));
    let syms = syms.chain((0..decls.structs.len()).map(Sym::Struct)).chain((0..decls.enums.len()).map(Sym::Enum));
    // An owner comes before its members.
    for sym in syms.chain((0..decls.fns.len()).map(Sym::Fn)) {
        let text = &decls.name(sym).text;
        let plain = match decls.owner(sym) {
            Owner::File => text.clone(),
            Owner::Library(l) => format!("{}.{text}", names[&Sym::Library(l)]),
            Owner::Contract(c) => format!("{}.{text}", names[&Sym::Contract(c)]),
        };
        let count = counts.entry(plain.clone()).or_default();
        *count += 1;
        names.insert(sym, if *count == 1 { plain } else { format!("{plain}${count}") });
    }
    names
}

/// Refuses two entry points with one selector.
fn check_selectors(cx: &Cx, deployed: usize, program: &Program) -> Result<(), Diag> {
    let mut selectors: HashMap<Vec<u8>, &Entry> = HashMap::new();
    for entry in &program.entries {
        let selector = keccak256(program.signature(entry).as_bytes())[..4].to_vec();
        if let Some(other) = selectors.insert(selector.clone(), entry) {
            let span = |e: &Entry| cx.decls.name(Sym::Fn(cx.most_derived(deployed, &e.name))).span;
            let message = format!("`{}` and `{}` have the same selector", entry.name, other.name);
            let selector: String = selector.iter().map(|b| format!("{b:02x}")).collect();
            return Err(Diag::new(span(entry), message).note(span(other), format!("both are 0x{selector}")));
        }
    }
    Ok(())
}

impl Linker<'_, '_> {
    fn id(&mut self, origin: Origin) -> FnId {
        *self.ids.entry(origin).or_insert_with(|| {
            self.origins.push(origin);
            self.origins.len() - 1
        })
    }

    /// The external interface, ordered by name.
    fn entries(&mut self) -> Vec<Entry> {
        let cx = self.cx;
        let mut entries = vec![];
        for (name, sym) in &cx.lineages[self.deployed].members {
            let Sym::Fn(f) = *sym else { continue };
            if matches!(cx.decls.visibility(f), Some(Visibility::External | Visibility::Public)) {
                entries.push((*name, f));
            }
        }
        entries.sort_unstable();
        let entry = |(name, f): (&str, usize)| Entry {
            name: name.to_owned(),
            function: self.id(Origin::Fn(f)),
            mutability: cx.decls.fns[f].ast.mutability,
        };
        entries.into_iter().map(entry).collect()
    }

    fn function(&mut self, f: usize) -> ir::Function {
        let at = self.cx.decls.fns[f];
        let (locals, mut body) = mem::take(&mut self.checked.fns[f]);
        self.stmts(&mut body);
        ir::Function {
            name: self.names[&Sym::Fn(f)].clone(),
            params: (0..at.ast.params.len()).collect(),
            result: self.cx.fns[f].result.clone(),
            locals,
            body,
            span: at.ast.span,
        }
    }

    /// The constructor of contract `c`. The deployed contract's evaluates the arguments of every base constructor,
    /// from the most derived contract that gives some, runs the base constructors and then its own body.
    fn constructor(&mut self, c: usize) -> ir::Function {
        let contract = self.cx.decls.contracts[c].ast;
        let mut function = ir::Function {
            name: format!("{}.constructor", self.names[&Sym::Contract(c)]),
            params: vec![],
            result: Ty::Unit,
            locals: vec![],
            body: vec![],
            span: contract.constructor.as_ref().map_or(contract.span, |k| k.span),
        };
        if let Some(own) = self.checked.constructors.get_mut(&c) {
            function.params = (0..own.params).collect();
            function.locals = mem::take(&mut own.locals);
        }
        if c == self.deployed {
            self.base_constructors(&mut function);
        }
        if let Some(mut own) = self.checked.constructors.remove(&c) {
            self.stmts(&mut own.body);
            function.body.extend(own.body);
        }
        function
    }

    /// Adds the base constructors' arguments and calls to the deployed contract's constructor.
    fn base_constructors(&mut self, function: &mut ir::Function) {
        let cx = self.cx;
        let linear = &cx.lineages[self.deployed].linear;
        // The locals that hold each constructor's parameters.
        let mut params: HashMap<usize, Vec<LocalId>> = HashMap::from([(self.deployed, function.params.clone())]);
        for giver in linear {
            let Some(constructor) = self.checked.constructors.get_mut(giver) else { continue };
            for (base, args) in mem::take(&mut constructor.arguments) {
                let mut locals = vec![];
                for (i, mut value) in args.into_iter().enumerate() {
                    // The argument uses the giver's own parameters, which other locals hold here.
                    rename(&mut value, params.get(giver).map_or(&[], Vec::as_slice));
                    self.expr(&mut value);
                    let param = &self.checked.constructors[&base].locals[i];
                    let name = format!("{}.{}", self.names[&Sym::Contract(base)], param.name);
                    let local = function.locals.len();
                    function.locals.push(ir::Local { name, ty: param.ty.clone(), mutable: false });
                    locals.push(local);
                    let span = value.span;
                    function.body.push(ir::Stmt { kind: StmtKind::Let { local, value }, span });
                }
                params.insert(base, locals);
            }
        }
        for base in linear[1..].iter().rev() {
            let Some(constructor) = &cx.decls.contracts[*base].ast.constructor else { continue };
            let span = constructor.span;
            let args = params.get(base).into_iter().flatten().map(|local| Expr {
                kind: ExprKind::Load(Place::Local { local: *local, path: vec![] }),
                ty: function.locals[*local].ty.clone(),
                span,
            });
            let args = args.collect();
            let kind = ExprKind::Call { function: self.id(Origin::Constructor(*base)), args };
            let kind = StmtKind::Expr(Expr { kind, ty: Ty::Unit, span });
            function.body.push(ir::Stmt { kind, span });
        }
    }

    /// The function that a call at `span` runs.
    fn callee(&mut self, call: usize, span: Span) -> FnId {
        let cx = self.cx;
        let name = |f: usize| &cx.decls.name(Sym::Fn(f)).text;
        let target = cx.calls.borrow()[call];
        let runs = match target {
            Target::Exact(f) => f,
            Target::Virtual(f) => cx.most_derived(self.deployed, name(f)),
            Target::Super { function, from, may } => {
                let next = cx.next_after(self.deployed, from, name(function));
                let runs = next.expect("the checker found an implementation");
                self.check_super(runs, may, span);
                runs
            }
        };
        self.id(Origin::Fn(runs))
    }

    /// Refuses a `super` call that runs a function its caller may not call. The caller was checked against the
    /// function that `super` means in its own contract. Another base of the deployed contract can come between them.
    fn check_super(&mut self, runs: usize, may: Mutability, span: Span) {
        let decls = &self.cx.decls;
        let ast = decls.fns[runs].ast;
        let external = matches!(ast.visibility, Some((Visibility::External, _)));
        if self.refused.is_some() || (ast.mutability <= may && !external) {
            return;
        }
        let deployed = &self.names[&Sym::Contract(self.deployed)];
        let mut message =
            format!("in `{deployed}`, this `super` call runs `{}`, which is ", self.names[&Sym::Fn(runs)]);
        message += match (external, ast.mutability) {
            (true, _) => "`external`",
            (false, Mutability::View) => "`view`",
            (false, _) => "neither `view` nor `pure`",
        };
        if !external {
            message += &format!(", from a `{}` function", may.keyword());
        }
        self.refused = Some(Diag::new(span, message).note(ast.name.span, "declared here"));
    }

    fn stmts(&mut self, stmts: &mut [ir::Stmt]) {
        for stmt in stmts {
            match &mut stmt.kind {
                StmtKind::Let { value, .. } | StmtKind::LetTuple { value, .. } => self.expr(value),
                StmtKind::Assign { place, value } | StmtKind::OpAssign { place, value, .. } => {
                    self.expr(value);
                    self.place(place);
                }
                StmtKind::AssignTuple { places, value } => {
                    self.expr(value);
                    places.iter_mut().flatten().for_each(|p| self.place(p));
                }
                StmtKind::Expr(e) | StmtKind::Require(e) | StmtKind::Assert(e) => self.expr(e),
                StmtKind::If { cond, then_body, else_body } => {
                    self.expr(cond);
                    self.stmts(then_body);
                    self.stmts(else_body);
                }
                StmtKind::While { cond, body } => {
                    self.expr(cond);
                    self.stmts(body);
                }
                StmtKind::ForRange { start, end, body, .. } => {
                    self.expr(start);
                    self.expr(end);
                    self.stmts(body);
                }
                StmtKind::ForEach { array, body, .. } => {
                    self.expr(array);
                    self.stmts(body);
                }
                StmtKind::Return(value) => value.iter_mut().for_each(|e| self.expr(e)),
                StmtKind::Break | StmtKind::Continue | StmtKind::Revert => {}
                StmtKind::Emit { event, args } => {
                    *event = self.events[event];
                    args.iter_mut().for_each(|e| self.expr(e));
                }
            }
        }
    }

    fn place(&mut self, place: &mut Place) {
        if let Place::Storage { field, .. } = place {
            *field = self.fields[field];
        }
        place_exprs(place, &mut |e| self.expr(e));
    }

    fn expr(&mut self, e: &mut Expr) {
        match &mut e.kind {
            ExprKind::Call { function, args } => {
                *function = self.callee(*function, e.span);
                args.iter_mut().for_each(|a| self.expr(a));
            }
            ExprKind::Load(place) => self.place(place),
            kind => parts(kind, &mut |e| self.expr(e)),
        }
    }
}

/// Replaces each local by the one at its index in `held`.
fn rename(e: &mut Expr, held: &[LocalId]) {
    if let ExprKind::Load(Place::Local { local, .. }) = &mut e.kind {
        *local = held[*local];
    }
    parts(&mut e.kind, &mut |e| rename(e, held));
}

/// The expressions directly inside an expression.
fn parts(kind: &mut ExprKind, visit: &mut dyn FnMut(&mut Expr)) {
    match kind {
        ExprKind::Const(_) | ExprKind::Caller | ExprKind::This => {}
        ExprKind::Load(place) => place_exprs(place, visit),
        ExprKind::Project(e, part) => {
            visit(e);
            projection_exprs(part, visit);
        }
        ExprKind::Unary(_, e) | ExprKind::Convert(e) | ExprKind::Repeat(e) => visit(e),
        ExprKind::Binary(_, a, b) => [a, b].into_iter().for_each(|e| visit(e)),
        ExprKind::Conditional(a, b, c) => [a, b, c].into_iter().for_each(|e| visit(e)),
        ExprKind::Struct(fields) => fields.iter_mut().for_each(|(_, e)| visit(e)),
        ExprKind::Array(es) | ExprKind::Tuple(es) => es.iter_mut().for_each(visit),
        ExprKind::Call { args, .. } | ExprKind::Item { args, .. } => args.iter_mut().for_each(visit),
    }
}

fn place_exprs(place: &mut Place, visit: &mut dyn FnMut(&mut Expr)) {
    match place {
        Place::Local { path, .. } => path.iter_mut().for_each(|p| projection_exprs(p, visit)),
        Place::Storage { keys, .. } => keys.iter_mut().for_each(visit),
    }
}

fn projection_exprs(part: &mut Projection, visit: &mut dyn FnMut(&mut Expr)) {
    if let Projection::Index { index, .. } = part {
        visit(index);
    }
}
