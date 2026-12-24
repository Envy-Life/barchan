//! Assembles the deployed contract: finds the functions it reaches, and the one that each call runs.

use std::collections::{HashMap, HashSet};

use crate::codegen::abi::selector;
use crate::lang::ast::{FnKind, Mutability, Visibility};
use crate::lang::ir::{
    self, Builtin, Entry, Expr, ExprKind, Field, FnId, Immutable, LocalId, Place, Program, Projection, StmtKind, Ty,
};
use crate::lang::source::{Diag, Sources, Span};

use super::body::Constructor;
use super::call::Target;
use super::decls::{Owner, Sym};
use super::place::{self, getter, immutable_getter};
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
    /// The getter of a storage field of the deployed contract, by the field's index in `Program::storage`.
    Getter(usize),
    /// The getter of an immutable, by its index in `Program::immutables`.
    ImmutableGetter(usize),
}

/// The most contracts in a chain where each creates the next. Each holds the code of those after it.
const MAX_CREATORS: usize = 16;
/// The most contracts that one holds, directly and inside others, counted once for each that creates them. Their code
/// is far larger than the EVM admits.
const MAX_CREATED: usize = 1024;

/// How far linking has gone into contracts that create others.
#[derive(Default)]
struct Creation {
    /// The contracts being linked, outermost first. Each creates the next.
    creators: Vec<usize>,
    /// How many contracts are linked, the deployed one included.
    linked: usize,
}

struct Linker<'c, 'a> {
    cx: &'c Cx<'a>,
    /// Linking a function copies its code from here.
    checked: &'c Checked,
    deployed: usize,
    /// The storage fields and events of the deployed contract: the index of each in the program, by that in `Decls`.
    fields: HashMap<usize, usize>,
    /// As `fields`, for the immutables.
    immutables: HashMap<usize, usize>,
    events: HashMap<usize, usize>,
    names: &'c HashMap<Sym, String>,
    ids: HashMap<Origin, FnId>,
    /// In the order of their ids. `link` takes them in this order, and linking one may add others.
    origins: Vec<Origin>,
    /// The errors that a reached revert names, and the contracts that the program creates, each with its first use.
    errors: Vec<usize>,
    children: Vec<(usize, Span)>,
    /// The first call that may not run what it finds in this contract.
    refused: Option<Diag>,
}

pub fn link(cx: &Cx, checked: &Checked, deployed: usize, sources: &Sources) -> Result<Program, Diag> {
    let used = cx.decls.contracts[deployed].ast.name.span;
    link_within(cx, checked, &names(cx), (deployed, used), sources, &mut Creation::default())
}

/// Links `deployed`, which the last contract of `creation` creates at `used`. `all_names` is what `names` gives.
fn link_within(
    cx: &Cx,
    checked: &Checked,
    all_names: &HashMap<Sym, String>,
    (deployed, used): (usize, Span),
    sources: &Sources,
    creation: &mut Creation,
) -> Result<Program, Diag> {
    let name = |c: usize| &cx.decls.contracts[c].ast.name;
    if let Some(start) = creation.creators.iter().position(|c| *c == deployed) {
        let cycle = creation.creators[start..].iter().chain([&deployed]).map(|c| name(*c).text.as_str());
        let cycle = format!("the cycle is {}", cycle.collect::<Vec<_>>().join(" -> "));
        let message = format!("`{}` would hold its own creation code", name(deployed).text);
        return Err(Diag::new(used, message).note(name(deployed).span, cycle));
    }
    if creation.creators.len() == MAX_CREATORS {
        return Err(Diag::new(used, format!("contracts create each other more than {MAX_CREATORS} deep")));
    }
    creation.linked += 1;
    if creation.linked > MAX_CREATED {
        let message = format!("this program holds more than {MAX_CREATED} contracts, counting each for every creator");
        return Err(Diag::new(used, message));
    }
    let linear = &cx.lineages[deployed].linear;
    let mut linker = Linker {
        cx,
        checked,
        deployed,
        fields: HashMap::new(),
        immutables: HashMap::new(),
        events: HashMap::new(),
        names: all_names,
        ids: HashMap::new(),
        origins: vec![],
        errors: vec![],
        children: vec![],
        refused: None,
    };
    let (structs, enums) = cx.type_tables(&|sym| linker.names[&sym].clone());
    let (storage, events) = linker.state(&structs)?;
    let immutables = linker.immutables();
    let (entries, names): (Vec<Entry>, Vec<Span>) = linker.entries(&storage, &structs).into_iter().unzip();
    let receive = linker.special(FnKind::Receive).map(|(f, _)| f);
    let fallback = linker.special(FnKind::Fallback);
    let has_constructor = linear.iter().any(|c| linker.checked.constructors.contains_key(c));
    let constructor = has_constructor.then(|| linker.id(Origin::Constructor(deployed)));
    let mut functions = vec![];
    while let Some(&origin) = linker.origins.get(functions.len()) {
        functions.push(match origin {
            Origin::Fn(f) => linker.function(f),
            Origin::Constructor(c) => linker.constructor(c),
            Origin::Getter(i) => getter(i, &storage[i], &structs).0,
            Origin::ImmutableGetter(i) => immutable_getter(i, &immutables[i]),
        });
    }
    if let Some(refused) = linker.refused {
        return Err(refused);
    }
    creation.creators.push(deployed);
    let children = linker.children.iter().map(|child| link_within(cx, checked, all_names, *child, sources, creation));
    let children = children.collect::<Result<_, _>>()?;
    creation.creators.pop();
    let own = cx.decls.contracts[deployed].ast.constructor.as_ref();
    let items = cx.decls.items.iter().zip(&cx.items).map(|(at, signature)| ir::Item {
        name: at.ast.name.text.clone(),
        params: signature.params.clone(),
        results: signature.result.components().to_vec(),
        span: at.ast.span,
    });
    let contracts = cx.decls.contracts.iter().enumerate();
    let contracts =
        contracts.map(|(c, at)| ir::ContractDef { name: linker.names[&Sym::Contract(c)].clone(), file: at.home.file });
    let program = Program {
        name: linker.names[&Sym::Contract(deployed)].clone(),
        sources: sources.clone(),
        structs,
        enums,
        contracts: contracts.collect(),
        packing: cx.decls.contracts[deployed].ast.layout.as_ref().and_then(|l| l.packing),
        storage,
        immutables,
        events,
        errors: linker.error_defs(),
        items: items.collect(),
        functions,
        entries,
        receive,
        fallback,
        constructor,
        payable_constructor: own.is_some_and(|k| k.payable),
        children,
        linearization: linear.iter().map(|c| linker.names[&Sym::Contract(*c)].clone()).collect(),
    };
    check_selectors(&program, &names)?;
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
    // For each function name in each scope, its first function and how many there are so far.
    let mut overloads: HashMap<(usize, Owner, &str), (Sym, usize)> = HashMap::new();
    // An owner comes before its members.
    for sym in syms.chain((0..decls.fns.len()).map(Sym::Fn)) {
        if let Sym::Fn(f) = sym {
            let at = decls.fns[f];
            let scope = (at.home.file, at.home.owner, at.ast.name.text.as_str());
            let (first, count) = overloads.entry(scope).or_insert((sym, 0));
            *count += 1;
            if *count > 1 {
                // The Yul generator numbers the parts of a large function with a single `$`.
                names.insert(sym, format!("{}$${count}", names[first]));
                continue;
            }
        }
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

fn event(cx: &Cx, i: usize) -> ir::Event {
    let ast = cx.decls.events[i].ast;
    let fields = ast.fields.iter().zip(&cx.events[i]);
    let fields = fields.map(|(f, ty)| ir::EventField { name: f.name.text.clone(), ty: ty.clone(), indexed: f.indexed });
    ir::Event { name: ast.name.text.clone(), anonymous: ast.anonymous, fields: fields.collect(), span: ast.span }
}

/// Refuses two entry points with one selector. `names` says where each entry's name stands.
fn check_selectors(program: &Program, names: &[Span]) -> Result<(), Diag> {
    let mut selectors: HashMap<[u8; 4], (&Entry, Span)> = HashMap::new();
    for (entry, &span) in program.entries.iter().zip(names) {
        let selector = selector(&program.signature(entry));
        if let Some((other, other_span)) = selectors.insert(selector, (entry, span)) {
            let message = format!("`{}` and `{}` have the same selector", entry.name, other.name);
            let note = format!("both are 0x{}", hex::encode(selector));
            return Err(Diag::new(span, message).note(other_span, note));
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

    /// The storage fields and the events of the deployed contract and its bases, most base-like contract first. Also
    /// numbers them, and lists the errors that these contracts declare.
    fn state(&mut self, structs: &[ir::StructDef]) -> Result<(Vec<Field>, Vec<ir::Event>), Diag> {
        let cx = self.cx;
        let name = |c| self.names[&Sym::Contract(c)].clone();
        let (fields, storage) = place::fields(cx, self.deployed, structs, &name)?;
        self.fields = fields;
        let mut events = vec![];
        for &c in cx.lineages[self.deployed].linear.iter().rev() {
            for &(_, sym) in &cx.decls.contract_members[c].list {
                match sym {
                    Sym::Event(i) => {
                        self.events.insert(i, events.len());
                        events.push(event(cx, i));
                    }
                    Sym::Error(i) => self.errors.push(i),
                    _ => {}
                }
            }
        }
        Ok((storage, events))
    }

    /// The immutables of the deployed contract and its bases. Also numbers them.
    fn immutables(&mut self) -> Vec<Immutable> {
        let name = |c| self.names[&Sym::Contract(c)].clone();
        let (numbers, immutables) = place::immutables(self.cx, self.deployed, &name);
        self.immutables = numbers;
        immutables
    }

    /// The errors of the ABI, each once.
    fn error_defs(&self) -> Vec<ir::ErrorDef> {
        let mut seen = HashSet::new();
        let errors = self.errors.iter().filter(|i| seen.insert(**i)).map(|&i| {
            let ast = self.cx.decls.errors[i].ast;
            let types = self.cx.errors[i].iter().cloned();
            let fields = ast.fields.iter().map(|(name, _)| name.text.clone()).zip(types).collect();
            ir::ErrorDef { name: ast.name.text.clone(), fields, span: ast.span }
        });
        errors.collect()
    }

    /// The origin of entry `f` of `Decls::fns`, which may be a getter.
    fn origin(&self, f: usize) -> Origin {
        let Some(field) = self.cx.decls.getters.get(&f) else { return Origin::Fn(f) };
        match self.immutables.get(field) {
            Some(immutable) => Origin::ImmutableGetter(*immutable),
            None => Origin::Getter(self.fields[field]),
        }
    }

    /// The external interface, ordered by name and then by signature. Each entry comes with the place of its name.
    fn entries(&mut self, storage: &[Field], structs: &[ir::StructDef]) -> Vec<(Entry, Span)> {
        let cx = self.cx;
        let mut entries = vec![];
        for (name, functions) in &cx.lineages[self.deployed].functions {
            let functions = functions.iter().filter(|f| cx.is_entry(**f));
            entries.extend(functions.map(|f| (*name, cx.signature(name, &cx.fns[*f].params), *f)));
        }
        entries.sort_unstable();
        // The functions take their ids in the order of the entries, and the getters then in that of the fields and
        // immutables.
        let mut origins: Vec<Origin> = entries.iter().map(|(.., f)| self.origin(*f)).collect();
        origins.sort_by_key(|origin| match origin {
            Origin::Getter(field) => (1, *field),
            Origin::ImmutableGetter(immutable) => (2, *immutable),
            _ => (0, 0),
        });
        for origin in origins {
            self.id(origin);
        }
        let entry = |(name, _, f): (&str, String, usize)| {
            let origin = self.origin(f);
            let entry = Entry {
                name: name.to_owned(),
                function: self.ids[&origin],
                mutability: cx.decls.fns[f].ast.mutability,
                getter: match origin {
                    Origin::Getter(i) => Some(getter(i, &storage[i], structs).1),
                    Origin::ImmutableGetter(_) => Some(vec![String::new()]),
                    _ => None,
                },
            };
            (entry, cx.decls.name(Sym::Fn(f)).span)
        };
        entries.into_iter().map(entry).collect()
    }

    /// The most derived `receive` or `fallback`.
    fn special(&mut self, kind: FnKind) -> Option<(FnId, Mutability)> {
        let cx = self.cx;
        let mut functions = cx.lineages[self.deployed].functions.values().flatten().copied();
        let f = functions.find(|f| cx.decls.fns[*f].ast.kind == kind)?;
        Some((self.id(Origin::Fn(f)), cx.decls.fns[f].ast.mutability))
    }

    fn function(&mut self, f: usize) -> ir::Function {
        let at = self.cx.decls.fns[f];
        let (locals, mut body) = self.checked.fns[f].clone();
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
        let own = self.checked.constructors.get(&c);
        if let Some(own) = own {
            function.params = (0..own.params).collect();
            function.locals = own.locals.clone();
        }
        if c == self.deployed {
            self.base_constructors(&mut function);
        }
        if let Some(own) = own {
            let mut body = own.body.clone();
            self.stmts(&mut body);
            function.body.extend(body);
        }
        function
    }

    /// Adds the base constructors' arguments and calls to the deployed contract's constructor.
    fn base_constructors(&mut self, function: &mut ir::Function) {
        let (cx, checked) = (self.cx, self.checked);
        let linear = &cx.lineages[self.deployed].linear;
        // The locals that hold each constructor's parameters.
        let mut params: HashMap<usize, Vec<LocalId>> = HashMap::from([(self.deployed, function.params.clone())]);
        for giver in linear {
            let Some(constructor) = checked.constructors.get(giver) else { continue };
            for (base, args) in &constructor.arguments {
                let mut locals = vec![];
                for (param, value) in checked.constructors[base].locals.iter().zip(args) {
                    let mut value = value.clone();
                    // The argument uses the giver's own parameters, which other locals hold here.
                    rename(&mut value, params.get(giver).map_or(&[], Vec::as_slice));
                    self.expr(&mut value);
                    let name = format!("{}.{}", self.names[&Sym::Contract(*base)], param.name);
                    let local = function.locals.len();
                    let span = value.span;
                    function.locals.push(ir::Local { name, ty: param.ty.clone(), mutable: false, span });
                    locals.push(local);
                    function.body.push(ir::Stmt { kind: StmtKind::Let { local, value }, span });
                }
                params.insert(*base, locals);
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
        let target = cx.calls.borrow()[call];
        let runs = match target {
            Target::Exact(f) => f,
            Target::Virtual(f) => cx.most_derived(self.deployed, f),
            Target::Super { function, from, may } => {
                let next = cx.next_after(self.deployed, from, function);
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
        if self.refused.is_some() || (ast.mutability.effects() <= may && !external) {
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
                StmtKind::Push { place, value } => {
                    value.iter_mut().for_each(|e| self.expr(e));
                    self.place(place);
                }
                StmtKind::Pop(place) | StmtKind::Delete(place) => self.place(place),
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
                StmtKind::RevertWith(e) => {
                    if let Some(&error) = self.cx.reverts.borrow().get(&e.span) {
                        // A signature stands for one ABI entry, whichever declaration gives it.
                        let signature = self.cx.error_signature(error);
                        if !self.errors.iter().any(|i| self.cx.error_signature(*i) == signature) {
                            self.errors.push(error);
                        }
                    }
                    self.expr(e);
                }
                StmtKind::Try(attempt) => {
                    self.expr(&mut attempt.call);
                    self.stmts(&mut attempt.body);
                    attempt.catches_mut().for_each(|c| self.stmts(&mut c.body));
                }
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
        if let Place::Immutable(i) = place {
            *i = self.immutables[i];
        }
        place_exprs(place, &mut |e| self.expr(e));
    }

    fn expr(&mut self, e: &mut Expr) {
        match &mut e.kind {
            ExprKind::Call { function, args } => {
                *function = self.callee(*function, e.span);
                args.iter_mut().for_each(|a| self.expr(a));
            }
            ExprKind::Load(place) | ExprKind::StoredLength(place) => self.place(place),
            ExprKind::Builtin { op, args } => {
                if let Builtin::Create { child, .. } | Builtin::CreationCode(child) = op {
                    let known = self.children.iter().position(|(c, _)| c == child);
                    *child = known.unwrap_or_else(|| {
                        self.children.push((*child, e.span));
                        self.children.len() - 1
                    });
                }
                args.iter_mut().for_each(|a| self.expr(a));
            }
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
        ExprKind::Load(place) | ExprKind::StoredLength(place) => place_exprs(place, visit),
        ExprKind::Project(e, part) => {
            visit(e);
            projection_exprs(part, visit);
        }
        ExprKind::Unary(_, e) | ExprKind::Convert(e) | ExprKind::Repeat(e) => visit(e),
        ExprKind::Binary(_, a, b) | ExprKind::RepeatList(a, b) => [a, b].into_iter().for_each(|e| visit(e)),
        ExprKind::Conditional(a, b, c) => [a, b, c].into_iter().for_each(|e| visit(e)),
        ExprKind::Struct(fields) => fields.iter_mut().for_each(|(_, e)| visit(e)),
        ExprKind::Array(es) | ExprKind::Tuple(es) => es.iter_mut().for_each(visit),
        ExprKind::Call { args, .. } | ExprKind::Item { args, .. } | ExprKind::Builtin { args, .. } => {
            args.iter_mut().for_each(visit)
        }
    }
}

fn place_exprs(place: &mut Place, visit: &mut dyn FnMut(&mut Expr)) {
    match place {
        Place::Local { path, .. } => path.iter_mut().for_each(|p| projection_exprs(p, visit)),
        Place::Storage { keys, path, .. } => {
            keys.iter_mut().for_each(&mut *visit);
            path.iter_mut().for_each(|p| projection_exprs(p, visit));
        }
        Place::Immutable(_) => {}
    }
}

fn projection_exprs(part: &mut Projection, visit: &mut dyn FnMut(&mut Expr)) {
    match part {
        Projection::Index { index: e, .. } | Projection::Element(e) | Projection::Key(e) => visit(e),
        Projection::Field(_) => {}
    }
}
