//! The checker: names, types, conversions, visibility, mutability and inheritance.
//!
//! It checks every declaration of every file, and then keeps what the deployed contract reaches:
//!
//! 1. `decls` lists the declarations and gives each file its names.
//! 2. `contracts` linearizes the contracts and gives each its members, and `overrides` applies the override rules.
//! 3. `types` resolves types and constants. `consts` computes values. `overload` tells functions of one name apart.
//! 4. `body`, `expr`, `call` and `builtin` check code. Their calls still name the function that the source names.
//! 5. `link` finds the function that each call runs in the deployed contract.

mod body;
mod builtin;
mod call;
mod consts;
mod contracts;
mod decls;
mod expr;
mod link;
mod overload;
mod overrides;
mod place;
mod types;

pub use decls::LocalType;

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::ast::{self, FieldKind};
use super::ir::{Method, Program, Ty};
use super::load::Loaded;
use super::on_deep_stack;
use super::source::{Diag, LangError, Span};
use body::{Body, Constructor};
use decls::{At, Decls, Home, Names, Owner};
use link::Checked;
use types::{Cx, FieldTypes, Signature, require_key, unique};

/// The most indexed fields of an event. The EVM's largest log has four topics, and the signature takes one.
const MAX_INDEXED: usize = 3;
/// An anonymous event leaves the signature's topic to a field.
const MAX_ANONYMOUS_INDEXED: usize = 4;
/// The most parameters of an item. Each is up to two limbs, and all of them are on the EVM stack at once.
const MAX_ITEM_PARAMS: usize = 8;

/// Checks a whole program and resolves it. If the system cannot start the checker's thread, the error is at the start
/// of the root file.
pub fn check(loaded: &Loaded) -> Result<Program, LangError> {
    let result = on_deep_stack(|| program(loaded)).unwrap_or_else(|reason| Err(Diag::new(Span::default(), reason)));
    result.map_err(|diag| loaded.sources.error(diag))
}

fn program(loaded: &Loaded) -> Result<Program, Diag> {
    let decls = Decls::collect(loaded, Rc::default())?;
    let deployed = decls.deployed()?;
    let (cx, order) = declarations(decls)?;
    for c in order {
        cx.check_overrides(c)?;
    }
    let fns = (0..cx.decls.fns.len()).map(|f| Body::function(&cx, f)).collect::<Result<_, _>>()?;
    link::link(&cx, &Checked { fns, constructors: constructor_bodies(&cx)? }, deployed, &loaded.sources)
}

/// What the checker finds in a program that may be unfinished.
#[derive(Debug, Default)]
pub(super) struct Survey {
    /// The first error in a declaration. The code was not checked if there is one.
    pub declaration: Option<Diag>,
    /// For each function, constructor and contract, its first error.
    pub code: Vec<Diag>,
    /// The declared name that each used name means.
    pub uses: HashMap<Span, Span>,
    /// The used names that mean nothing.
    pub unknown: HashSet<Span>,
    pub locals: HashMap<Span, LocalType>,
}

/// Checks as much of a program as it can. `deploys` says that the root file must define the contract to deploy. A
/// program without errors here is one that `check` accepts, and the reverse.
pub(super) fn survey(loaded: &Loaded, deploys: bool) -> Survey {
    let names: Rc<Names> = Rc::default();
    let mut code = vec![];
    let declaration = survey_with(loaded, deploys, &names, &mut code).err();
    let Names { uses, unknown, locals } = &*names;
    Survey { declaration, code, uses: uses.take(), unknown: unknown.take(), locals: locals.take() }
}

fn survey_with(loaded: &Loaded, deploys: bool, names: &Rc<Names>, code: &mut Vec<Diag>) -> Result<(), Diag> {
    let decls = Decls::collect(loaded, names.clone())?;
    let deployed = deploys.then(|| decls.deployed()).transpose();
    let (cx, order) = declarations(decls)?;
    code.extend(order.into_iter().filter_map(|c| cx.check_overrides(c).err()));
    let mut fns = vec![];
    for f in 0..cx.decls.fns.len() {
        match Body::function(&cx, f) {
            Ok(body) => fns.push(body),
            Err(diag) => code.push(diag),
        }
    }
    let constructors = constructor_bodies(&cx).map_err(|diag| code.push(diag));
    match deployed {
        Err(diag) => code.push(diag),
        // The linker needs the code of every function.
        Ok(Some(deployed)) if code.is_empty() => {
            let constructors = constructors.expect("it left no error");
            code.extend(link::link(&cx, &Checked { fns, constructors }, deployed, &loaded.sources).err());
        }
        Ok(_) => {}
    }
    Ok(())
}

/// Checks every declaration but not the code. Also returns the contracts, each after its bases.
fn declarations(decls: Decls) -> Result<(Cx, Vec<usize>), Diag> {
    let (lineages, order) = contracts::lineages(&decls)?;
    let mut cx = Cx::new(decls, lineages);
    cx.check_values()?;
    cx.check_modifiers()?;
    cx.fns = functions(&cx)?;
    cx.resolve_overloads(&order)?;
    cx.items = items(&cx)?;
    cx.fields = fields(&cx)?;
    cx.events = events(&cx)?;
    cx.errors = errors(&cx)?;
    cx.constructors = constructors(&cx)?;
    Ok((cx, order))
}

fn constructor_bodies(cx: &Cx) -> Result<HashMap<usize, Constructor>, Diag> {
    let mut constructors = HashMap::new();
    for (c, at) in cx.decls.contracts.iter().enumerate() {
        if at.ast.constructor.is_some() {
            constructors.insert(c, Body::constructor(cx, c)?);
        }
    }
    Ok(constructors)
}

/// Resolves the parameters and results of every function.
fn functions(cx: &Cx) -> Result<Vec<Signature>, Diag> {
    let signature = |(i, at): (usize, &At<ast::Function>)| {
        if let Some(field) = cx.decls.getters.get(&i) {
            return cx.getter_signature(*field);
        }
        let f = at.ast;
        let params = cx.tys(at.home, f.params.iter().map(|p| &p.ty))?;
        let results = cx.tys(at.home, &f.results)?;
        Ok(Signature::new(params, results))
    };
    cx.decls.fns.iter().enumerate().map(signature).collect()
}

fn items(cx: &Cx) -> Result<Vec<Signature>, Diag> {
    let signature = |at: &At<ast::Item>| {
        let params = cx.tys(at.home, &at.ast.params)?;
        let results = cx.tys(at.home, &at.ast.results)?;
        if params.len() > MAX_ITEM_PARAMS {
            let message = format!("an item takes at most {MAX_ITEM_PARAMS} parameters, not {}", params.len());
            return Err(Diag::new(at.ast.name.span, message));
        }
        if let Some(i) = params.iter().position(|ty| !matches!(ty, Ty::Uint(256 | 64))) {
            return Err(Diag::new(at.ast.params[i].span, "an item's parameters are `uint256` or `uint64`"));
        }
        if let Some(i) = results.iter().position(|ty| !matches!(ty, Ty::Uint(256) | Ty::Bool)) {
            return Err(Diag::new(at.ast.results[i].span, "an item's results are `uint256` or `bool`"));
        }
        Ok(Signature::new(params, results))
    };
    cx.decls.items.iter().map(signature).collect()
}

fn fields(cx: &Cx) -> Result<Vec<FieldTypes>, Diag> {
    let types = |at: &At<ast::Storage>| {
        let keys = cx.tys(at.home, &at.ast.keys)?;
        at.ast.keys.iter().zip(&keys).try_for_each(|(ast, ty)| require_key(ty, ast.span))?;
        let ty = cx.stored_ty(at.home, &at.ast.ty)?;
        if at.ast.kind == FieldKind::Immutable && !ty.is_word() {
            let message = format!("an immutable holds one word, not `{}`", cx.show(&ty));
            return Err(Diag::new(at.ast.ty.span, message));
        }
        let transient = at.ast.kind == FieldKind::Transient;
        if transient && (!keys.is_empty() || !ty.is_word()) {
            return Err(Diag::new(at.ast.ty.span, "a transient field holds one word"));
        }
        if let (true, Some(slot)) = (transient, &at.ast.slot) {
            return Err(Diag::new(slot.span, "a transient field cannot choose its slot"));
        }
        let slot = at.ast.slot.as_ref().map(|e| Body::constant(cx, at.home).slot(e)).transpose()?;
        Ok(FieldTypes { keys, ty, slot })
    };
    cx.decls.storage.iter().map(types).collect()
}

/// Resolves the field types of every event.
fn events(cx: &Cx) -> Result<Vec<Vec<Ty>>, Diag> {
    let types = |at: &At<ast::Event>| {
        let fields = &at.ast.fields;
        let mut seen = HashMap::new();
        fields.iter().try_for_each(|f| unique(&mut seen, &f.name))?;
        let most = if at.ast.anonymous { MAX_ANONYMOUS_INDEXED } else { MAX_INDEXED };
        if let Some(extra) = fields.iter().filter(|f| f.indexed).nth(most) {
            let what = if at.ast.anonymous { "an anonymous event" } else { "an event" };
            return Err(Diag::new(extra.name.span, format!("{what} has at most {most} indexed fields")));
        }
        cx.tys(at.home, fields.iter().map(|f| &f.ty))
    };
    cx.decls.events.iter().map(types).collect()
}

/// Resolves the field types of every error.
fn errors(cx: &Cx) -> Result<Vec<Vec<Ty>>, Diag> {
    let types = |at: &At<ast::Error>| {
        let fields = &at.ast.fields;
        let mut seen = HashMap::new();
        fields.iter().try_for_each(|(name, _)| unique(&mut seen, name))?;
        let resolved = cx.tys(at.home, fields.iter().map(|(_, ty)| ty))?;
        let name = &at.ast.name;
        if matches!(name.text.as_str(), "Error" | "Panic") {
            let message = format!("`{}` is built in, so a program cannot declare it", name.text);
            return Err(Diag::new(name.span, message));
        }
        // Solidity's tools take these two for no error at all.
        let method = Method { signature: cx.signature(&name.text, &resolved) };
        if matches!(method.selector(), [0, 0, 0, 0] | [0xff, 0xff, 0xff, 0xff]) {
            let message = format!("the selector of `{}` is reserved; rename it", method.signature);
            return Err(Diag::new(name.span, message));
        }
        Ok(resolved)
    };
    cx.decls.errors.iter().map(types).collect()
}

/// Resolves the constructor parameters of every contract.
fn constructors(cx: &Cx) -> Result<Vec<Vec<Ty>>, Diag> {
    let types = |(c, at): (usize, &At<ast::Contract>)| {
        let home = Home { file: at.home.file, owner: Owner::Contract(c) };
        let params = at.ast.constructor.as_ref().map_or(&[][..], |k| k.params.as_slice());
        cx.tys(home, params.iter().map(|p| &p.ty))
    };
    cx.decls.contracts.iter().enumerate().map(types).collect()
}
