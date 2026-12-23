//! The checker: names, types, conversions, visibility, mutability and inheritance.
//!
//! It checks every declaration of every file, and then keeps what the deployed contract reaches:
//!
//! 1. `decls` lists the declarations and gives each file its names.
//! 2. `contracts` linearizes the contracts and gives each its members, and `overrides` applies the override rules.
//! 3. `types` resolves types and constants. `consts` computes values.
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
mod overrides;
mod types;

use std::collections::HashMap;
use std::thread;

use super::ast;
use super::ir::{Method, Program, Ty};
use super::load::Loaded;
use super::source::{Diag, LangError, Span};
use body::Body;
use decls::{At, Decls, Home, Owner};
use link::Checked;
use types::{Cx, FieldTypes, Signature, unique};

/// The checker recurses over expressions, blocks, types and chains of constants. The parser and `types` limit how
/// deep each goes, and this much stack holds the deepest of them. The system commits only the pages that are used.
const STACK: usize = 256 << 20;

/// The most indexed fields of an event. The EVM's largest log has four topics, and the signature takes one.
const MAX_INDEXED: usize = 3;
/// The most parameters of an item. Each is up to two limbs, and all of them are on the EVM stack at once.
const MAX_ITEM_PARAMS: usize = 8;

/// Checks a whole program and resolves it. If the system cannot start the checker's thread, the error is at the start
/// of the root file.
pub fn check(loaded: &Loaded) -> Result<Program, LangError> {
    let result = thread::scope(|scope| {
        let checker = thread::Builder::new().name("check".to_owned()).stack_size(STACK);
        match checker.spawn_scoped(scope, || program(loaded)) {
            Ok(checker) => checker.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
            Err(e) => Err(Diag::new(Span::default(), format!("cannot start a thread to check the program: {e}"))),
        }
    });
    result.map_err(|diag| loaded.sources.error(diag))
}

fn program(loaded: &Loaded) -> Result<Program, Diag> {
    let decls = Decls::collect(loaded)?;
    let deployed = decls.deployed()?;
    let (lineages, order) = contracts::lineages(&decls)?;
    let mut cx = Cx::new(decls, lineages);
    cx.check_values()?;
    cx.check_modifiers()?;
    cx.fns = functions(&cx)?;
    cx.items = items(&cx)?;
    cx.fields = fields(&cx)?;
    cx.events = events(&cx)?;
    cx.errors = errors(&cx)?;
    cx.constructors = constructors(&cx)?;
    for c in order {
        cx.check_overrides(c)?;
    }
    let fns = (0..cx.decls.fns.len()).map(|f| Body::function(&cx, f)).collect::<Result<_, _>>()?;
    let mut constructors = HashMap::new();
    for (c, at) in cx.decls.contracts.iter().enumerate() {
        if at.ast.constructor.is_some() {
            constructors.insert(c, Body::constructor(&cx, c)?);
        }
    }
    link::link(&cx, &Checked { fns, constructors }, deployed, &loaded.sources)
}

/// Resolves `types`, each of which must be a word. `what` says what they are for.
fn word_types<'a>(
    cx: &Cx<'a>,
    home: Home,
    types: impl IntoIterator<Item = &'a ast::Type, IntoIter: Clone>,
    what: &str,
) -> Result<Vec<Ty>, Diag> {
    let types = types.into_iter();
    let resolved = cx.tys(home, types.clone())?;
    require(types, &resolved, Ty::is_word, &format!("{what} must be a word type"))?;
    Ok(resolved)
}

/// Refuses a type among `types` that cannot cross a call. `resolved` holds what each means.
fn require_abi<'a>(types: impl IntoIterator<Item = &'a ast::Type>, resolved: &[Ty], what: &str) -> Result<(), Diag> {
    require(types, resolved, Ty::is_abi, &format!("{what} must be a word type, `bytes` or `string`"))
}

/// Fails with `message` at the first of `types` whose meaning, in `resolved`, does not fit.
fn require<'a>(
    types: impl IntoIterator<Item = &'a ast::Type>,
    resolved: &[Ty],
    fits: impl Fn(&Ty) -> bool,
    message: &str,
) -> Result<(), Diag> {
    let misfit = types.into_iter().zip(resolved).find(|(_, ty)| !fits(ty));
    misfit.map_or(Ok(()), |(ast, _)| Err(Diag::new(ast.span, message)))
}

/// Resolves the parameters and results of every function.
fn functions(cx: &Cx) -> Result<Vec<Signature>, Diag> {
    let signature = |at: &At<ast::Function>| {
        let f = at.ast;
        let params = cx.tys(at.home, f.params.iter().map(|p| &p.ty))?;
        let results = cx.tys(at.home, &f.results)?;
        if f.is_entry() {
            require_abi(f.params.iter().map(|p| &p.ty), &params, "a parameter of an entry point")?;
            require_abi(&f.results, &results, "a result of an entry point")?;
        }
        Ok(Signature::new(params, results))
    };
    cx.decls.fns.iter().map(signature).collect()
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
        let keys = word_types(cx, at.home, &at.ast.keys, "a mapping key")?;
        let ty = word_types(cx, at.home, [&at.ast.ty], "a stored value")?.remove(0);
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
        if let Some(extra) = fields.iter().filter(|f| f.indexed).nth(MAX_INDEXED) {
            return Err(Diag::new(extra.name.span, format!("an event has at most {MAX_INDEXED} indexed fields")));
        }
        word_types(cx, at.home, fields.iter().map(|f| &f.ty), "an event field")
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
        require_abi(fields.iter().map(|(_, ty)| ty), &resolved, "an error field")?;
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
        let resolved = cx.tys(home, params.iter().map(|p| &p.ty))?;
        if at.ast.kind == ast::ContractKind::Contract {
            let what = "a constructor's parameter in a contract that is not abstract";
            require_abi(params.iter().map(|p| &p.ty), &resolved, what)?;
        }
        Ok(resolved)
    };
    cx.decls.contracts.iter().enumerate().map(types).collect()
}
