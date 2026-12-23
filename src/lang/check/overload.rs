//! Overloads: which functions one name stands for, and which of them a call means.
//!
//! A name stands for several functions if their parameter types differ. A function that overrides another has its name
//! and parameter types, so it takes its place. `Cx::forms` numbers each combination of a name and parameter types.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

use num_bigint::BigInt;

use crate::lang::ast::{self, BinOp, FnKind, Name, Visibility};
use crate::lang::ir::{Expr, Ty};
use crate::lang::source::{Diag, Span};

use super::body::Body;
use super::consts::{self, Literal};
use super::decls::{Home, Owner, Sym, duplicate};
use super::expr::{Shape, shape};
use super::types::{Cx, admits, admits_unary, common, implicit};

impl<'a> Cx<'a> {
    /// Numbers the forms of all functions, refuses two functions of one form in one scope, and finds what each contract
    /// inherits by form. `order` lists each contract after its bases.
    pub fn resolve_overloads(&mut self, order: &[usize]) -> Result<(), Diag> {
        let mut first: HashMap<(&str, &[Ty]), usize> = HashMap::new();
        let forms = self.decls.fns.iter().enumerate();
        let forms = forms.map(|(f, at)| *first.entry((&at.ast.name.text, self.told_apart_by(f))).or_insert(f));
        self.forms = forms.collect();
        self.check_duplicates()?;
        for &c in order {
            let mut lineage = std::mem::take(&mut self.lineages[c]);
            for functions in lineage.functions.values_mut() {
                *functions = self.distinct(functions)?;
            }
            lineage.inherited = self.inherited(&lineage.bases);
            self.lineages[c] = lineage;
        }
        Ok(())
    }

    /// The parameter types that tell `f` from the others of its name. A contract has one `receive` and one `fallback`,
    /// whatever a `fallback` takes.
    fn told_apart_by(&self, f: usize) -> &[Ty] {
        if self.decls.fns[f].ast.kind == FnKind::Named { &self.fns[f].params } else { &[] }
    }

    fn check_duplicates(&self) -> Result<(), Diag> {
        let declared = |f: usize| self.decls.name(Sym::Fn(f)).span;
        // The functions of one name in one scope, each with the place that gives it the name there.
        type Scope<'n> = (&'n str, Vec<(usize, Span)>);
        let own = self.decls.library_members.iter().chain(&self.decls.contract_members).flat_map(|m| &m.functions);
        let own = own.map(|(name, all)| (*name, all.iter().map(|f| (*f, declared(*f))).collect()));
        let in_files = self.decls.file_functions.iter().flatten().map(|(name, all)| (*name, all.clone()));
        let scopes = own.chain(in_files).filter(|(_, all): &Scope| all.len() > 1);
        let mut found = vec![];
        for (name, functions) in scopes {
            // An import can give functions of several names one name, so forms do not decide here.
            let mut seen: HashMap<&[Ty], (usize, Span)> = HashMap::new();
            for (f, span) in functions {
                if let Some((g, other)) = seen.insert(self.told_apart_by(f), (f, span)) {
                    let imported = span != declared(f) || other != declared(g);
                    let both_named = [f, g].iter().all(|f| self.decls.fns[*f].ast.kind == FnKind::Named);
                    let text = name.to_owned();
                    found.push((
                        span.file,
                        span.start,
                        duplicate(&Name { text, span }, other, both_named && !imported),
                    ));
                }
            }
        }
        // The first error in the sources, whatever order the maps have.
        found.into_iter().min_by_key(|(file, start, _)| (*file, *start)).map_or(Ok(()), |(.., diag)| Err(diag))
    }

    /// `Lineage::inherited` of a contract with these direct bases, which have theirs.
    fn inherited(&self, bases: &[usize]) -> HashMap<usize, Vec<usize>> {
        let mut inherited: HashMap<usize, Vec<usize>> = HashMap::new();
        for &b in bases {
            let functions = self.decls.contract_members[b].functions.values().flatten().copied();
            let own: Vec<usize> = functions.filter(|f| !self.decls.is_private(Sym::Fn(*f))).collect();
            let replaced: HashSet<usize> = own.iter().map(|f| self.forms[*f]).collect();
            let passed_on = self.lineages[b].inherited.iter().filter(|(form, _)| !replaced.contains(form));
            for f in own.into_iter().chain(passed_on.flat_map(|(_, functions)| functions.iter().copied())) {
                let list = inherited.entry(self.forms[f]).or_default();
                if !list.contains(&f) {
                    list.push(f);
                }
            }
        }
        inherited
    }

    /// The parameter types of `f`. A constant may need them before `Cx::fns` is filled.
    pub fn params(&self, f: usize) -> Result<Cow<'_, [Ty]>, Diag> {
        if let Some(signature) = self.fns.get(f) {
            return Ok(Cow::Borrowed(&signature.params));
        }
        if let Some(field) = self.decls.getters.get(&f) {
            return Ok(Cow::Owned(self.getter_signature(*field)?.params));
        }
        let at = self.decls.fns[f];
        self.tys(at.home, at.ast.params.iter().map(|p| &p.ty)).map(Cow::Owned)
    }

    /// Keeps the first function of each form.
    pub fn distinct(&self, functions: &[usize]) -> Result<Vec<usize>, Diag> {
        if functions.len() < 2 {
            return Ok(functions.to_vec());
        }
        if !self.forms.is_empty() {
            let mut seen = HashSet::new();
            return Ok(functions.iter().copied().filter(|f| seen.insert(self.forms[*f])).collect());
        }
        let (mut seen, mut kept) = (HashSet::new(), vec![]);
        for &f in functions {
            if seen.insert(self.params(f)?.into_owned()) {
                kept.push(f);
            }
        }
        Ok(kept)
    }

    /// The functions that a plain name means at `home`, as `lookup` finds them.
    pub fn functions_at(&self, home: Home, name: &str) -> Vec<usize> {
        let members = match home.owner {
            Owner::File => None,
            Owner::Library(l) => self.decls.library_members[l].functions.get(name),
            Owner::Contract(c) => self.lineages[c].functions.get(name),
        };
        let in_file = || self.decls.file_functions[home.file].get(name).into_iter().flatten().map(|(f, _)| *f);
        members.cloned().unwrap_or_else(|| in_file().collect())
    }

    /// The functions that `base.name` means at `home`. A contract that declares some of the name means only those, as in
    /// Solidity, and otherwise the inherited ones.
    pub fn functions_of(&self, home: Home, base: Sym, name: &str) -> Vec<usize> {
        let visible = |functions: Option<&Vec<usize>>, inside: bool| -> Vec<usize> {
            let functions = functions.into_iter().flatten().copied();
            functions.filter(|f| inside || !self.decls.is_private(Sym::Fn(*f))).collect()
        };
        match base {
            Sym::Library(l) => {
                visible(self.decls.library_members[l].functions.get(name), home.owner == Owner::Library(l))
            }
            Sym::Contract(c) => {
                let inside = home.owner == Owner::Contract(c);
                let own = visible(self.decls.contract_members[c].functions.get(name), inside);
                if own.is_empty() { visible(self.lineages[c].functions.get(name), inside) } else { own }
            }
            _ => vec![],
        }
    }

    /// Leaves out the `external` functions, which a plain call does not see, unless there are no others.
    pub fn callable(&self, mut functions: Vec<usize>) -> Vec<usize> {
        let external = |f: &usize| self.decls.visibility(*f) == Some(Visibility::External);
        if functions.iter().all(external) {
            functions.truncate(1);
        } else {
            functions.retain(|f| !external(f));
        }
        functions
    }

    /// The function with its parameter types, as the source spells them: `f(uint8, [bool])`.
    pub fn show_function(&self, f: usize) -> String {
        let params: Vec<String> = self.fns[f].params.iter().map(|ty| self.show(ty)).collect();
        format!("{}({})", self.decls.name(Sym::Fn(f)).text, params.join(", "))
    }

    /// Function `f` of contract `c`: by its name alone if no other function there has it.
    pub fn show_member(&self, c: usize, f: usize) -> String {
        let name = &self.decls.name(Sym::Fn(f)).text;
        let overloaded = self.lineages[c].functions.get(name.as_str()).is_some_and(|all| all.len() > 1);
        if overloaded { self.show_function(f) } else { name.clone() }
    }

    /// Adds a note for each function that a name may mean. A constant may need them before their types are known.
    pub fn candidates(&self, diag: Diag, functions: &[usize]) -> Diag {
        functions.iter().fold(diag, |diag, &f| {
            let shown = if self.fns.is_empty() {
                "a candidate".to_owned()
            } else {
                format!("a candidate: `{}`", self.show_function(f))
            };
            diag.note(self.decls.name(Sym::Fn(f)).span, shown)
        })
    }
}

/// The function that a call means. `known` holds the arguments that had to be checked to find it.
pub struct Choice {
    pub function: usize,
    pub known: Vec<Option<Expr>>,
}

/// How to read an argument that takes its type from the parameter.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reading {
    /// As Solidity does. An overloaded call then never means another function here than it does there.
    Solidity,
    /// By this language's own conversions, which take a few more literals.
    Own,
}

impl<'a> Body<'_, 'a> {
    /// Chooses the function among `functions`, which `name` means, by the number of arguments and their types.
    pub fn choose(&mut self, name: &Name, functions: &[usize], args: &'a [ast::Expr]) -> Result<Choice, Diag> {
        if let [function] = *functions {
            return Ok(Choice { function, known: vec![] });
        }
        let cx = self.cx;
        let types = |f: usize| cx.fns[f].params.as_slice();
        let counted: Vec<usize> = functions.iter().copied().filter(|f| types(*f).len() == args.len()).collect();
        let Some(&first) = counted.first() else {
            let plural = if args.len() == 1 { "" } else { "s" };
            let message = format!("no `{}` takes {} argument{plural}", name.text, args.len());
            return Err(cx.candidates(Diag::new(name.span, message), functions));
        };
        let mut known = vec![];
        for (i, arg) in args.iter().enumerate() {
            known.push(match shape(arg) {
                Shape::Literal => {
                    self.fold(arg)?;
                    None
                }
                Shape::Open => None,
                Shape::Typed if matches!(arg.kind, ast::ExprKind::Str { .. }) => None,
                Shape::Typed => {
                    let agreed = counted.iter().all(|f| types(*f)[i] == types(first)[i]);
                    Some(self.typed(arg, agreed.then(|| &types(first)[i]))?)
                }
            });
        }
        let takes = |f: usize, reading: Reading| {
            args.iter().zip(&known).zip(types(f)).all(|((arg, known), ty)| match known {
                Some(value) => implicit(&value.ty, ty),
                None => self.takes(arg, ty, reading),
            })
        };
        let by = |reading| counted.iter().copied().filter(|f| takes(*f, reading)).collect::<Vec<usize>>();
        let mut found = by(Reading::Solidity);
        if found.is_empty() {
            found = by(Reading::Own);
        }
        match found[..] {
            [function] => Ok(Choice { function, known }),
            [] => {
                let message = format!("no `{}` takes these arguments", name.text);
                Err(cx.candidates(Diag::new(name.span, message), functions))
            }
            _ => {
                let message = format!("more than one `{}` takes these arguments", name.text);
                Err(cx.candidates(Diag::new(name.span, message), &found))
            }
        }
    }

    /// Converts the arguments of a call to the parameter types of the function that it means.
    pub fn converted(
        &mut self,
        args: &'a [ast::Expr],
        types: &[Ty],
        known: Vec<Option<Expr>>,
    ) -> Result<Vec<Expr>, Diag> {
        let known = known.into_iter().chain(std::iter::repeat(None));
        let convert = |((arg, ty), known): ((&'a ast::Expr, &Ty), Option<Expr>)| match known {
            Some(value) => self.widen(value, ty),
            None => self.expect(arg, ty),
        };
        args.iter().zip(types).zip(known).map(convert).collect()
    }

    /// Whether `ty` can be the type of an argument without a type of its own. This checks no call inside the argument,
    /// so nested calls are not checked again for each candidate.
    fn takes(&self, e: &'a ast::Expr, ty: &Ty, reading: Reading) -> bool {
        let both = |a, b| self.takes(a, ty, reading) && self.takes(b, ty, reading);
        match (&e.kind, ty) {
            (ast::ExprKind::Str { bytes, hex }, _) => match ty {
                Ty::DynBytes => true,
                Ty::String => (!hex || reading == Reading::Solidity) && std::str::from_utf8(bytes).is_ok(),
                Ty::Bytes(n) => bytes.len() <= usize::from(*n),
                _ => false,
            },
            _ if shape(e) == Shape::Literal => self.fold(e).is_ok_and(|literal| match reading {
                Reading::Solidity if literal.hex == Some(40) => *ty == Ty::Address,
                Reading::Solidity if matches!(ty, Ty::Bytes(_)) && literal.value == BigInt::ZERO => true,
                _ => self.literal(&literal, ty, false).is_ok(),
            }),
            _ if reading == Reading::Solidity => self.solidity_type(e).is_some_and(|own| implicit(&own, ty)),
            (ast::ExprKind::Unary(op, a), _) => admits_unary(*op, ty) && self.takes(a, ty, reading),
            (ast::ExprKind::Binary { op, lhs, rhs, .. }, _) => {
                let shift = matches!(op, BinOp::Shl | BinOp::Shr);
                admits(*op, ty) && if shift { self.takes(lhs, ty, reading) } else { both(lhs, rhs) }
            }
            (ast::ExprKind::Conditional(_, a, b), _) => both(a, b),
            (ast::ExprKind::Array(elements), Ty::Array(element, _) | Ty::List(element)) => {
                let fits = |n: usize| if let Ty::Array(_, count) = ty { *count == n } else { true };
                fits(elements.len()) && elements.iter().all(|e| self.takes(e, element, reading))
            }
            (ast::ExprKind::Repeat(value, count), Ty::Array(element, _) | Ty::List(element)) => {
                let fits = match ty {
                    Ty::Array(_, n) => Body::constant(self.cx, self.home).length(count).is_ok_and(|k| k == *n),
                    _ => true,
                };
                fits && self.takes(value, element, reading)
            }
            _ => false,
        }
    }

    /// The type that Solidity gives an expression whose values are all literals: the smallest one that holds them.
    fn solidity_type(&self, e: &ast::Expr) -> Option<Ty> {
        if shape(e) == Shape::Literal {
            return smallest(&self.fold(e).ok()?);
        }
        match &e.kind {
            ast::ExprKind::Unary(_, a) => self.solidity_type(a),
            ast::ExprKind::Binary { op: BinOp::Shl | BinOp::Shr, lhs, .. } => match self.solidity_type(lhs)? {
                // A run-time shift of a literal has the full width.
                Ty::Uint(_) if shape(lhs) == Shape::Literal => Some(Ty::Uint(256)),
                Ty::Int(_) if shape(lhs) == Shape::Literal => Some(Ty::Int(256)),
                ty => Some(ty),
            },
            ast::ExprKind::Binary { lhs: a, rhs: b, .. } | ast::ExprKind::Conditional(_, a, b) => {
                common(&self.solidity_type(a)?, &self.solidity_type(b)?)
            }
            ast::ExprKind::Array(elements) => {
                let mut types = elements.iter().map(|e| self.solidity_type(e));
                let first = types.next()??;
                let element = types.try_fold(first, |all, ty| common(&all, &ty?))?;
                Some(Ty::Array(Box::new(element), elements.len()))
            }
            _ => None,
        }
    }
}

/// The smallest integer type that holds a literal. One of 40 hex digits is an address.
fn smallest(literal: &Literal) -> Option<Ty> {
    if literal.hex == Some(40) {
        return Some(Ty::Address);
    }
    let of = if literal.value < BigInt::ZERO { Ty::Int } else { Ty::Uint };
    (1..=32).map(|bytes| of(8 * bytes)).find(|ty| consts::fits(&literal.value, ty))
}
