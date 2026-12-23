//! The rules for declaring and overriding functions, which are Solidity's unless `docs/language.md` differs.

use std::collections::{HashMap, HashSet};

use crate::lang::ast::{self, ContractKind, FnKind, Mutability, TypeKind, Visibility};
use crate::lang::ir::Ty;
use crate::lang::source::Diag;

use super::decls::{Owner, Sym};
use super::types::Cx;

impl Cx<'_> {
    /// Checks that each function's modifiers fit where it is declared.
    pub fn check_modifiers(&self) -> Result<(), Diag> {
        for at in &self.decls.fns {
            let f = at.ast;
            let name = &f.name;
            let fail = |span, message: &str| Err(Diag::new(span, format!("`{}` {message}", name.text)));
            let Owner::Contract(c) = at.home.owner else {
                if let Some((v, span)) = f.visibility
                    && v != Visibility::Private
                {
                    return fail(span, "is not in a contract, so its only visibility is `private`");
                }
                if let Some(span) = f.is_virtual.or(f.overrides.as_ref().map(|o| o.span)) {
                    return fail(span, "is not in a contract, so it cannot be virtual or override");
                }
                if f.mutability == Mutability::Payable {
                    return fail(name.span, "is not an entry point, so it cannot be `payable`");
                }
                if f.body.is_none() {
                    return fail(name.span, "needs a body");
                }
                continue;
            };
            check_special(f)?;
            let Some((visibility, span)) = f.visibility else {
                return fail(name.span, "needs a visibility: `external`, `public`, `internal` or `private`");
            };
            if f.mutability == Mutability::Payable && !f.is_entry() {
                return fail(name.span, "is not an entry point, so it cannot be `payable`");
            }
            match self.decls.contracts[c].ast.kind {
                ContractKind::Interface if f.kind != FnKind::Named => {
                    return fail(name.span, "is not part of an interface");
                }
                ContractKind::Interface => {
                    if visibility != Visibility::External {
                        return fail(span, "is in an interface, so it must be `external`");
                    }
                    if f.body.is_some() {
                        return fail(name.span, "is in an interface, so it cannot have a body");
                    }
                }
                ContractKind::Abstract if f.body.is_none() && f.is_virtual.is_none() => {
                    return fail(name.span, "has no body, so it must be `virtual`");
                }
                ContractKind::Contract if f.body.is_none() => {
                    return fail(name.span, "needs a body, because its contract is not abstract");
                }
                _ => {}
            }
            if let Some(span) = f.is_virtual
                && visibility == Visibility::Private
            {
                return fail(span, "is private, so it cannot be virtual");
            }
        }
        Ok(())
    }

    /// Checks contract `c` against what its direct bases declare. Its bases have passed this check.
    pub fn check_overrides(&self, c: usize) -> Result<(), Diag> {
        let contract = self.decls.contracts[c];
        let mut own = HashSet::new();
        for f in self.decls.contract_members[c].all_functions(&self.decls) {
            self.check_override(f, self.overridden(f))?;
            own.insert(self.forms[f]);
        }
        let met = self.lineages[c].inherited.iter().filter(|(form, bases)| bases.len() > 1 && !own.contains(form));
        let mut met: Vec<(&str, &Vec<usize>)> =
            met.map(|(form, bases)| (self.decls.name(Sym::Fn(*form)).text.as_str(), bases)).collect();
        met.sort_unstable();
        for (_, bases) in met {
            let rivals = self.rivals(bases);
            if rivals.len() > 1 {
                let owners: Vec<String> = rivals.iter().map(|f| self.owner_name(*f)).collect();
                let remedy = match rivals.iter().find(|f| self.decls.getters.contains_key(f)) {
                    Some(getter) => {
                        format!("nothing can override the getter of the public field in `{}`", self.owner_name(*getter))
                    }
                    None => {
                        let all: Vec<String> = bases.iter().map(|f| self.owner_name(*f)).collect();
                        format!("it must override it with `override({})`", all.join(", "))
                    }
                };
                let mut diag = Diag::new(
                    contract.ast.name.span,
                    format!(
                        "`{}` inherits `{}` from {}; {remedy}",
                        contract.ast.name.text,
                        self.show_member(c, bases[0]),
                        owners.iter().map(|o| format!("`{o}`")).collect::<Vec<_>>().join(" and "),
                    ),
                );
                for (f, owner) in rivals.iter().zip(&owners) {
                    diag = diag.note(self.decls.name(Sym::Fn(*f)).span, format!("`{owner}` defines it here"));
                }
                return Err(diag);
            }
        }
        self.check_clashes(c)?;
        if contract.ast.kind == ContractKind::Contract {
            self.check_implemented(c)?;
        }
        Ok(())
    }

    /// Refuses two entry points of contract `c` with different parameter types and one ABI signature. A caller could not
    /// choose between them.
    fn check_clashes(&self, c: usize) -> Result<(), Diag> {
        let mut overloaded: Vec<_> = self.lineages[c].functions.iter().filter(|(_, all)| all.len() > 1).collect();
        overloaded.sort_unstable();
        for (name, functions) in overloaded {
            let mut seen: HashMap<String, usize> = HashMap::new();
            // Base contracts come first, so that the error is at the later declaration.
            for &f in functions.iter().rev().filter(|f| self.is_entry(**f)) {
                let signature = self.signature(name, &self.fns[f].params);
                let Some(&other) = seen.get(&signature) else {
                    seen.insert(signature, f);
                    continue;
                };
                let here = |f: usize| self.decls.name(Sym::Fn(f)).span;
                let (mut f, mut other) = (f, other);
                if self.decls.fns[f].home == self.decls.fns[other].home && here(f).start < here(other).start {
                    (f, other) = (other, f);
                }
                let (shown, others) = (self.show_function(f), self.show_function(other));
                let message = format!("`{shown}` and `{others}` have the same ABI signature, `{signature}`");
                return Err(if self.decls.fns[f].home.owner == Owner::Contract(c) {
                    Diag::new(here(f), message).note(here(other), "the other declaration")
                } else {
                    Diag::new(self.decls.contracts[c].ast.name.span, message)
                        .note(here(other), format!("`{}` defines one here", self.owner_name(other)))
                        .note(here(f), format!("`{}` defines the other here", self.owner_name(f)))
                });
            }
        }
        Ok(())
    }

    /// Whether other contracts and transactions can call function `f` by a selector.
    pub fn is_entry(&self, f: usize) -> bool {
        self.decls.fns[f].ast.kind == FnKind::Named
            && matches!(self.decls.visibility(f), Some(Visibility::External | Visibility::Public))
    }

    /// The contract that declares function `f`.
    fn owner_name(&self, f: usize) -> String {
        match self.decls.fns[f].home.owner {
            Owner::Contract(c) => self.decls.contracts[c].ast.name.text.clone(),
            _ => unreachable!("only contracts inherit functions"),
        }
    }

    fn check_override(&self, f: usize, bases: &[usize]) -> Result<(), Diag> {
        let at = self.decls.fns[f];
        let (ast, name) = (at.ast, &at.ast.name);
        let here = |b: usize| self.decls.name(Sym::Fn(b)).span;
        let Some(&first) = bases.first() else {
            return match &ast.overrides {
                Some(o) => {
                    let diag = Diag::new(o.span, format!("`{}` overrides nothing", name.text));
                    Err(self.other_forms(f).into_iter().fold(diag, |diag, b| {
                        let (owner, shown) = (self.owner_name(b), self.show_function(b));
                        diag.note(here(b), format!("`{owner}` defines `{shown}` here, with other parameter types"))
                    }))
                }
                None => Ok(()),
            };
        };
        bases.iter().try_for_each(|b| self.check_replaces(f, *b))?;
        let list = bases.iter().map(|b| self.owner_name(*b)).collect::<Vec<_>>().join(", ");
        let Some(o) = &ast.overrides else {
            if bases.len() == 1 && self.is_interface(first) {
                return Ok(());
            }
            let wanted = if bases.len() == 1 { "override".to_owned() } else { format!("override({list})") };
            let mut diag = Diag::new(name.span, format!("`{}` needs `{wanted}`", name.text));
            for b in bases {
                diag = diag.note(here(*b), format!("`{}` defines it here", self.owner_name(*b)));
            }
            return Err(diag);
        };
        if o.bases.is_empty() && bases.len() == 1 {
            return Ok(());
        }
        let mut named = vec![];
        for base in &o.bases {
            let c = self.decls.contract(at.home.file, base)?;
            if named.contains(&Owner::Contract(c)) {
                return Err(Diag::new(base.span, format!("`{}` is listed twice", base.text)));
            }
            if !bases.iter().any(|b| self.decls.fns[*b].home.owner == Owner::Contract(c)) {
                let message = format!("`{}` is not a base whose `{}` this overrides", base.text, name.text);
                return Err(Diag::new(base.span, message).note(self.decls.contracts[c].ast.name.span, "declared here"));
            }
            named.push(Owner::Contract(c));
        }
        if named.len() < bases.len() {
            let mut diag = Diag::new(o.span, format!("`{}` needs `override({list})`", name.text));
            for b in bases.iter().filter(|b| !named.contains(&self.decls.fns[**b].home.owner)) {
                diag = diag.note(here(*b), format!("`{}` defines it here", self.owner_name(*b)));
            }
            return Err(diag);
        }
        Ok(())
    }

    /// Checks that function `f` may stand in for the base function `b`.
    fn check_replaces(&self, f: usize, b: usize) -> Result<(), Diag> {
        let (ast, base) = (self.decls.fns[f].ast, self.decls.fns[b].ast);
        let name = &ast.name;
        let fail = |span, what: &str| {
            let owner = self.owner_name(b);
            Err(Diag::new(span, format!("`{}` {what}", name.text))
                .note(base.name.span, format!("`{owner}` defines it here")))
        };
        // Only the one with `fn` has a selector.
        if ast.kind != base.kind {
            return fail(name.span, "and the function that it overrides must both have `fn`, or neither");
        }
        let (visibility, span) = ast.visibility.expect("check_modifiers requires one");
        let (base_visibility, _) = base.visibility.expect("check_modifiers requires one");
        let (mine, theirs) = (&self.fns[f], &self.fns[b]);
        let is_getter = self.decls.getters.contains_key(&f);
        if is_getter && base_visibility != Visibility::External {
            return fail(name.span, "is a public field, so it can override only an `external` function");
        }
        if mine.params != theirs.params || mine.result != theirs.result {
            if is_getter {
                let theirs = if theirs.result == Ty::Unit {
                    "nothing".to_owned()
                } else {
                    format!("`{}`", self.show(&theirs.result))
                };
                let mine = self.show(&mine.result);
                let what =
                    format!("has a getter that returns `{mine}`, but the function it overrides returns {theirs}");
                return fail(name.span, &what);
            }
            return fail(name.span, "must repeat the signature that it overrides");
        }
        if base.is_virtual.is_none() && !self.is_interface(b) {
            return fail(name.span, "overrides a function that is not `virtual`");
        }
        let widened = (base_visibility, visibility) == (Visibility::External, Visibility::Public);
        if visibility != base_visibility && !widened {
            let expected = visibility_name(base_visibility);
            return fail(span, &format!("overrides a function that is `{expected}`"));
        }
        // A caller that may send value to the base function may send it to this one.
        if ast.mutability > base.mutability
            || base.mutability == Mutability::Payable && ast.mutability != Mutability::Payable
        {
            let expected = base.mutability.keyword();
            return fail(name.span, &format!("overrides a function that is `{expected}`"));
        }
        if ast.body.is_none() && base.body.is_some() {
            return fail(name.span, "has no body but overrides one that has");
        }
        Ok(())
    }

    fn is_interface(&self, f: usize) -> bool {
        let Owner::Contract(c) = self.decls.fns[f].home.owner else { return false };
        self.decls.contracts[c].ast.kind == ContractKind::Interface
    }

    /// The declarations that `f` overrides.
    fn overridden(&self, f: usize) -> &[usize] {
        let Owner::Contract(c) = self.decls.fns[f].home.owner else { return &[] };
        self.lineages[c].inherited.get(&self.forms[f]).map_or(&[], Vec::as_slice)
    }

    /// The inherited functions with the name of `f` and other parameter types.
    fn other_forms(&self, f: usize) -> Vec<usize> {
        let at = self.decls.fns[f];
        let Owner::Contract(c) = at.home.owner else { return vec![] };
        let all = self.lineages[c].functions.get(at.ast.name.text.as_str()).into_iter().flatten().copied();
        all.filter(|b| self.decls.fns[*b].home.owner != at.home.owner && self.forms[*b] != self.forms[f]).collect()
    }

    /// The base functions among which a contract that overrides none of them would have to choose. All have one form.
    ///
    /// Solidity's rule: if every path of overrides passes through one declaration, what that declaration overrides
    /// does not count, and neither does the declaration itself if it has no body.
    fn rivals(&self, bases: &[usize]) -> Vec<usize> {
        let mut rivals = bases.to_vec();
        let all = self.below(bases, None).0;
        let mut all: Vec<usize> = all.into_iter().collect();
        all.sort_unstable();
        for f in all {
            let (_, reaches_root) = self.below(bases, Some(f));
            if reaches_root {
                continue;
            }
            let hidden = self.below(self.overridden(f), None).0;
            let unimplemented = self.decls.fns[f].ast.body.is_none();
            rivals.retain(|r| !hidden.contains(r) && !(unimplemented && *r == f));
        }
        rivals
    }

    /// The declarations reachable from `from` through overriding, without passing `cut`, and whether one of them
    /// overrides nothing.
    fn below(&self, from: &[usize], cut: Option<usize>) -> (HashSet<usize>, bool) {
        let mut seen = HashSet::new();
        let mut reaches_root = false;
        let mut stack: Vec<usize> = from.to_vec();
        while let Some(f) = stack.pop() {
            if Some(f) == cut || !seen.insert(f) {
                continue;
            }
            let next = self.overridden(f);
            reaches_root |= next.is_empty();
            stack.extend(next);
        }
        (seen, reaches_root)
    }

    /// Refuses a deployed contract with a function that has no body.
    fn check_implemented(&self, c: usize) -> Result<(), Diag> {
        let mut missing: Vec<usize> = self.lineages[c]
            .functions
            .values()
            .flatten()
            .copied()
            .filter(|f| self.decls.fns[*f].ast.body.is_none())
            .collect();
        missing.sort_unstable();
        if missing.is_empty() {
            return Ok(());
        }
        let names: Vec<String> = missing.iter().map(|f| format!("`{}`", self.show_member(c, *f))).collect();
        let contract = &self.decls.contracts[c].ast.name;
        let mut diag = Diag::new(contract.span, format!("`{}` must implement {}", contract.text, names.join(", ")));
        for f in missing {
            diag = diag.note(self.decls.name(Sym::Fn(f)).span, format!("`{}` declares it here", self.owner_name(f)));
        }
        Err(diag)
    }

    /// The function that a call to `f` runs in contract `c`, which has it: its most derived declaration.
    pub fn most_derived(&self, c: usize, f: usize) -> usize {
        let all = &self.lineages[c].functions[self.decls.name(Sym::Fn(f)).text.as_str()];
        let same = all.iter().copied().find(|g| self.forms[*g] == self.forms[f]);
        same.expect("a contract has the functions that its code calls")
    }

    /// The declaration of the form of `f` with a body that follows `after` in the linearization of `c`, which
    /// `super.f` runs.
    pub fn next_after(&self, c: usize, after: usize, f: usize) -> Option<usize> {
        let name = &self.decls.name(Sym::Fn(f)).text;
        self.implemented_after(c, after, name).find(|g| self.forms[*g] == self.forms[f])
    }

    /// The functions with a body that `super.name` may mean, most derived first.
    pub fn implemented_after(&self, c: usize, after: usize, name: &str) -> impl Iterator<Item = usize> {
        let rest = self.lineages[c].linear.iter().skip_while(move |k| **k != after).skip(1);
        let shared = rest.flat_map(move |k| self.decls.shared_functions(*k, name));
        shared.filter(|f| self.decls.fns[*f].ast.body.is_some())
    }
}

/// Checks the form of a `receive` or `fallback` function.
fn check_special(f: &ast::Function) -> Result<(), Diag> {
    let fail = |message: &str| Err(Diag::new(f.name.span, message));
    let external = matches!(f.visibility, Some((Visibility::External, _)));
    let is_bytes = |ty: &ast::Type| matches!(ty.kind, TypeKind::DynBytes);
    let plain = f.params.is_empty() && f.results.is_empty();
    match f.kind {
        FnKind::Named => Ok(()),
        FnKind::Receive if external && f.mutability == Mutability::Payable && plain => Ok(()),
        FnKind::Receive => fail("write `receive() external payable { … }`: it has no parameter and no result"),
        FnKind::Fallback if !external => fail("`fallback` must be `external`"),
        FnKind::Fallback if f.mutability < Mutability::Nonpayable => {
            fail("`fallback` can be `payable`, and no other mutability applies to it")
        }
        FnKind::Fallback => match (f.params.as_slice(), f.results.as_slice()) {
            ([], []) => Ok(()),
            ([param], [result]) if is_bytes(&param.ty) && is_bytes(result) => Ok(()),
            _ => fail("`fallback` takes and returns nothing, or takes one `bytes` and returns one `bytes`"),
        },
    }
}

fn visibility_name(v: Visibility) -> &'static str {
    match v {
        Visibility::External => "external",
        Visibility::Public => "public",
        Visibility::Internal => "internal",
        Visibility::Private => "private",
    }
}
