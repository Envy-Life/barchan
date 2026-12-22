//! Inheritance: linearization, inherited members and who gives each base its constructor arguments.

use std::collections::HashMap;

use crate::lang::ast::{ContractKind, Name};
use crate::lang::source::{Diag, Span};

use super::decls::{Decls, Sym, duplicate, kind};

/// The most contracts in a chain where each inherits from the next.
const MAX_INHERITANCE: usize = 128;

/// A contract with what it inherits.
#[derive(Debug, Default)]
pub struct Lineage<'a> {
    /// The linearization, the contract itself first and its most base-like contract last.
    pub linear: Vec<usize>,
    /// What each name means inside the contract: its own members, and the inherited ones that are not private. A
    /// function name means its most derived declaration.
    pub members: HashMap<&'a str, Sym>,
    /// For each function name, the declarations that this contract inherits directly: for each direct base, the
    /// base's own declaration, or else what the base itself inherits. Solidity calls them the base functions.
    pub inherited: HashMap<&'a str, Vec<usize>>,
    /// The longest chain of contracts that starts here, this one included.
    depth: usize,
}

/// Linearizes every contract. Also returns the contracts ordered so that each follows its bases.
pub fn lineages<'a>(decls: &Decls<'a>) -> Result<(Vec<Lineage<'a>>, Vec<usize>), Diag> {
    let mut order = vec![];
    let mut lineages: Vec<Lineage> = (0..decls.contracts.len()).map(|_| Lineage::default()).collect();
    let mut path = vec![];
    for c in 0..decls.contracts.len() {
        visit(decls, c, &mut path, &mut lineages, &mut order)?;
    }
    Ok((lineages, order))
}

fn visit<'a>(
    decls: &Decls<'a>,
    c: usize,
    path: &mut Vec<usize>,
    lineages: &mut [Lineage<'a>],
    order: &mut Vec<usize>,
) -> Result<(), Diag> {
    if !lineages[c].linear.is_empty() {
        return Ok(());
    }
    let contract = decls.contracts[c];
    path.push(c);
    let mut bases: Vec<usize> = vec![];
    let mut depth = 1;
    for name in &contract.ast.bases {
        let base = decls.contract(contract.home.file, name)?;
        let base_name = &decls.contracts[base].ast.name;
        let declared = |message: String| Err(Diag::new(name.span, message).note(base_name.span, "declared here"));
        if let Some(first) = bases.iter().position(|b| *b == base) {
            let first = contract.ast.bases[first].span;
            return Err(
                Diag::new(name.span, format!("base `{}` is listed twice", name.text)).note(first, "the first mention")
            );
        }
        match decls.contracts[base].ast.kind {
            _ if path.contains(&base) => return declared(format!("`{}` inherits from itself", base_name.text)),
            ContractKind::Contract => {
                return declared(format!("`{}` is not abstract, so nothing can inherit from it", name.text));
            }
            ContractKind::Abstract if contract.ast.kind == ContractKind::Interface => {
                return declared(format!("an interface cannot inherit from the contract `{}`", name.text));
            }
            _ => {}
        }
        let too_deep = || Err(Diag::new(name.span, format!("contracts inherit more than {MAX_INHERITANCE} deep")));
        // This bounds the recursion. The depth below also counts the contracts that are already linearized.
        if path.len() >= MAX_INHERITANCE {
            return too_deep();
        }
        visit(decls, base, path, lineages, order)?;
        depth = depth.max(lineages[base].depth + 1);
        if depth > MAX_INHERITANCE {
            return too_deep();
        }
        bases.push(base);
    }
    path.pop();
    let Some(linear) = linearize(c, &bases, lineages) else {
        let list = contract.ast.bases[0].span.to(contract.ast.bases[bases.len() - 1].span);
        return Err(Diag::new(
            list,
            "these bases have no linear order; list each contract after the ones it inherits from",
        ));
    };
    let members = members(decls, c, &linear)?;
    check_arguments(decls, c, &linear)?;
    let inherited = inherited(decls, &bases, lineages);
    lineages[c] = Lineage { linear, members, inherited, depth };
    order.push(c);
    Ok(())
}

/// Merges the bases' linearizations with C3, as Solidity does. `None` when no order satisfies them all.
fn linearize(c: usize, bases: &[usize], lineages: &[Lineage]) -> Option<Vec<usize>> {
    // The last base is the most derived, so its order comes first.
    let mut lists: Vec<&[usize]> = bases.iter().rev().map(|b| lineages[*b].linear.as_slice()).collect();
    let direct: Vec<usize> = [c].into_iter().chain(bases.iter().rev().copied()).collect();
    lists.push(&direct);
    // How many lists hold each contract after their head. It cannot come next while one does.
    let mut waiting = vec![0usize; lineages.len()];
    lists.iter().flat_map(|l| l.iter().skip(1)).for_each(|x| waiting[*x] += 1);
    let mut linear = vec![];
    while lists.iter().any(|l| !l.is_empty()) {
        let next = lists.iter().filter_map(|l| l.first().copied()).find(|h| waiting[*h] == 0)?;
        linear.push(next);
        for list in &mut lists {
            if list.first() == Some(&next) {
                *list = &list[1..];
                list.first().into_iter().for_each(|head| waiting[*head] -= 1);
            }
        }
    }
    Some(linear)
}

/// `Lineage::inherited` of a contract with these direct bases.
fn inherited<'a>(decls: &Decls<'a>, bases: &[usize], lineages: &[Lineage<'a>]) -> HashMap<&'a str, Vec<usize>> {
    let mut inherited: HashMap<&str, Vec<usize>> = HashMap::new();
    for &b in bases {
        let shared = |name: &str| decls.shared_function(b, name);
        let own = decls.contract_members[b].by_name.keys().filter_map(|name| Some((*name, shared(name)?)));
        let passed_on = lineages[b].inherited.iter().filter(|(name, _)| shared(name).is_none());
        let passed_on = passed_on.flat_map(|(name, functions)| functions.iter().map(|f| (*name, *f)));
        for (name, f) in own.chain(passed_on) {
            let list = inherited.entry(name).or_default();
            if !list.contains(&f) {
                list.push(f);
            }
        }
    }
    inherited
}

/// Finds the meaning of every name inside contract `c`, and refuses a name with two.
fn members<'a>(decls: &Decls<'a>, c: usize, linear: &[usize]) -> Result<HashMap<&'a str, Sym>, Diag> {
    let contract = decls.contracts[c];
    let mut members: HashMap<&str, Sym> = HashMap::new();
    for &k in linear {
        for &(name, sym) in &decls.contract_members[k].list {
            if k != c && decls.is_private(sym) {
                continue;
            }
            let Some(&other) = members.get(name.text.as_str()) else {
                members.insert(&name.text, sym);
                continue;
            };
            // `overrides` checks how functions of one name relate.
            if matches!((sym, other), (Sym::Fn(_), Sym::Fn(_))) {
                continue;
            }
            let other_name = decls.name(other);
            return Err(if decls.contract_members[c].by_name.get(name.text.as_str()) == Some(&other) {
                duplicate(other_name, name.span, false)
            } else {
                let message = format!("`{}` inherits two declarations of `{}`", contract.ast.name.text, name.text);
                Diag::new(contract.ast.name.span, message)
                    .note(name.span, format!("{} here", kind(sym)))
                    .note(other_name.span, format!("{} here", kind(other)))
            });
        }
    }
    // The contract's own members were compared with the file's names when they were collected.
    for &k in &linear[1..] {
        for &(name, sym) in &decls.contract_members[k].list {
            if let Some((_, span)) = decls.in_file(contract.home.file, &name.text)
                && members.get(name.text.as_str()) == Some(&sym)
            {
                let message = format!("`{}` is already a member that `{}` inherits", name.text, contract.ast.name.text);
                return Err(Diag::new(span, message).note(name.span, "the inherited member"));
            }
        }
    }
    Ok(members)
}

/// Checks that no base gets constructor arguments twice, and that each gets those it needs when `c` is deployed.
fn check_arguments(decls: &Decls, c: usize, linear: &[usize]) -> Result<(), Diag> {
    let mut given: HashMap<usize, (usize, Span)> = HashMap::new();
    for &k in linear {
        let giver = decls.contracts[k];
        let Some(constructor) = &giver.ast.constructor else { continue };
        for (name, _) in &constructor.bases {
            let base = base_named(decls, k, name, linear)?;
            if let Some((by, first)) = given.insert(base, (k, name.span)) {
                let message = format!("`{}` gets its constructor arguments twice", name.text);
                return Err(if by == k {
                    Diag::new(name.span, message).note(first, "also given here")
                } else if by == c {
                    Diag::new(first, message).note(name.span, "also given here")
                } else {
                    Diag::new(decls.contracts[c].ast.name.span, message)
                        .note(first, "given here")
                        .note(name.span, "also given here")
                });
            }
        }
    }
    let contract = decls.contracts[c].ast;
    if contract.kind == ContractKind::Contract {
        for &k in &linear[1..] {
            let base = decls.contracts[k].ast;
            if let Some(constructor) = &base.constructor
                && !constructor.params.is_empty()
                && !given.contains_key(&k)
            {
                let message =
                    format!("`{}` gives no constructor arguments to `{}`", contract.name.text, base.name.text);
                return Err(Diag::new(contract.name.span, message).note(constructor.span, "the constructor needs them"));
            }
        }
    }
    Ok(())
}

/// The base that contract `k` names in its constructor. `linear` is an order that includes `k` and all its bases.
fn base_named(decls: &Decls, k: usize, name: &Name, linear: &[usize]) -> Result<usize, Diag> {
    let base = decls.contract(decls.contracts[k].home.file, name)?;
    let position = |c: usize| linear.iter().position(|x| *x == c);
    let declared = decls.contracts[base].ast.name.span;
    if base == k || position(base) < position(k) {
        let message = format!("`{}` is not a base of `{}`", name.text, decls.contracts[k].ast.name.text);
        return Err(Diag::new(name.span, message).note(declared, "declared here"));
    }
    if decls.contracts[base].ast.constructor.is_none() {
        return Err(Diag::new(name.span, format!("`{}` has no constructor", name.text)).note(declared, "declared here"));
    }
    Ok(base)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Contracts by index, each with its `is` list.
    fn order(graph: &[&[usize]]) -> Option<Vec<usize>> {
        let mut lineages: Vec<Lineage> = graph.iter().map(|_| Lineage::default()).collect();
        for (c, bases) in graph.iter().enumerate() {
            lineages[c].linear = linearize(c, bases, &lineages)?;
        }
        lineages.pop().map(|l| l.linear)
    }

    #[test]
    fn linearizes_like_solidity() {
        // O; A is O; B is O; D is A, B.
        assert_eq!(order(&[&[], &[0], &[0], &[1, 2]]), Some(vec![3, 2, 1, 0]));
        // X; A is X; C is A, X is refused: X is more base-like than A.
        assert_eq!(order(&[&[], &[0], &[1, 0]]), None);
        assert_eq!(order(&[&[], &[0], &[0, 1]]), Some(vec![2, 1, 0]));
        // Two bases that order A and B differently.
        assert_eq!(order(&[&[], &[], &[0, 1], &[1, 0], &[2, 3]]), None);
    }
}
