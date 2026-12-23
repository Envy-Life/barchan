//! Traces a function of a published program: the source it was built from, the entry points that run it, and whether
//! that source or its meaning has changed since.
//!
//! Functions are matched by file and plain name. The checker's own names depend on the import order. A name that the
//! deployed contract does not run is looked up in the contracts that it creates, each a program of its own.

use std::collections::BTreeSet;

use anyhow::{Result, bail};
use serde_json::{Value, json};

use super::describe::{Calls, created, implementation, parameter_types};
use super::meaning::{Meaning, meanings};
use super::{Published, coverage, plain, source_digests, sources_json, unproved, unproved_functions};
use crate::artifacts::{PROVED, sha256_hex};
use crate::diagnostics::{Category, Diagnostic, Stage};
use crate::inputs;
use crate::lang::ast::{ContractKind, Decl, File, Name};
use crate::lang::ir::{FnId, Program};
use crate::lang::{FILE, load};
use crate::project;

/// The program in a source directory now, and the digests of all of the project's files.
pub struct Current<'a> {
    pub program: &'a Program,
    pub inputs: &'a [(String, String)],
}

/// What identifies a function in every version of a program.
type Key<'a> = (&'a str, String);

fn key(program: &Program, f: FnId) -> Key<'_> {
    let f = &program.functions[f];
    (&program.sources.file(f.span).path, plain(&f.name))
}

/// The function's plain name with its parameter types, which tell overloads apart.
fn typed_name(program: &Program, f: FnId) -> String {
    plain(&program.functions[f].name) + &parameter_types(program, f)
}

/// The function's plain name, with its file or parameter types when another function has that name.
fn label(program: &Program, f: FnId) -> String {
    let (file, name) = key(program, f);
    let only = |same: &dyn Fn(FnId) -> bool| (0..program.functions.len()).filter(|g| same(*g)).count() == 1;
    let typed = typed_name(program, f);
    if only(&|g| key(program, g).1 == name) {
        name
    } else if only(&|g| key(program, g) == (file, name.clone())) {
        format!("{file}:{name}")
    } else if only(&|g| typed_name(program, g) == typed) {
        typed
    } else {
        format!("{file}:{typed}")
    }
}

/// What function `f` of `old` is in `new`: the one with its file, name and parameter types, or else the only one with
/// its file and name in both.
fn counterpart(old: &Program, f: FnId, new: &Program) -> Option<FnId> {
    let named = |program: &Program| -> Vec<FnId> {
        (0..program.functions.len()).filter(|g| key(program, *g) == key(old, f)).collect()
    };
    let now = named(new);
    if let Some(same) = now.iter().find(|g| typed_name(new, **g) == typed_name(old, f)) {
        return Some(*same);
    }
    if let ([g], 1) = (now.as_slice(), named(old).len()) { Some(*g) } else { None }
}

fn labels(program: &Program, functions: impl IntoIterator<Item = FnId>) -> Vec<String> {
    functions.into_iter().map(|f| label(program, f)).collect()
}

fn unknown_name(message: String) -> Diagnostic {
    Diagnostic::new(
        Category::Usage,
        Stage::Status,
        message,
        "Name a function as `Contract.function` or `file:Contract.function`, or name an item. `barchan check` and \
         `functions` in build.json list them.",
    )
}

/// The file, if given, and the name of `query`, which is `name` or `file:name`.
fn split(query: &str) -> (Option<&str>, String) {
    let (file, name) = query.rsplit_once(':').map_or((None, query), |(file, name)| (Some(file), name));
    (file, plain(name))
}

/// The function of the build, in the given file if any, whose plain name `matches`, alone or with its parameter types.
fn find(program: &Program, query: &str, matches: impl Fn(&str, &str) -> bool) -> Result<Option<FnId>> {
    let (file, name) = split(query);
    let one = |f: &FnId| {
        let (path, own) = key(program, *f);
        file.is_none_or(|file| file == path) && (matches(&own, &name) || matches(&typed_name(program, *f), &name))
    };
    let found: Vec<FnId> = (0..program.functions.len()).filter(one).collect();
    match found.as_slice() {
        [] => Ok(None),
        [f] => Ok(Some(*f)),
        _ => bail!(ambiguous(query, &labels(program, found))),
    }
}

fn ambiguous(query: &str, names: &[String]) -> Diagnostic {
    unknown_name(format!("`{query}` is ambiguous in this build; name one of {}", names.join(", ")))
}

enum Named<'a> {
    /// A function of the deployed contract, or of one that it creates.
    Function(&'a Program, FnId),
    Item(usize),
}

/// What `query` names: a function by its whole name, else an item, else a function by its last part. A function of the
/// deployed contract comes before one of a contract that it creates.
fn resolve<'a>(program: &'a Program, query: &str) -> Result<Option<Named<'a>>> {
    let children = created(program);
    let function = |matches: &dyn Fn(&str, &str) -> bool| -> Result<Option<Named<'a>>> {
        if let Some(f) = find(program, query, matches)? {
            return Ok(Some(Named::Function(program, f)));
        }
        let mut found: Vec<(&Program, FnId)> = vec![];
        for p in &children {
            let Some(f) = find(p, query, matches)? else { continue };
            if !found.iter().any(|(q, g)| key(q, *g) == key(p, f)) {
                found.push((p, f));
            }
        }
        if let [_, _, ..] = found.as_slice() {
            let names = found.iter().map(|(p, f)| key(p, *f)).map(|(file, name)| format!("{file}:{name}"));
            bail!(ambiguous(query, &names.collect::<Vec<_>>()));
        }
        Ok(found.pop().map(|(p, f)| Named::Function(p, f)))
    };
    if let Some(named) = function(&|own, name| own == name)? {
        return Ok(Some(named));
    }
    if let Some(i) = program.items.iter().position(|i| i.name == query) {
        return Ok(Some(Named::Item(i)));
    }
    // An owner has no dot in its name, but a parameter type may.
    function(&|own, name| own.split_once('.').is_some_and(|(_, last)| last == name))
}

/// Why no function or item of the build has the name `query`: what the sources declare by it, if anything.
fn not_found(built: &Published, query: &str) -> Result<Diagnostic> {
    let program = &built.program;
    let (file, name) = split(query);
    let loaded = load::from_sources(program.sources.clone())?;
    let declared = loaded
        .files
        .iter()
        .zip(&loaded.sources.files)
        .filter(|(_, source)| file.is_none_or(|f| f == source.path))
        .find_map(|(parsed, source)| Some((kind(parsed, name.split('(').next()?)?, &source.path)));
    let why = match declared {
        Some(("function", path)) if name.contains('(') => format!(
            "is no function that was built: that function of {path} has other parameter types, or no entry point reaches it"
        ),
        Some(("function", path)) => format!("is a function of {path} that no entry point reaches, so it is not built"),
        Some((kind, path)) => format!("is {kind} in {path}, not a function"),
        None => "is not in it".to_owned(),
    };
    let all = |p: &Program| labels(p, 0..p.functions.len()).join(", ");
    let children = created(program).into_iter().map(|c| format!("; {}, which it creates, holds {}", c.name, all(c)));
    let names = all(program) + &children.collect::<String>();
    Ok(unknown_name(format!("`{query}` can't be traced in the build of {}: it {why}. It holds {names}", built.name)))
}

/// What `file` declares as `name`, which is a qualified name or its last part.
fn kind(file: &File, name: &str) -> Option<&'static str> {
    let mut found = None;
    let mut see = |owner: Option<&Name>, own: &Name, kind: &'static str| {
        let qualified = owner.map(|o| format!("{}.{}", o.text, own.text));
        if own.text == name || qualified.is_some_and(|q| q == name) {
            found = found.or(Some(kind));
        }
    };
    for decl in &file.decls {
        match decl {
            Decl::Const(c) => see(None, &c.name, "a constant"),
            Decl::Struct(s) => see(None, &s.name, "a struct"),
            Decl::Enum(e) => see(None, &e.name, "an enum"),
            Decl::Error(e) => see(None, &e.name, "an error"),
            Decl::Fn(f) => see(None, &f.name, "function"),
            Decl::Item(i) => see(None, &i.name, "a Rattle item"),
            Decl::Library(l) => {
                see(None, &l.name, "a library");
                l.consts.iter().for_each(|c| see(Some(&l.name), &c.name, "a constant"));
                l.structs.iter().for_each(|s| see(Some(&l.name), &s.name, "a struct"));
                l.enums.iter().for_each(|e| see(Some(&l.name), &e.name, "an enum"));
                l.errors.iter().for_each(|e| see(Some(&l.name), &e.name, "an error"));
                l.functions.iter().for_each(|f| see(Some(&l.name), &f.name, "function"));
            }
            Decl::Contract(c) => {
                see(None, &c.name, if c.kind == ContractKind::Interface { "an interface" } else { "a contract" });
                c.consts.iter().for_each(|x| see(Some(&c.name), &x.name, "a constant"));
                c.structs.iter().for_each(|s| see(Some(&c.name), &s.name, "a struct"));
                c.enums.iter().for_each(|e| see(Some(&c.name), &e.name, "an enum"));
                c.storage.iter().for_each(|s| see(Some(&c.name), &s.name, "a storage field"));
                c.events.iter().for_each(|e| see(Some(&c.name), &e.name, "an event"));
                c.errors.iter().for_each(|e| see(Some(&c.name), &e.name, "an error"));
                c.functions.iter().for_each(|f| see(Some(&c.name), &f.name, "function"));
            }
        }
    }
    found
}

/// The signatures of the entry points, and `receive`, `fallback` and `constructor`, whose calls satisfy `reaches`.
fn reached_from(program: &Program, reaches: impl Fn(&Calls) -> bool) -> Vec<String> {
    let mut out: Vec<String> = program
        .entries
        .iter()
        .filter(|e| reaches(&Calls::reached(program, e.function)))
        .map(|e| program.signature(e))
        .collect();
    let fallback = program.fallback.map(|(f, _)| f);
    for (name, root) in [("receive", program.receive), ("fallback", fallback), ("constructor", program.constructor)] {
        if root.is_some_and(|f| reaches(&Calls::reached(program, f))) {
            out.push(name.to_owned());
        }
    }
    out
}

/// A program, and what each of its functions means.
struct Version<'a> {
    program: &'a Program,
    meanings: Vec<Meaning>,
}

impl Version<'_> {
    fn new(program: &Program) -> Version<'_> {
        Version { program, meanings: meanings(program) }
    }

    /// A function as `trace` reports it: its plain name, its place, and the digests of its text and its meaning.
    fn described(&self, f: FnId) -> Value {
        let mut v = implementation(self.program, f);
        v["function"] = plain(&self.program.functions[f].name).into();
        v["meaning_sha256"] = self.meanings[f].reached.clone().into();
        v
    }

    /// The other functions that `f` reaches, and the items that it and they call.
    fn calls(&self, f: FnId) -> Calls {
        let mut calls = Calls::reached(self.program, f);
        calls.functions.remove(&f);
        calls
    }

    /// What identifies a function, and what it says and means itself. A caller's `reached` meaning also covers what it
    /// calls, so comparing that would list every function on the way to the one that changed.
    fn own(&self, f: FnId) -> (Key<'_>, &str, &str) {
        let text = self.program.sources.text(self.program.functions[f].span);
        (key(self.program, f), text, &self.meanings[f].own)
    }
}

fn same(is_same: bool) -> &'static str {
    if is_same { "same" } else { "changed" }
}

/// Compares the function `f` of `old`, which is the program of `built` or a contract that it creates, with `current`.
fn compare(built: &Published, old: &Version, f: FnId, current: &Current) -> Value {
    let name = plain(&old.program.name);
    let is_child = !std::ptr::eq(old.program, &built.program);
    let mut namesakes = created(current.program);
    namesakes.retain(|c| is_child && plain(&c.name) == name);
    // Contracts of different files may share a name. The one that has this function is meant.
    let has = |c: &&&Program| (0..c.functions.len()).any(|g| key(c, g) == key(old.program, f));
    let child = namesakes.iter().find(has).or(namesakes.first()).copied();
    let new = Version::new(child.unwrap_or(current.program));
    // A contract that is no longer created runs nothing.
    let runs = !is_child || child.is_some();
    let now = if runs { counterpart(old.program, f, new.program) } else { None };
    let before = old.described(f);
    let after = now.map(|g| new.described(g));
    let compared = |field: &str| after.as_ref().map_or("not reached", |after| same(before[field] == after[field]));

    let (old_calls, new_calls) = (old.calls(f), now.map(|g| new.calls(g)).unwrap_or_default());
    let mut changed_calls = BTreeSet::new();
    for (a, a_calls, b, b_calls) in [(old, &old_calls, &new, &new_calls), (&new, &new_calls, old, &old_calls)] {
        let changed = |g: &&FnId| !b_calls.functions.iter().any(|h| b.own(*h) == a.own(**g));
        changed_calls.extend(a_calls.functions.iter().filter(changed).map(|g| label(a.program, *g)));
    }

    let calls_items = !old_calls.items.is_empty() || !new_calls.items.is_empty();
    let changed_items = if calls_items { changed_item_files(built, current) } else { Some(vec![]) };
    let (old, new) = (&old.program.sources, &new.program.sources);
    json!({
        "function": compared("sha256"),
        "meaning": compared("meaning_sha256"),
        "current_implementation": after,
        "changed_calls": changed_calls,
        "items": match &changed_items {
            _ if !calls_items => "none",
            None => "unknown",
            Some(files) => same(files.is_empty()),
        },
        "changed_item_files": changed_items,
        "program": same(old == new),
        "changed_files": inputs::changed(&source_digests(old), &source_digests(new)),
        "sources_sha256": sha256_hex(&sources_json(new)),
    })
}

/// The files of the items' crate that changed since the build. `None` if the build doesn't record them, because it
/// read a saved export.
fn changed_item_files(built: &Published, current: &Current) -> Option<Vec<String>> {
    if built.proof_status != PROVED {
        return None;
    }
    let of_crate =
        |name: &str| !name.ends_with(".barchan") && name != project::MANIFEST_FILE && !project::is_export_input(name);
    let crate_files = |files: &[(String, String)]| -> Vec<(String, String)> {
        files.iter().filter(|(name, _)| of_crate(name)).cloned().collect()
    };
    Some(inputs::changed(&crate_files(&built.inputs), &crate_files(current.inputs)))
}

/// The trace of the function or item `query` in `built`, compared with `current` if given.
pub fn trace(built: &Published, query: &str, current: Option<&Current>) -> Result<Value> {
    let program = &built.program;
    let build = json!({
        "name": built.name,
        "contract": program.name,
        "build_sha256": built.build_sha256,
        "sources_sha256": sha256_hex(&sources_json(&program.sources)),
        "proof_status": built.proof_status,
        "unproved": unproved(
            &built.proof_status,
            program.items.len(),
            unproved_functions(&coverage(program, &built.proof_status)),
        ),
    });
    match (resolve(program, query)?, &built.export) {
        (Some(Named::Function(owner, f)), _) => {
            let version = Version::new(owner);
            let calls = Calls::direct(&owner.functions[f]);
            let mut t = json!({
                "build": build,
                "kind": "function",
                "implementation": version.described(f),
                "file_sha256": sha256_hex(owner.sources.file(owner.functions[f].span).text.as_bytes()),
                "proof": "unproved",
                "reached_from": reached_from(owner, |c| c.functions.contains(&f)),
                "calls": {
                    "functions": labels(owner, calls.functions),
                    "items": calls.items.iter().map(|i| &owner.items[*i].name).collect::<Vec<_>>(),
                },
                "source": current.map(|c| compare(built, &version, f, c)),
            });
            if !std::ptr::eq(owner, program) {
                t["child"] = owner.name.as_str().into();
            }
            if !calls.children.is_empty() {
                t["calls"]["creates"] = calls.children.iter().map(|c| owner.children[*c].name.as_str()).collect();
            }
            Ok(t)
        }
        (Some(Named::Item(_)), Some(export)) if current.is_some() => bail!(unknown_name(format!(
            "`{query}` is a Rattle item of {}; --source compares only functions of {FILE} and its imports",
            export.target
        ))),
        (Some(Named::Item(i)), Some(export)) => {
            let proof = match built.proof_status.as_str() {
                PROVED => "recorded as proved, not checked again",
                status => status,
            };
            Ok(json!({
                "build": build,
                "kind": "item",
                "crate": export.target,
                "mir_sha256": built.mir_sha256,
                "proof": proof,
                "reached_from": reached_from(program, |c| c.items.contains(&i)),
            }))
        }
        _ => bail!(not_found(built, query)?),
    }
}
