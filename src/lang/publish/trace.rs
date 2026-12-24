//! Traces a function of a published program: the source it was built from, the entry points that run it, and whether
//! that source or its meaning has changed since.
//!
//! Functions are matched by file, plain name and the declarations of their parameter types. The checker's own names
//! depend on the import order. A name that the deployed contract does not run is looked up in the contracts that it
//! creates, each a program of its own.

use std::collections::BTreeSet;

use anyhow::{Result, bail};
use serde_json::{Value, json};

use super::describe::{
    Calls, created, implementation, located_parameter_types, parameter_types, short_parameter_types,
};
use super::meaning::{Meaning, meanings};
use super::{Published, coverage, plain, source_digests, sources_json, unproved, unproved_functions};
use crate::artifacts::{PROVED, sha256_hex};
use crate::diagnostics::{Category, Diagnostic, Stage};
use crate::inputs;
use crate::lang::ast::{ContractKind, Decl, FieldKind, File, Name};
use crate::lang::ir::{FnId, Program};
use crate::lang::{FILE, load};
use crate::project;

/// The program in a source directory now, and the digests of all of the project's files.
pub struct Current<'a> {
    pub program: &'a Program,
    pub inputs: &'a [(String, String)],
}

/// What identifies a function in every version of a program, apart from its parameter types.
type Key<'a> = (&'a str, String);

fn key(program: &Program, f: FnId) -> Key<'_> {
    let f = &program.functions[f];
    (&program.sources.file(f.span).path, plain(&f.name))
}

/// What function `f` of `old` is in `new`: the one with its file, name and parameter types, or else the only one with
/// its file and name in both.
fn counterpart(old: &Program, f: FnId, new: &Program) -> Option<FnId> {
    let named = |program: &Program| -> Vec<FnId> {
        (0..program.functions.len()).filter(|g| key(program, *g) == key(old, f)).collect()
    };
    let now = named(new);
    let types = located_parameter_types(old, f);
    if let Some(same) = now.iter().find(|g| located_parameter_types(new, **g) == types) {
        return Some(*same);
    }
    if let ([g], 1) = (now.as_slice(), named(old).len()) { Some(*g) } else { None }
}

/// A function of the deployed contract or of one that it creates, and the names that a query may give it.
struct Traceable<'a> {
    program: &'a Program,
    f: FnId,
    file: &'a str,
    /// Its plain name.
    name: String,
    /// The name with its parameter types: as reports write them, without files, and with the file of each.
    typed: [String; 3],
}

impl Traceable<'_> {
    /// Whether `query` is one of the names, or of their last parts if `is_last`, alone or after the file.
    fn has_name(&self, query: &str, is_last: bool) -> bool {
        let part = |name: &str| -> Option<String> {
            // An owner has no dot in its name, but a parameter type may.
            let owned = name.split('(').next().and_then(|own| own.split_once('.'));
            if is_last { owned.map(|(owner, _)| name[owner.len() + 1..].to_owned()) } else { Some(name.to_owned()) }
        };
        let own = query.strip_prefix(self.file).and_then(|rest| rest.strip_prefix(':')).unwrap_or(query);
        let bare = plain(own);
        [&self.name].into_iter().chain(&self.typed).filter_map(|n| part(n)).any(|n| n == own || n == bare)
    }

    /// Whether both are the same declaration, perhaps built into two contracts.
    fn is_same(&self, other: &Traceable) -> bool {
        (self.file, &self.name, &self.typed[2]) == (other.file, &other.name, &other.typed[2])
    }
}

/// Everything that a query can name in a program.
struct Names<'a> {
    program: &'a Program,
    /// The functions of the deployed contract, then of each contract that it creates.
    functions: Vec<Traceable<'a>>,
}

enum Named<'a, 'n> {
    /// A function of the deployed contract, or of one that it creates.
    Function(&'n Traceable<'a>),
    Item(usize),
}

impl<'a> Names<'a> {
    fn new(program: &'a Program) -> Names<'a> {
        let functions = [program].into_iter().chain(created(program)).flat_map(|p| {
            (0..p.functions.len()).map(move |f| {
                let (file, name) = key(p, f);
                let types = [parameter_types(p, f), short_parameter_types(p, f), located_parameter_types(p, f)];
                Traceable { program: p, f, file, typed: types.map(|t| name.clone() + &t), name }
            })
        });
        Names { program, functions: functions.collect() }
    }

    /// The functions that `query` names: those of the deployed contract, or if it has none, the different ones of the
    /// contracts that it creates.
    fn functions(&self, query: &str, is_last: bool) -> Vec<&Traceable<'a>> {
        let mut found: Vec<&Traceable> = vec![];
        for t in self.functions.iter().filter(|t| t.has_name(query, is_last)) {
            let is_own = std::ptr::eq(t.program, self.program);
            if (is_own || !found.iter().any(|g| std::ptr::eq(g.program, self.program)))
                && !found.iter().any(|g| g.is_same(t))
            {
                found.push(t);
            }
        }
        found
    }

    /// What `query` names: a function by its whole name, else an item, else a function by its last part. `Err` holds
    /// the functions if it names several.
    fn resolve<'n>(&'n self, query: &str) -> Result<Option<Named<'a, 'n>>, Vec<&'n Traceable<'a>>> {
        let one = |found: Vec<&'n Traceable<'a>>| match found.as_slice() {
            [] => Ok(None),
            [t] => Ok(Some(Named::Function(t))),
            _ => Err(found),
        };
        if let Some(named) = one(self.functions(query, false))? {
            return Ok(Some(named));
        }
        if let Some(i) = self.program.items.iter().position(|i| i.name == query) {
            return Ok(Some(Named::Item(i)));
        }
        one(self.functions(query, true))
    }

    /// The shortest name that leads to the function. Only parameter types with their files always do.
    fn label(&self, t: &Traceable) -> String {
        let [typed, _, located] = &t.typed;
        let names = [&t.name, typed].map(|name| [name.clone(), format!("{}:{name}", t.file)]);
        let leads = |name: &String| matches!(self.resolve(name), Ok(Some(Named::Function(g))) if g.is_same(t));
        names.into_iter().flatten().find(leads).unwrap_or_else(|| format!("{}:{located}", t.file))
    }

    /// The labels of functions of `owner`, which is one of the contracts.
    fn labels(&self, owner: &Program, functions: impl IntoIterator<Item = FnId>) -> Vec<String> {
        let one = |f: FnId| self.functions.iter().find(|t| std::ptr::eq(t.program, owner) && t.f == f);
        functions.into_iter().filter_map(one).map(|t| self.label(t)).collect()
    }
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

/// Why no function or item of the build has the name `query`: what the sources declare by it, if anything.
fn not_found(built: &Published, names: &Names, query: &str) -> Result<Diagnostic> {
    let program = &built.program;
    let after_file = |path: &str| query.strip_prefix(path)?.strip_prefix(':');
    let file = program.sources.files.iter().find_map(|s| Some((s.path.as_str(), after_file(&s.path)?)));
    let (file, name) = file.map_or((None, query), |(path, name)| (Some(path), name));
    let name = plain(name);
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
    let all = |p: &Program| names.labels(p, 0..p.functions.len()).join(", ");
    let children = created(program).into_iter().map(|c| format!("; {}, which it creates, holds {}", c.name, all(c)));
    let held = all(program) + &children.collect::<String>();
    Ok(unknown_name(format!("`{query}` can't be traced in the build of {}: it {why}. It holds {held}", built.name)))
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
                c.storage.iter().for_each(|s| {
                    let kind = if s.kind == FieldKind::Immutable { "an immutable" } else { "a storage field" };
                    see(Some(&c.name), &s.name, kind);
                });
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

/// The entry points of the deployed contract and of each contract that it creates that call the item `name`. Those of a
/// created contract follow its name.
fn item_reached_from(program: &Program, name: &str) -> Vec<String> {
    let calls = |p: &Program| reached_from(p, |c| c.items.iter().any(|i| p.items[*i].name == name));
    let mut out = calls(program);
    let children = created(program);
    for child in &children {
        let short = plain(&child.name);
        let is_shared = children.iter().any(|c| c.name != child.name && plain(&c.name) == short);
        let file = child.contracts.iter().find(|c| c.name == child.name).map(|c| &child.sources.files[c.file].path);
        let owner = match file.filter(|_| is_shared || short == plain(&program.name)) {
            Some(file) => format!("{file}:{short}"),
            None => short,
        };
        for entry in calls(child).into_iter().map(|entry| format!("{owner}.{entry}")) {
            // Several contracts may create this one.
            if !out.contains(&entry) {
                out.push(entry);
            }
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

    /// A function as `functions` in the manifest lists it: its name, its place, and the digests of its text and its
    /// meaning.
    fn described(&self, f: FnId) -> Value {
        let mut v = implementation(self.program, f);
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
    let (old_names, new_names) = (Names::new(&built.program), Names::new(current.program));
    let mut changed_calls = BTreeSet::new();
    let sides = [(old, &old_names, &old_calls, &new, &new_calls), (&new, &new_names, &new_calls, old, &old_calls)];
    for (a, names, a_calls, b, b_calls) in sides {
        let changed = |g: &&FnId| !b_calls.functions.iter().any(|h| b.own(*h) == a.own(**g));
        changed_calls.extend(names.labels(a.program, a_calls.functions.iter().filter(changed).copied()));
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
    let names = Names::new(program);
    let named = names.resolve(query).map_err(|found| {
        let labels: Vec<String> = found.into_iter().map(|t| names.label(t)).collect();
        unknown_name(format!("`{query}` is ambiguous in this build; name one of {}", labels.join(", ")))
    })?;
    match (named, &built.export) {
        (Some(Named::Function(&Traceable { program: owner, f, .. })), _) => {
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
                    "functions": names.labels(owner, calls.functions),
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
                "reached_from": item_reached_from(program, &program.items[i].name),
            }))
        }
        _ => bail!(not_found(built, &names, query)?),
    }
}
