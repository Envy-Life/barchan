//! What an editor asks about a program that may be unfinished: every error it can find, and what each name means.
//!
//! `load` and `check` stop at the first error. This goes on: it leaves out the text or the declaration at fault and
//! looks at the rest. What is left out makes other errors, such as an unknown name, so an error that may only follow
//! from a gap is not reported. A program without errors here is one that `check` accepts.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::io;
use std::path::{Component, Path, PathBuf};
use std::sync::Mutex;

use anyhow::{Context, Result, ensure};

use super::ast::{Constructor, Contract, Decl, File, Function, Library, Name};
use super::check::{LocalType, survey};
use super::load::{Disk, EXTENSION, Loaded, Loader, Recovery, Store, relative};
use super::source::{Diag, Span};
use super::{on_deep_stack, syntax};

/// How many declarations may be left out before the rest is not looked at.
const MAX_GAPS: usize = 64;

/// A program as an editor has it.
#[derive(Debug)]
pub struct Analysis {
    /// The files, with their whole text. The syntax trees lack what could not be read or resolved.
    pub loaded: Loaded,
    /// The path of each file, in the same order.
    pub paths: Vec<PathBuf>,
    /// Where an imported file was looked for and could not be read.
    pub missing: Vec<PathBuf>,
    /// By position. One for each file that does not parse, one for each bad import, one for each bad declaration, and
    /// one for each function or constructor.
    pub errors: Vec<Diag>,
    /// The declared name that each used name means, by their spans.
    pub uses: HashMap<Span, Span>,
    /// The type of each local, by its declared name.
    pub locals: HashMap<Span, LocalType>,
}

/// Analyzes the program whose root file is `root`. `open` holds the texts that replace files on disk, by their path.
/// `deploys` says that the root must define a contract to deploy, as `check` demands of every program.
pub fn analyze(root: &Path, open: &BTreeMap<PathBuf, String>, deploys: bool) -> Result<Analysis> {
    let name = root.file_name().and_then(|n| n.to_str()).context("the root file has no name in UTF-8")?;
    ensure!(name.ends_with(EXTENSION), "{} does not end in `{EXTENSION}`", root.display());
    let directory = root.parent().context("the root file has no directory")?.canonicalize()?;
    let missing = Mutex::default();
    let mut store = Overlay { disk: Disk { root: directory.clone() }, open, missing: &missing };
    let bytes = store.read(name).with_context(|| format!("cannot read {}", root.display()))?;
    let (loaded, recovery) = Loader::new(store).recover(name.to_owned(), bytes)?;
    let paths = loaded.sources.files.iter().map(|f| normalized(&directory.join(&f.path))).collect();
    let analysis = on_deep_stack(|| check(loaded, recovery, deploys)).map_err(anyhow::Error::msg)?;
    let missing = missing.into_inner().expect("no reader panicked");
    Ok(Analysis { paths, missing, ..analysis })
}

/// Applies `..` by name. `Disk` has checked that no symbolic link is in the way.
fn normalized(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for part in path.components() {
        match part {
            Component::ParentDir => drop(out.pop()),
            part => out.push(part),
        }
    }
    out
}

/// Open documents over the files on disk.
struct Overlay<'a> {
    disk: Disk,
    open: &'a BTreeMap<PathBuf, String>,
    missing: &'a Mutex<Vec<PathBuf>>,
}

impl Overlay<'_> {
    fn note_missing<T>(&self, path: PathBuf, result: io::Result<T>) -> io::Result<T> {
        if result.is_err() {
            self.missing.lock().expect("no reader panicked").push(path);
        }
        result
    }
}

impl Store for Overlay<'_> {
    fn find(&self, path: &str) -> io::Result<String> {
        let named = normalized(&self.disk.root.join(path));
        let found = self.disk.find(path).or_else(|error| {
            // A new file may be open before it is saved.
            if self.open.contains_key(&named) { Ok(relative(&self.disk.root, &named)) } else { Err(error) }
        });
        self.note_missing(named, found)
    }

    fn read(&mut self, file: &str) -> io::Result<Vec<u8>> {
        let path = normalized(&self.disk.root.join(file));
        match self.open.get(&path) {
            Some(text) => Ok(text.clone().into_bytes()),
            None => {
                let read = self.disk.read(file);
                self.note_missing(path, read)
            }
        }
    }
}

/// What was left out, and so which errors may only follow from it.
#[derive(Default)]
struct Gaps {
    /// Names that a gap may declare.
    names: HashSet<String>,
    /// Code around a gap, or code that uses what a gap declares without naming it.
    code: Vec<Span>,
    /// The files that see a gap in some file's declarations. A name that means nothing there may be declared in it.
    files: Vec<bool>,
}

impl Gaps {
    /// Whether the error may only follow from a gap. The checker's messages put each name in backticks.
    fn explain(&self, diag: &Diag, unknown: &HashSet<Span>) -> bool {
        let within =
            |outer: &Span| outer.file == diag.span.file && outer.start <= diag.span.start && diag.span.end <= outer.end;
        self.code.iter().any(within)
            || self.files[diag.span.file as usize] && unknown.contains(&diag.span)
            || diag.message.split('`').skip(1).step_by(2).any(|name| self.names.contains(name))
    }
}

fn check(mut loaded: Loaded, recovery: Recovery, deploys: bool) -> Analysis {
    let mut gaps = Gaps { files: vec![false; loaded.files.len()], ..Gaps::default() };
    for part in &recovery.skipped {
        match code_around(&loaded.files[part.file as usize], *part) {
            Some(code) => gaps.code.push(code),
            None => {
                let text = loaded.sources.text(*part);
                gaps.names.extend(syntax::identifiers(text).into_iter().map(str::to_owned));
                gaps.files[part.file as usize] = true;
                if text.len() == loaded.sources.file(*part).text.len() {
                    gaps.code.push(*part);
                }
            }
        }
    }
    for name in recovery.imports.iter().flat_map(|i| &i.names) {
        gaps.names.insert(name.alias.as_ref().unwrap_or(&name.name).text.clone());
    }
    // Imports form no cycle, so each round reaches the files one import further away.
    while let Some(file) =
        (0..gaps.files.len()).find(|f| !gaps.files[*f] && loaded.imports[*f].iter().any(|i| gaps.files[*i]))
    {
        gaps.files[file] = true;
    }
    let mut errors = recovery.errors;
    let mut found = survey(&loaded, deploys);
    for _ in 0..MAX_GAPS {
        let Some(diag) = found.declaration.take() else { break };
        let removed = remove(&mut loaded.files[diag.span.file as usize], diag.span);
        if !gaps.explain(&diag, &found.unknown) {
            errors.push(diag);
        }
        let Some(gap) = removed else { break };
        gaps.names.extend(gap.names);
        gaps.code.extend(gap.code);
        let before = std::mem::replace(&mut found, survey(&loaded, deploys));
        // Keep what the declaration that is now gone used.
        found.uses = before.uses.into_iter().chain(found.uses).collect();
    }
    let deploying = |diag: &Diag| diag.span == Span::default() && !gaps.names.is_empty();
    errors.extend(found.code.into_iter().filter(|diag| !gaps.explain(diag, &found.unknown) && !deploying(diag)));
    errors.sort_by_key(|diag| (diag.span.file, diag.span.start));
    Analysis { loaded, paths: vec![], missing: vec![], errors, uses: found.uses, locals: found.locals }
}

fn holds(outer: Span, inner: Span) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

/// The function or constructor that holds `part`.
fn code_around(file: &File, part: Span) -> Option<Span> {
    let functions = |all: &[Function]| all.iter().map(|f| f.span).find(|s| holds(*s, part));
    file.decls.iter().find_map(|decl| match decl {
        Decl::Fn(f) => Some(f.span).filter(|s| holds(*s, part)),
        Decl::Library(l) => functions(&l.functions),
        Decl::Contract(c) => {
            let constructor = c.constructor.as_ref().map(|k| k.span).filter(|s| holds(*s, part));
            functions(&c.functions).or(constructor)
        }
        _ => None,
    })
}

/// A declaration that was removed: the names it leaves without a meaning.
#[derive(Default)]
struct Gap {
    names: Vec<String>,
    code: Option<Span>,
}

impl From<&Name> for Gap {
    fn from(name: &Name) -> Gap {
        Gap { names: vec![name.text.clone()], code: None }
    }
}

/// Removes the element whose span holds `at`.
fn take<T>(list: &mut Vec<T>, at: Span, span: impl Fn(&T) -> Span) -> Option<T> {
    let i = list.iter().position(|e| holds(span(e), at))?;
    Some(list.remove(i))
}

/// Removes the smallest declaration around `at`: a name of an import, a member, or a whole declaration.
fn remove(file: &mut File, at: Span) -> Option<Gap> {
    for import in &mut file.imports {
        let whole =
            |n: &super::ast::ImportName| n.alias.as_ref().map_or(n.name.span, |alias| n.name.span.to(alias.span));
        if let Some(name) = take(&mut import.names, at, whole) {
            return Some(name.alias.as_ref().unwrap_or(&name.name).into());
        }
    }
    let gap = file.decls.iter_mut().find_map(|decl| match decl {
        Decl::Library(l) if holds(l.span, at) => library_member(l, at),
        Decl::Contract(c) if holds(c.span, at) => contract_member(c, at),
        _ => None,
    });
    gap.or_else(|| take(&mut file.decls, at, Decl::span).map(|decl| Gap::from(decl.name())))
}

fn library_member(l: &mut Library, at: Span) -> Option<Gap> {
    take(&mut l.consts, at, |d| d.span)
        .map(|d| Gap::from(&d.name))
        .or_else(|| take(&mut l.structs, at, |d| d.span).map(|d| Gap::from(&d.name)))
        .or_else(|| take(&mut l.enums, at, |d| d.span).map(|d| Gap::from(&d.name)))
        .or_else(|| take(&mut l.errors, at, |d| d.span).map(|d| Gap::from(&d.name)))
        .or_else(|| take(&mut l.functions, at, |d| d.span).map(|d| Gap::from(&d.name)))
}

fn contract_member(c: &mut Contract, at: Span) -> Option<Gap> {
    if let Some(base) = take(&mut c.bases, at, |b| b.span) {
        // The contract's code may use what it no longer inherits.
        return Some(Gap { code: Some(c.span), ..Gap::from(&base) });
    }
    if c.layout.as_ref().is_some_and(|l| holds(l.span, at)) {
        c.layout = None;
        return Some(Gap::default());
    }
    if let Some(Constructor { .. }) = c.constructor.take_if(|k| holds(k.span, at)) {
        // Whoever creates the contract or derives from it gives arguments.
        return Some(Gap::from(&c.name));
    }
    take(&mut c.consts, at, |d| d.span)
        .map(|d| Gap::from(&d.name))
        .or_else(|| take(&mut c.structs, at, |d| d.span).map(|d| Gap::from(&d.name)))
        .or_else(|| take(&mut c.enums, at, |d| d.span).map(|d| Gap::from(&d.name)))
        .or_else(|| take(&mut c.errors, at, |d| d.span).map(|d| Gap::from(&d.name)))
        .or_else(|| take(&mut c.storage, at, |d| d.span).map(|d| Gap::from(&d.name)))
        .or_else(|| take(&mut c.events, at, |d| d.span).map(|d| Gap::from(&d.name)))
        .or_else(|| take(&mut c.functions, at, |d| d.span).map(|d| Gap::from(&d.name)))
}
