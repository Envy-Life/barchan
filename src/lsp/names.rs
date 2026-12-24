//! Which declaration a name in Rattle source means: modules across files, imports, other crates and locals.
//!
//! This is an editor's reading, not Rattle's. It follows the module and import rules that contracts use and gives
//! no answer where it would have to guess. A build never consults it.

use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::{Path, PathBuf};

use serde_json::Value;

use super::files::Files;
use crate::project::MANIFEST_FILE;
use crate::syntax::{self, FnItem, Item, ItemKind, Name, Span, Token, TokenKind};

/// No answer is given past this many `use`s in a row, which bounds the stack.
const MAX_IMPORTS: usize = 1000;

/// One question's answers so far, for a module, a name in it and whether a module is wanted. The question being
/// answered has none, so that imports which form a cycle end, and each is looked at once.
#[derive(Default)]
struct Lookup {
    known: HashMap<(usize, String, bool), Option<Definition>>,
    depth: usize,
}

pub struct Source {
    pub path: PathBuf,
    pub text: String,
    pub tokens: Vec<Token>,
}

pub struct Module {
    /// The names from the crate's root to this module; empty for the root.
    pub path: Vec<String>,
    /// The index of its file in `World::sources`.
    pub source: usize,
    /// The declaration's extent if it is written `mod name { ... }`.
    pub inline: Option<Span>,
    pub items: Vec<Item>,
    pub parent: Option<usize>,
    pub children: BTreeMap<String, usize>,
    pub krate: usize,
}

pub struct Crate {
    /// The project's directory.
    pub root: PathBuf,
    /// The index of its root module in `World::modules`, unless `src/lib.rt` is missing.
    pub root_module: Option<usize>,
    /// Its dependencies: the name it uses, and the index in `World::crates`.
    pub dependencies: BTreeMap<String, usize>,
}

/// A project and the crates it depends on, as the editor has them now. `crates[0]` is the project's.
#[derive(Default)]
pub struct World {
    pub crates: Vec<Crate>,
    pub modules: Vec<Module>,
    pub sources: Vec<Source>,
}

/// What a path means.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Definition {
    Module(usize),
    /// The module, and the item's index in it.
    Item(usize, usize),
}

/// What the name under a cursor means.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Target {
    Global(Definition),
    /// A parameter or `let` name of the enclosing function: its declaration in the same file.
    Local(Name),
}

/// The dependencies in a project's manifest, by name. Reads only what it needs, since a manifest that is being
/// edited may not be valid, and reports nothing.
fn manifest_dependencies(root: &Path) -> BTreeMap<String, PathBuf> {
    let manifest: Value =
        fs::read(root.join(MANIFEST_FILE)).ok().and_then(|b| serde_json::from_slice(&b).ok()).unwrap_or_default();
    let entries = manifest["dependencies"].as_object().into_iter().flatten();
    entries
        .filter_map(|(name, entry)| {
            let path = root.join(entry["path"].as_str()?);
            Some((name.clone(), path.canonicalize().ok()?))
        })
        .collect()
}

impl World {
    /// Reads the project at `root` and everything it depends on.
    pub fn load(root: &Path, files: &Files) -> Self {
        let mut world = World::default();
        world.load_crate(root, files);
        world
    }

    fn load_crate(&mut self, root: &Path, files: &Files) -> usize {
        if let Some(known) = self.crates.iter().position(|c| c.root == root) {
            return known;
        }
        let krate = self.crates.len();
        self.crates.push(Crate { root: root.to_owned(), root_module: None, dependencies: BTreeMap::new() });
        let src = root.join("src");
        if let Some((source, items)) = self.load_source(&src.join("lib.rt"), files) {
            let module =
                Module { path: vec![], source, inline: None, items, parent: None, children: BTreeMap::new(), krate };
            self.crates[krate].root_module = Some(self.modules.len());
            self.modules.push(module);
            self.load_children(self.modules.len() - 1, &src, files);
        }
        for (name, path) in manifest_dependencies(root) {
            let dependency = self.load_crate(&path, files);
            self.crates[krate].dependencies.insert(name, dependency);
        }
        krate
    }

    fn load_source(&mut self, path: &Path, files: &Files) -> Option<(usize, Vec<Item>)> {
        // A module that names its own file again is an error Rattle reports; reading it once is enough.
        if self.sources.iter().any(|s| s.path == path) {
            return None;
        }
        let text = files.text(path)?;
        let items = syntax::parse(&text);
        self.sources.push(Source { path: path.to_owned(), tokens: syntax::lex(&text), text });
        Some((self.sources.len() - 1, items))
    }

    fn load_children(&mut self, parent: usize, src: &Path, files: &Files) {
        let declared: Vec<(String, Span, Option<Vec<Item>>)> = self.modules[parent]
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ItemKind::Mod { name, items } => Some((name.text.clone(), item.span, items.clone())),
                _ => None,
            })
            .collect();
        for (name, span, inline) in declared {
            let mut path = self.modules[parent].path.clone();
            path.push(name.clone());
            let loaded = match inline {
                Some(items) => Some((self.modules[parent].source, items, Some(span))),
                None => {
                    let file = path.iter().fold(src.to_owned(), |p, name| p.join(name)).with_extension("rt");
                    self.load_source(&file, files).map(|(source, items)| (source, items, None))
                }
            };
            let Some((source, items, inline)) = loaded else { continue };
            let child = self.modules.len();
            let krate = self.modules[parent].krate;
            self.modules.push(Module {
                path,
                source,
                inline,
                items,
                parent: Some(parent),
                children: BTreeMap::new(),
                krate,
            });
            self.modules[parent].children.insert(name, child);
            self.load_children(child, src, files);
        }
    }

    pub fn source_of(&self, path: &Path) -> Option<usize> {
        self.sources.iter().position(|s| s.path == path)
    }

    /// The innermost module whose text holds `at`.
    pub fn module_at(&self, source: usize, at: usize) -> Option<usize> {
        let holds = |m: &Module| m.source == source && m.inline.is_none_or(|span| span.start <= at && at < span.end);
        (0..self.modules.len())
            .filter(|i| holds(&self.modules[*i]))
            .min_by_key(|i| self.modules[*i].inline.map_or(usize::MAX, |s| s.end - s.start))
    }

    pub fn item(&self, module: usize, item: usize) -> &Item {
        &self.modules[module].items[item]
    }

    pub fn function(&self, definition: Definition) -> Option<(&FnItem, &Item, &Source)> {
        let Definition::Item(module, item) = definition else { return None };
        let item = self.item(module, item);
        let ItemKind::Fn(f) = &item.kind else { return None };
        Some((f, item, &self.sources[self.modules[module].source]))
    }

    /// Where a definition is written: its file and its name there. A module in its own file is that file's start.
    pub fn place(&self, definition: Definition) -> (&Source, Span) {
        let (module, name) = match definition {
            Definition::Item(module, item) => (module, item_name(self.item(module, item)).map(|n| n.span)),
            Definition::Module(module) => {
                let m = &self.modules[module];
                let written = m.inline.and_then(|_| {
                    let parent = &self.modules[m.parent?];
                    parent.items.iter().find_map(|i| match &i.kind {
                        ItemKind::Mod { name, items: Some(_) } if Some(&name.text) == m.path.last() => Some(name.span),
                        _ => None,
                    })
                });
                (module, written)
            }
        };
        (&self.sources[self.modules[module].source], name.unwrap_or(Span::new(0, 0)))
    }

    /// Resolves a path written in `module`. `as_module` asks for a module where a function shares its name.
    pub fn resolve(&self, module: usize, path: &[&str], as_module: bool) -> Option<Definition> {
        self.resolve_within(module, path, as_module, &mut Lookup::default())
    }

    fn resolve_within(&self, module: usize, path: &[&str], as_module: bool, lookup: &mut Lookup) -> Option<Definition> {
        let (first, rest) = path.split_first()?;
        let krate = &self.crates[self.modules[module].krate];
        let start = match *first {
            "crate" => Definition::Module(krate.root_module?),
            "self" => Definition::Module(module),
            "super" => Definition::Module(self.modules[module].parent?),
            name => {
                let wants_module = as_module || !rest.is_empty();
                self.member(module, name, wants_module, lookup).or_else(|| {
                    let root = self.crates[*krate.dependencies.get(name)?].root_module?;
                    Some(Definition::Module(root))
                })?
            }
        };
        let mut at = start;
        for (i, name) in rest.iter().enumerate() {
            let Definition::Module(inside) = at else { return None };
            at = match *name {
                "super" => Definition::Module(self.modules[inside].parent?),
                name => self.member(inside, name, as_module || i + 1 < rest.len(), lookup)?,
            };
        }
        Some(at)
    }

    /// The module or item that `name` means as a direct member of `module`, following its imports.
    fn member(&self, module: usize, name: &str, as_module: bool, lookup: &mut Lookup) -> Option<Definition> {
        let question = (module, name.to_owned(), as_module);
        if let Some(known) = lookup.known.get(&question) {
            return *known;
        }
        if lookup.depth == MAX_IMPORTS {
            return None;
        }
        lookup.known.insert(question.clone(), None);
        lookup.depth += 1;
        let found = self.find_member(module, name, as_module, lookup);
        lookup.depth -= 1;
        lookup.known.insert(question, found);
        found
    }

    fn find_member(&self, module: usize, name: &str, as_module: bool, lookup: &mut Lookup) -> Option<Definition> {
        let m = &self.modules[module];
        let child = || m.children.get(name).map(|c| Definition::Module(*c));
        let item = || {
            let named = |i: &Item| {
                !matches!(i.kind, ItemKind::Mod { .. } | ItemKind::Use { .. })
                    && item_name(i).is_some_and(|n| n.text == name)
            };
            m.items.iter().position(named).map(|i| Definition::Item(module, i))
        };
        let own = if as_module { child().or_else(item) } else { item().or_else(child) };
        own.or_else(|| {
            m.items.iter().find_map(|i| match &i.kind {
                ItemKind::Use { path, alias } if alias.text == name => {
                    let path: Vec<&str> = path.iter().map(|n| n.text.as_str()).collect();
                    self.resolve_within(module, &path, as_module, lookup)
                }
                _ => None,
            })
        })
        .or_else(|| {
            m.items.iter().find_map(|i| {
                let ItemKind::Use { path, alias } = &i.kind else { return None };
                if alias.text != "*" {
                    return None;
                }
                let path: Vec<&str> = path[..path.len() - 1].iter().map(|n| n.text.as_str()).collect();
                let Definition::Module(from) = self.resolve_within(module, &path, true, lookup)? else { return None };
                self.member(from, name, as_module, lookup)
            })
        })
    }

    /// The names that can follow `path::`, or that are in scope if `path` is empty, with what each means.
    pub fn members(&self, module: usize, path: &[&str]) -> Vec<(String, Definition)> {
        let inside = if path.is_empty() {
            module
        } else {
            match self.resolve(module, path, true) {
                Some(Definition::Module(m)) => m,
                _ => return vec![],
            }
        };
        let m = &self.modules[inside];
        let mut out: BTreeMap<String, Definition> = BTreeMap::new();
        for item in &m.items {
            // Another module's private items and imports are not members for this one.
            let visible = item.public || self.encloses(inside, module);
            let names = match &item.kind {
                _ if !visible => vec![],
                ItemKind::Use { path, alias } if alias.text == "*" => {
                    let from: Vec<&str> = path[..path.len() - 1].iter().map(|n| n.text.as_str()).collect();
                    // One level is enough to list what contracts import; `resolve` follows longer chains.
                    match self.resolve(inside, &from, true) {
                        Some(Definition::Module(from)) if from != inside => self.modules[from]
                            .items
                            .iter()
                            .filter(|i| i.public)
                            .filter_map(|i| item_name(i).map(|n| n.text.clone()))
                            .collect(),
                        _ => vec![],
                    }
                }
                _ => item_name(item).map(|n| n.text.clone()).into_iter().collect(),
            };
            for name in names {
                if let Some(definition) = self.resolve(inside, &["self", &name], false) {
                    out.insert(name, definition);
                }
            }
        }
        if path.is_empty() {
            let krate = &self.crates[m.krate];
            for (name, dependency) in &krate.dependencies {
                if let Some(root) = self.crates[*dependency].root_module {
                    out.entry(name.clone()).or_insert(Definition::Module(root));
                }
            }
        }
        out.into_iter().collect()
    }

    /// Whether `inner` is `outer` or below it, so that it sees `outer`'s private items.
    fn encloses(&self, outer: usize, inner: usize) -> bool {
        std::iter::successors(Some(inner), |m| self.modules[*m].parent).any(|m| m == outer)
    }

    /// What the name at the byte offset `at` means, and where that name is.
    pub fn target(&self, source: usize, at: usize) -> Option<(Target, Span)> {
        let Source { text, tokens, .. } = &self.sources[source];
        let ident = |i: &usize| tokens[*i].kind == TokenKind::Ident && tokens[*i].span.touches(at);
        // Between two names a cursor belongs to the one that starts there. No earlier token reaches it.
        let after = tokens.partition_point(|t| t.span.start <= at);
        let index = (after.saturating_sub(2)..after).rfind(ident)?;
        let span = tokens[index].span;
        let module = self.module_at(source, span.start)?;
        if let Some(definition) = self.declared_at(module, span) {
            return Some((Target::Global(definition), span));
        }
        // A `use` tree's paths are shared between its branches, so they come from the parsed item.
        for item in &self.modules[module].items {
            let ItemKind::Use { path, alias } = &item.kind else { continue };
            if !(item.span.start <= span.start && span.end <= item.span.end) {
                continue;
            }
            let names: Vec<&str> = path.iter().map(|n| n.text.as_str()).collect();
            let end = if alias.span == span { Some(names.len()) } else { None };
            let Some(end) = end.or_else(|| path.iter().position(|n| n.span == span).map(|i| i + 1)) else { continue };
            let definition = self.resolve(module, &names[..end], end < names.len())?;
            return Some((Target::Global(definition), span));
        }
        let mut path = vec![span.text(text)];
        let mut i = index;
        while i >= 2 && tokens[i - 1].span.text(text) == "::" && tokens[i - 2].kind == TokenKind::Ident {
            i -= 2;
            path.insert(0, tokens[i].span.text(text));
        }
        let before = i.checked_sub(1).map_or("", |b| tokens[b].span.text(text));
        if matches!(before, "." | "::") {
            return None;
        }
        let next = tokens.get(index + 1).map_or("", |t| t.span.text(text));
        let followed = next == "::";
        if path.len() == 1 && !followed {
            let local = self.locals(source, span.start).into_iter().rev().find(|n| n.text == path[0]);
            // `name:` declares a parameter or local, or else names a field, which this reading does not follow.
            if next == ":" && local.as_ref().is_none_or(|n| n.span != span) {
                return None;
            }
            if let Some(local) = local {
                return Some((Target::Local(local), span));
            }
        }
        self.resolve(module, &path, followed).map(|d| (Target::Global(d), span))
    }

    /// The item or module of `module` whose own name is at `span`.
    fn declared_at(&self, module: usize, span: Span) -> Option<Definition> {
        let m = &self.modules[module];
        m.items.iter().enumerate().find_map(|(i, item)| match &item.kind {
            ItemKind::Use { .. } => None,
            ItemKind::Mod { name, .. } if name.span == span => {
                m.children.get(&name.text).map(|c| Definition::Module(*c))
            }
            ItemKind::Mod { .. } => None,
            _ => (item_name(item)?.span == span).then_some(Definition::Item(module, i)),
        })
    }

    /// The parameters and `let` names in scope at `at`, outermost first, so the last of a name is the one meant.
    ///
    /// This reads tokens, so it works inside a function that does not parse yet. A `let` name is in scope after
    /// its statement's `;`, except that the name itself counts where it is written.
    pub fn locals(&self, source: usize, at: usize) -> Vec<Name> {
        let Source { text, tokens, .. } = &self.sources[source];
        let word = |i: usize| tokens.get(i).map_or("", |t: &Token| t.span.text(text));
        // The last `fn` before the cursor. Functions don't nest in contracts.
        let Some(start) = (0..tokens.partition_point(|t| t.span.start <= at)).rfind(|i| word(*i) == "fn") else {
            return vec![];
        };
        let named = |i: usize| Name { text: word(i).to_owned(), span: tokens[i].span };
        let mut scopes: Vec<Vec<Name>> = vec![vec![]];
        let mut brackets = 0usize;
        let mut in_params = true;
        // A `let` pattern's names, and the bracket depth at which the statement ends.
        let mut pending: Option<(Vec<Name>, usize)> = None;
        let mut in_pattern = false;
        for (i, token) in tokens.iter().enumerate().skip(start + 1) {
            let w = word(i);
            let is_ident = token.kind == TokenKind::Ident;
            // Every parameter is in scope in the whole function, its own list included.
            if !in_params && token.span.start >= at && !(in_pattern && token.span.start == at) {
                break;
            }
            match w {
                "(" | "[" | "{" => {
                    brackets += 1;
                    if w == "{" {
                        scopes.push(vec![]);
                    }
                }
                ")" | "]" | "}" => {
                    brackets = brackets.saturating_sub(1);
                    in_params &= brackets > 0;
                    if w == "}" && scopes.len() > 1 {
                        scopes.pop();
                        // Unless the body or another `clause { ... }` follows, the function ended before the cursor.
                        if scopes.len() == 1 && brackets == 0 && word(i + 1) != "{" && word(i + 2) != "{" {
                            return vec![];
                        }
                    }
                }
                "let" => {
                    // A statement still missing its `;` binds its names all the same.
                    if let Some((names, _)) = pending.take_if(|(_, depth)| *depth == brackets) {
                        scopes.last_mut().expect("the outermost scope").extend(names);
                    }
                    pending = Some((vec![], brackets));
                    in_pattern = true;
                }
                "=" | ":" if in_pattern => in_pattern = false,
                ";" => {
                    if let Some((names, _)) = pending.take_if(|(_, depth)| *depth == brackets) {
                        scopes.last_mut().expect("the outermost scope").extend(names);
                    }
                }
                _ if in_pattern && is_ident && !matches!(w, "mut" | "_") => {
                    let name = named(i);
                    if name.span.touches(at) {
                        return [scopes.concat(), vec![name]].concat();
                    }
                    pending.as_mut().expect("a pattern belongs to a `let`").0.push(name);
                }
                _ if in_params && brackets == 1 && is_ident && word(i + 1) == ":" => scopes[0].push(named(i)),
                _ => {}
            }
        }
        scopes.concat()
    }
}

/// The name an item declares.
pub fn item_name(item: &Item) -> Option<&Name> {
    match &item.kind {
        ItemKind::Fn(f) => Some(&f.name),
        ItemKind::Mod { name, .. } | ItemKind::Const { name, .. } => Some(name),
        ItemKind::Use { alias, .. } => Some(alias),
        ItemKind::Other { name } => name.as_ref(),
    }
}
