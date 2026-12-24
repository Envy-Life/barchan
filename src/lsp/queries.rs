//! Answers to an editor's questions about names: definition, references, hover, completion and symbols.

use std::collections::HashSet;
use std::path::Path;

use serde_json::{Value, json};

use super::files::{Files, range};
use super::names::{Definition, Source, Target, World, item_name};
use crate::codegen::abi::AbiType;
use crate::declare::{self, DeclKind, Outline};
use crate::syntax::{ClauseKind, FnItem, Item, ItemKind, LineIndex, Name, Span, TokenKind};

/// LSP's `CompletionItemKind` numbers.
pub mod completion {
    pub const FUNCTION: u8 = 3;
    pub const FIELD: u8 = 5;
    pub const VARIABLE: u8 = 6;
    pub const MODULE: u8 = 9;
    pub const KEYWORD: u8 = 14;
    pub const EVENT: u8 = 23;
    pub const CONSTANT: u8 = 21;
    pub const TYPE: u8 = 22;
}

/// LSP's `SymbolKind` numbers.
pub mod symbol {
    pub const MODULE: u8 = 2;
    pub const CLASS: u8 = 5;
    pub const METHOD: u8 = 6;
    pub const FIELD: u8 = 8;
    pub const CONSTRUCTOR: u8 = 9;
    pub const FUNCTION: u8 = 12;
    pub const CONSTANT: u8 = 14;
    pub const EVENT: u8 = 24;
    pub const STRUCT: u8 = 23;
}

const RATTLE_KEYWORDS: [&str; 14] = [
    "const", "crate", "else", "ensures", "fn", "if", "let", "mod", "prove!", "pub", "requires", "return", "super",
    "use",
];
const RATTLE_TYPES: [&str; 7] = ["bool", "u8", "u16", "u32", "u64", "u128", "usize"];
const DECLARATIONS: [&str; 8] = ["item", "extern", "storage", "event", "constructor", "pure", "view", "nonpayable"];
const STATEMENTS: [&str; 7] = ["let", "require", "if", "else", "emit", "return", "iszero"];
const VALUES: [&str; 5] = ["caller", "this", "true", "false", "divmod"];

/// A question about one position: the project's names, its open files, and the byte offset in the file at `path`.
pub struct Query<'q> {
    pub world: &'q World,
    pub files: &'q Files,
    pub path: &'q Path,
    pub at: usize,
}

/// A name in a `CONTRACT` file.
enum Declared {
    /// The declaration's index in the outline.
    Declaration(usize),
    Local(Name),
}

/// The word under a cursor in a `CONTRACT` file, and what it means there.
fn declared(outline: &Outline, at: usize) -> Option<(Declared, Span)> {
    let i = outline
        .words
        .iter()
        .rposition(|w| w.span.touches(at) && w.text.starts_with(|c: char| c.is_alphabetic() || c == '_'))?;
    let word = &outline.words[i];
    let is_word = |i: Option<usize>, text: &str| i.and_then(|i| outline.words.get(i)).is_some_and(|w| w.text == text);
    // An endpoint may share its item's name, so its own name comes first.
    if let Some(own) = outline.decls.iter().position(|d| d.name.span == word.span) {
        return Some((Declared::Declaration(own), word.span));
    }
    // `target.name(…)` names an extern, never a local.
    if !is_word(i.checked_sub(1), ".")
        && let Some(local) = outline.locals(word.span.end).into_iter().rfind(|l| l.text == word.text)
    {
        return Some((Declared::Local(local), word.span));
    }
    let named = |d: &declare::OutlineDecl| d.kind != DeclKind::Endpoint && d.name.text == word.text;
    outline.decls.iter().position(named).map(|d| (Declared::Declaration(d), word.span))
}

impl Query<'_> {
    fn is_contract(&self) -> bool {
        self.path.file_name().is_some_and(|n| n == declare::FILE)
    }

    fn source(&self) -> Option<usize> {
        self.world.source_of(self.path)
    }

    /// The `Location` of the function that an item names.
    pub fn proved(&self, item: &str) -> Option<Value> {
        self.item_function(item).map(|f| self.place(f))
    }

    /// What `hover` shows for that function.
    pub fn describe_proved(&self, item: &str) -> Option<String> {
        self.describe(self.item_function(item)?)
    }

    /// The project's own function that an item names.
    fn item_function(&self, name: &str) -> Option<Definition> {
        self.world.resolve(self.world.crates.first()?.root_module?, &["crate", name], false)
    }

    fn place(&self, definition: Definition) -> Value {
        let (source, span) = self.world.place(definition);
        self.files.location(&source.path, &source.text, span)
    }

    /// The `Location` of the declaration, or null.
    pub fn definition(&self) -> Option<Value> {
        if self.is_contract() {
            let text = self.files.text(self.path)?;
            let outline = Outline::read(&text);
            let (found, _) = declared(&outline, self.at)?;
            let span = match found {
                Declared::Local(name) => name.span,
                Declared::Declaration(d) => {
                    let decl = &outline.decls[d];
                    // From an item's declaration, go on to the proved function.
                    if decl.kind == DeclKind::Item && decl.name.span.touches(self.at) {
                        return self.item_function(&decl.name.text).map(|f| self.place(f));
                    }
                    decl.name.span
                }
            };
            return Some(self.files.location(self.path, &text, span));
        }
        let source = self.source()?;
        Some(match self.world.target(source, self.at)?.0 {
            Target::Global(definition) => self.place(definition),
            Target::Local(name) => self.files.location(self.path, &self.world.sources[source].text, name.span),
        })
    }

    /// Every place in the project and its dependencies that means what the cursor means.
    pub fn references(&self) -> Option<Vec<Value>> {
        let contract = self.contract_file();
        let outline = contract.as_ref().map(|(_, text)| Outline::read(text));
        let mut out = vec![];
        if self.is_contract() {
            let (path, text) = contract?;
            let outline = outline?;
            let (found, _) = declared(&outline, self.at)?;
            for word in &outline.words {
                let same = match (&found, declared(&outline, word.span.start)) {
                    (Declared::Declaration(a), Some((Declared::Declaration(b), span))) => *a == b && span == word.span,
                    (Declared::Local(a), Some((Declared::Local(b), span))) => a.span == b.span && span == word.span,
                    _ => false,
                };
                if same {
                    out.push(self.files.location(&path, &text, word.span));
                }
            }
            if let Declared::Declaration(d) = found
                && outline.decls[d].kind == DeclKind::Item
                && let Some(function) = self.item_function(&outline.decls[d].name.text)
            {
                out.extend(self.uses(&Target::Global(function), None));
            }
            return Some(out);
        }
        let source = self.source()?;
        let (target, _) = self.world.target(source, self.at)?;
        out.extend(self.uses(&target, matches!(target, Target::Local(_)).then_some(source)));
        if let (Target::Global(definition), Some((path, text)), Some(outline)) = (&target, contract, outline)
            && let Some((f, ..)) = self.world.function(*definition)
            && self.item_function(&f.name.text) == Some(*definition)
            && let Some(item) = outline.decl(&f.name.text).filter(|d| d.kind == DeclKind::Item)
        {
            out.push(self.files.location(&path, &text, item.name.span));
        }
        Some(out)
    }

    /// The project's `CONTRACT` and its text.
    fn contract_file(&self) -> Option<(std::path::PathBuf, String)> {
        let path = self.world.crates.first()?.root.join(declare::FILE);
        let text = self.files.text(&path)?;
        Some((path, text))
    }

    /// The names in Rattle source that mean `target`; only in the source `within` if given.
    fn uses(&self, target: &Target, within: Option<usize>) -> Vec<Value> {
        let mut out = vec![];
        let names = self.names_of(target);
        for (i, source) in self.world.sources.iter().enumerate() {
            if within.is_some_and(|w| w != i) {
                continue;
            }
            let may_mean =
                |t: &&crate::syntax::Token| t.kind == TokenKind::Ident && names.contains(t.span.text(&source.text));
            for token in source.tokens.iter().filter(may_mean) {
                let found = self.world.target(i, token.span.start);
                if found.is_some_and(|(t, span)| t == *target && span == token.span) {
                    out.push(self.files.location(&source.path, &source.text, token.span));
                }
            }
        }
        out
    }

    /// Every word that can mean `target`: its own name, and each that a `use` or a manifest gives something else.
    fn names_of<'n>(&'n self, target: &'n Target) -> HashSet<&'n str> {
        let definition = match target {
            Target::Local(name) => return HashSet::from([name.text.as_str()]),
            Target::Global(definition) => *definition,
        };
        let items = self.world.modules.iter().flat_map(|m| &m.items);
        let mut out: HashSet<&str> = items
            .filter_map(|item| match &item.kind {
                ItemKind::Use { path, alias } if path.last() != Some(alias) => Some(alias.text.as_str()),
                _ => None,
            })
            .collect();
        match definition {
            Definition::Item(module, item) => {
                out.extend(item_name(self.world.item(module, item)).map(|n| n.text.as_str()));
            }
            Definition::Module(module) => {
                out.extend(["crate", "self", "super"]);
                out.extend(self.world.modules[module].path.last().map(String::as_str));
                out.extend(self.world.crates.iter().flat_map(|c| c.dependencies.keys()).map(String::as_str));
            }
        }
        out
    }

    /// Markdown about the name under the cursor.
    pub fn hover(&self) -> Option<Value> {
        let (markdown, text, span) = if self.is_contract() {
            let text = self.files.text(self.path)?;
            let outline = Outline::read(&text);
            let (found, span) = declared(&outline, self.at)?;
            let markdown = match found {
                Declared::Local(name) => code("rattle-contract", line_of(&text, name.span)),
                Declared::Declaration(d) => {
                    let decl = &outline.decls[d];
                    let own = code("rattle-contract", decl.signature.text(&text));
                    let proved = (decl.kind == DeclKind::Item).then(|| self.item_function(&decl.name.text)).flatten();
                    match proved.and_then(|f| self.describe(f)) {
                        Some(function) => format!("{own}\n\n{function}"),
                        None => own,
                    }
                }
            };
            (markdown, text, span)
        } else {
            let source = self.source()?;
            let text = self.world.sources[source].text.clone();
            let (target, span) = self.world.target(source, self.at)?;
            let markdown = match target {
                Target::Local(name) => code("rattle", line_of(&text, name.span)),
                Target::Global(definition) => self.describe(definition)?,
            };
            (markdown, text, span)
        };
        Some(json!({
            "contents": { "kind": "markdown", "value": markdown },
            "range": range(&LineIndex::new(&text), span),
        }))
    }

    /// A definition's signature with its clauses, its module and its documentation.
    fn describe(&self, definition: Definition) -> Option<String> {
        let (module, shown, docs) = match definition {
            Definition::Module(module) => (module, None, vec![]),
            Definition::Item(module, i) => {
                let item = self.world.item(module, i);
                let source = &self.world.sources[self.world.modules[module].source];
                let shown = match &item.kind {
                    ItemKind::Fn(f) => contract_of(f, item, source),
                    _ => line_of(&source.text, item.span).to_owned(),
                };
                (module, Some(shown), item.docs.clone())
            }
        };
        let path = self.world.modules[module].path.join("::");
        let place = if path.is_empty() { "the crate's root".to_owned() } else { format!("`{path}`") };
        Some(match shown {
            None => format!("module {place}"),
            Some(shown) => {
                let mut out = format!("{}\n\nin {place}", code("rattle", &shown));
                if !docs.is_empty() {
                    out.push_str(&format!("\n\n{}", docs.join("\n")));
                }
                out
            }
        })
    }

    pub fn completion(&self) -> Vec<Value> {
        if self.is_contract() { self.contract_completion() } else { self.rattle_completion() }.unwrap_or_default()
    }

    fn rattle_completion(&self) -> Option<Vec<Value>> {
        let source = self.source()?;
        let Source { text, tokens, .. } = &self.world.sources[source];
        let module = self.world.module_at(source, self.at)?;
        // The tokens before the name being typed, which may be empty.
        let typed = |t: &crate::syntax::Token| t.kind == TokenKind::Ident && t.span.end == self.at;
        let mut end = tokens.partition_point(|t| t.span.end <= self.at);
        if end > 0 && typed(&tokens[end - 1]) {
            end -= 1;
        }
        let word = |i: usize| tokens[i].span.text(text);
        if end > 0 && word(end - 1) == "." {
            return None;
        }
        let mut path: Vec<&str> = vec![];
        while end >= 2 && word(end - 1) == "::" && tokens[end - 2].kind == TokenKind::Ident {
            path.insert(0, word(end - 2));
            end -= 2;
        }
        let mut out: Vec<Value> = vec![];
        if path.is_empty() {
            let mut locals = self.world.locals(source, self.at);
            locals.reverse();
            let mut seen: Vec<String> = vec![];
            for local in locals.into_iter().filter(|l| l.span.end != self.at) {
                if !seen.contains(&local.text) {
                    out.push(entry(&local.text, completion::VARIABLE, line_of(text, local.span)));
                    seen.push(local.text);
                }
            }
        }
        for (name, definition) in self.world.members(module, &path) {
            out.push(match definition {
                Definition::Module(m) => {
                    entry(&name, completion::MODULE, &format!("module {}", self.world.modules[m].path.join("::")))
                }
                Definition::Item(m, i) => {
                    let item = self.world.item(m, i);
                    let source = &self.world.sources[self.world.modules[m].source];
                    match &item.kind {
                        ItemKind::Fn(f) => {
                            let mut e = entry(&name, completion::FUNCTION, f.signature.text(&source.text));
                            let docs = code("rattle", &contract_of(f, item, source));
                            e["documentation"] = json!({ "kind": "markdown", "value": docs });
                            e
                        }
                        ItemKind::Const { .. } => entry(&name, completion::CONSTANT, line_of(&source.text, item.span)),
                        _ => entry(&name, completion::TYPE, line_of(&source.text, item.span)),
                    }
                }
            });
        }
        if path.is_empty() {
            out.extend(RATTLE_KEYWORDS.iter().map(|k| entry(k, completion::KEYWORD, "keyword")));
            out.extend(RATTLE_TYPES.iter().map(|t| entry(t, completion::TYPE, "type")));
        }
        Some(out)
    }

    fn contract_completion(&self) -> Option<Vec<Value>> {
        let text = self.files.text(self.path)?;
        let outline = Outline::read(&text);
        let end = outline.words.partition_point(|w| w.span.start < self.at);
        let typing = end > 0 && outline.words[end - 1].span.end == self.at && {
            outline.words[end - 1].text.starts_with(|c: char| c.is_alphanumeric() || c == '_')
        };
        let before = &outline.words[..end - usize::from(typing)];
        let last = before.last().map_or("", |w| w.text.as_str());
        let depth = before.iter().fold(0usize, |depth, w| match w.text.as_str() {
            "{" => depth + 1,
            "}" => depth.saturating_sub(1),
            _ => depth,
        });
        let keywords =
            |list: &[&str]| -> Vec<Value> { list.iter().map(|k| entry(k, completion::KEYWORD, "keyword")).collect() };
        let declared = |kinds: &[DeclKind]| -> Vec<Value> {
            let kind = |k: DeclKind| match k {
                DeclKind::Storage => completion::FIELD,
                DeclKind::Event => completion::EVENT,
                _ => completion::FUNCTION,
            };
            let listed = outline.decls.iter().filter(|d| kinds.contains(&d.kind));
            listed.map(|d| entry(&d.name.text, kind(d.kind), d.signature.text(&text))).collect()
        };
        if depth == 0 {
            if last == "item" {
                // The functions a contract may call: those the project's root module can name.
                let root = self.world.crates.first()?.root_module?;
                let members = self.world.members(root, &["crate"]);
                let functions = members.into_iter().filter_map(|(name, d)| {
                    let (f, _, source) = self.world.function(d)?;
                    Some(entry(&name, completion::FUNCTION, f.signature.text(&source.text)))
                });
                return Some(functions.collect());
            }
            let types = AbiType::PLAN.iter().map(|t| entry(&t.abi_name(), completion::TYPE, "type"));
            return Some(keywords(&DECLARATIONS).into_iter().chain(types).collect());
        }
        Some(match last {
            "emit" => declared(&[DeclKind::Event]),
            "." => declared(&[DeclKind::Extern]),
            _ => {
                let locals = outline.locals(self.at).into_iter().rev().filter(|l| l.span.end != self.at);
                let mut out: Vec<Value> =
                    locals.map(|l| entry(&l.text, completion::VARIABLE, line_of(&text, l.span))).collect();
                out.extend(declared(&[DeclKind::Item, DeclKind::Storage]));
                out.extend(keywords(&STATEMENTS));
                out.extend(keywords(&VALUES));
                out
            }
        })
    }

    /// The file's `DocumentSymbol` tree.
    pub fn symbols(&self) -> Option<Vec<Value>> {
        if self.is_contract() {
            let text = self.files.text(self.path)?;
            let index = LineIndex::new(&text);
            let show = |d: &declare::OutlineDecl| {
                let kind = match d.kind {
                    DeclKind::Item | DeclKind::Extern => symbol::FUNCTION,
                    DeclKind::Storage => symbol::FIELD,
                    DeclKind::Event => symbol::EVENT,
                    DeclKind::Endpoint => symbol::METHOD,
                    DeclKind::Constructor => symbol::CONSTRUCTOR,
                };
                symbol_of(&index, &d.name, d.span, kind, vec![])
            };
            return Some(Outline::read(&text).decls.iter().map(show).collect());
        }
        let text = self.files.text(self.path)?;
        let index = LineIndex::new(&text);
        Some(item_symbols(&index, &crate::syntax::parse(&text)))
    }
}

fn item_symbols(index: &LineIndex, items: &[Item]) -> Vec<Value> {
    let show = |item: &Item| {
        let (kind, children) = match &item.kind {
            ItemKind::Fn(_) => (symbol::FUNCTION, vec![]),
            ItemKind::Mod { items, .. } => (symbol::MODULE, item_symbols(index, items.as_deref().unwrap_or(&[]))),
            ItemKind::Const { .. } => (symbol::CONSTANT, vec![]),
            ItemKind::Other { .. } => (symbol::STRUCT, vec![]),
            ItemKind::Use { .. } => return None,
        };
        item_name(item).map(|name| symbol_of(index, name, item.span, kind, children))
    };
    items.iter().filter_map(show).collect()
}

fn symbol_of(index: &LineIndex, name: &Name, span: Span, kind: u8, children: Vec<Value>) -> Value {
    json!({
        "name": name.text,
        "kind": kind,
        "range": range(index, span),
        "selectionRange": range(index, name.span),
        "children": children,
    })
}

pub fn entry(label: &str, kind: u8, detail: &str) -> Value {
    json!({ "label": label, "kind": kind, "detail": detail })
}

pub fn code(language: &str, text: &str) -> String {
    format!("```{language}\n{text}\n```")
}

/// The whole line that `span` starts on, trimmed.
fn line_of(text: &str, span: Span) -> &str {
    let start = text[..span.start].rfind('\n').map_or(0, |i| i + 1);
    text[start..].split('\n').next().unwrap_or("").trim()
}

/// A function as its caller sees it: its signature, preconditions and postconditions.
fn contract_of(f: &FnItem, item: &Item, source: &Source) -> String {
    let mut out = String::new();
    if item.public {
        out.push_str("pub ");
    }
    out.push_str(f.signature.text(&source.text));
    for clause in &f.clauses {
        let keyword = match clause.kind {
            ClauseKind::Requires => "requires",
            ClauseKind::Ensures => "ensures",
        };
        out.push_str(&format!("\n    {keyword} {{ {} }}", clause.proposition.text(&source.text)));
    }
    out
}
