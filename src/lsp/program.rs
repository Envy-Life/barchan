//! What an editor asks about one `.barchan` program: definitions, uses, hover, completion and symbols.
//!
//! `lang::analysis` says what each name means. Only completion reads names by itself, since the name it completes
//! does not exist yet.

use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use super::files::{Files, range};
use super::queries::{code, completion, entry, symbol};
use crate::lang::analysis::{Analysis, analyze};
use crate::lang::ast::{self, Block, Decl, Name, StmtKind};
use crate::lang::load::resolve;
use crate::lang::source::Span;
use crate::lang::syntax::{self, Cursor};
use crate::syntax::{self as text, LineIndex};

/// The longest chain of bases that completion follows. The checker has its own limit.
const MAX_BASES: usize = 128;
/// The name of the local that asks the checker for the type of an expression. No program should use it.
const PROBE: &str = "barchan_completion_probe";

const NAMESPACES: [(&str, &[&str]); 4] = [
    ("msg", &["value", "data", "sig"]),
    ("tx", &["origin", "gasprice"]),
    ("block", &["number", "timestamp", "chainid", "basefee", "blobbasefee", "prevrandao", "gaslimit", "coinbase"]),
    ("abi", &["encode", "encodePacked", "encodeWithSelector", "encodeCall", "decode"]),
];
const BUILTINS: [&str; 7] = ["gasleft", "blockhash", "blobhash", "keccak256", "sha256", "ripemd160", "ecrecover"];
const ADDRESS_MEMBERS: [&str; 6] = ["balance", "code", "codehash", "call", "staticcall", "delegatecall"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Const,
    Struct,
    Enum,
    Error,
    Fn,
    Item,
    Library,
    Contract,
    Storage,
    Event,
    Field,
    Variant,
    Local,
}

impl Kind {
    /// LSP's `CompletionItemKind`.
    fn completion(self) -> u8 {
        match self {
            Kind::Const | Kind::Variant => completion::CONSTANT,
            Kind::Struct | Kind::Enum | Kind::Contract => completion::TYPE,
            Kind::Error | Kind::Event => completion::EVENT,
            Kind::Fn | Kind::Item => completion::FUNCTION,
            Kind::Library => completion::MODULE,
            Kind::Storage | Kind::Field => completion::FIELD,
            Kind::Local => completion::VARIABLE,
        }
    }

    /// LSP's `SymbolKind`.
    fn symbol(self) -> u8 {
        match self {
            Kind::Const | Kind::Variant => symbol::CONSTANT,
            Kind::Struct | Kind::Enum => symbol::STRUCT,
            Kind::Error | Kind::Event => symbol::EVENT,
            Kind::Fn | Kind::Item => symbol::FUNCTION,
            Kind::Library => symbol::MODULE,
            Kind::Contract => symbol::CLASS,
            Kind::Storage | Kind::Field | Kind::Local => symbol::FIELD,
        }
    }
}

/// A declared name.
struct Symbol<'a> {
    name: &'a Name,
    kind: Kind,
    /// The whole declaration.
    span: Span,
    /// The index of the library, contract, struct or enum that declares it.
    owner: Option<usize>,
    /// Where a local is visible.
    scope: Option<Span>,
    /// Private to its owner.
    private: bool,
    /// A function that a call from outside reaches.
    entry: bool,
    bases: &'a [Name],
}

/// Collects a file's declared names, each owner before its members.
#[derive(Default)]
struct Symbols<'a> {
    list: Vec<Symbol<'a>>,
}

impl<'a> Symbols<'a> {
    fn read(file: &'a ast::File) -> Vec<Symbol<'a>> {
        let mut out = Symbols::default();
        file.decls.iter().for_each(|decl| out.decl(decl));
        out.list
    }

    fn add(&mut self, name: &'a Name, kind: Kind, span: Span, owner: Option<usize>) {
        let symbol = Symbol { name, kind, span, owner, scope: None, private: false, entry: false, bases: &[] };
        self.list.push(symbol);
    }

    /// Adds a name that others belong to, and returns its index.
    fn add_owner(&mut self, name: &'a Name, kind: Kind, span: Span, owner: Option<usize>) -> usize {
        self.add(name, kind, span, owner);
        self.list.len() - 1
    }

    fn decl(&mut self, decl: &'a Decl) {
        match decl {
            Decl::Const(c) => self.add(&c.name, Kind::Const, c.span, None),
            Decl::Struct(s) => self.structure(s, None),
            Decl::Enum(e) => self.enumeration(e, None),
            Decl::Fn(f) => self.function(f, None),
            Decl::Item(i) => self.add(&i.name, Kind::Item, i.span, None),
            Decl::Error(e) => self.add(&e.name, Kind::Error, e.span, None),
            Decl::Library(l) => {
                let owner = Some(self.add_owner(&l.name, Kind::Library, l.span, None));
                self.shared(owner, &l.consts, &l.structs, &l.enums, &l.errors, &l.functions);
            }
            Decl::Contract(c) => {
                let own = self.add_owner(&c.name, Kind::Contract, c.span, None);
                self.list[own].bases = &c.bases;
                let owner = Some(own);
                self.shared(owner, &c.consts, &c.structs, &c.enums, &c.errors, &c.functions);
                for s in &c.storage {
                    let field = self.add_owner(&s.name, Kind::Storage, s.span, owner);
                    self.list[field].private = s.private;
                    self.list[field].entry = s.getter.is_some();
                }
                c.events.iter().for_each(|e| self.add(&e.name, Kind::Event, e.span, owner));
                if let Some(constructor) = &c.constructor {
                    self.code(&constructor.params, Some(&constructor.body), constructor.span);
                }
            }
        }
    }

    fn shared(
        &mut self,
        owner: Option<usize>,
        consts: &'a [ast::Const],
        structs: &'a [ast::Struct],
        enums: &'a [ast::Enum],
        errors: &'a [ast::Error],
        functions: &'a [ast::Function],
    ) {
        consts.iter().for_each(|c| self.add(&c.name, Kind::Const, c.span, owner));
        structs.iter().for_each(|s| self.structure(s, owner));
        enums.iter().for_each(|e| self.enumeration(e, owner));
        errors.iter().for_each(|e| self.add(&e.name, Kind::Error, e.span, owner));
        functions.iter().for_each(|f| self.function(f, owner));
    }

    fn structure(&mut self, s: &'a ast::Struct, owner: Option<usize>) {
        let own = self.add_owner(&s.name, Kind::Struct, s.span, owner);
        s.fields.iter().for_each(|(name, ty)| self.add(name, Kind::Field, name.span.to(ty.span), Some(own)));
    }

    fn enumeration(&mut self, e: &'a ast::Enum, owner: Option<usize>) {
        let own = self.add_owner(&e.name, Kind::Enum, e.span, owner);
        e.variants.iter().for_each(|name| self.add(name, Kind::Variant, name.span, Some(own)));
    }

    fn function(&mut self, f: &'a ast::Function, owner: Option<usize>) {
        let own = self.add_owner(&f.name, Kind::Fn, f.span, owner);
        self.list[own].private = matches!(f.visibility, Some((ast::Visibility::Private, _)));
        self.list[own].entry = f.is_entry();
        self.code(&f.params, f.body.as_ref(), f.span);
    }

    fn local(&mut self, name: &'a Name, scope: Span) {
        let own = self.add_owner(name, Kind::Local, name.span, None);
        self.list[own].scope = Some(scope);
    }

    fn code(&mut self, params: &'a [ast::Param], body: Option<&'a Block>, span: Span) {
        params.iter().for_each(|p| self.local(&p.name, span));
        body.into_iter().for_each(|b| self.block(b));
    }

    fn block(&mut self, block: &'a Block) {
        for stmt in &block.stmts {
            // A `let` is visible after its own statement.
            let rest = Span { start: stmt.span.end, ..block.span };
            match &stmt.kind {
                StmtKind::Let { binding, .. } => self.local(&binding.name, rest),
                StmtKind::LetTuple { bindings, .. } => {
                    bindings.iter().flatten().for_each(|b| self.local(&b.name, rest));
                }
                StmtKind::If { then_block, else_block, .. } => {
                    self.block(then_block);
                    else_block.iter().for_each(|b| self.block(b));
                }
                StmtKind::While { body, .. } => self.block(body),
                StmtKind::ForRange { name, body, .. } | StmtKind::ForEach { name, body, .. } => {
                    self.local(name, body.span);
                    self.block(body);
                }
                StmtKind::Try(t) => {
                    let results = t.results.iter().flat_map(|(names, _)| names).flatten();
                    results.for_each(|name| self.local(name, t.body.span));
                    self.block(&t.body);
                    for catch in &t.catches {
                        catch.name.iter().for_each(|name| self.local(name, catch.body.span));
                        self.block(&catch.body);
                    }
                }
                _ => {}
            }
        }
    }
}

/// A question about one position in a program: the byte offset in one of its files.
pub struct ProgramQuery<'q> {
    pub analysis: &'q Analysis,
    pub files: &'q Files,
    pub file: usize,
    pub at: usize,
}

fn editor_span(span: Span) -> text::Span {
    text::Span::new(span.start as usize, span.end as usize)
}

/// The LSP range of a span of the program.
pub fn range_of(analysis: &Analysis, span: Span) -> Value {
    range(&LineIndex::new(&analysis.loaded.sources.file(span).text), editor_span(span))
}

pub fn location_of(analysis: &Analysis, files: &Files, span: Span) -> Value {
    json!({ "uri": files.uri(&analysis.paths[span.file as usize]), "range": range_of(analysis, span) })
}

impl<'q> ProgramQuery<'q> {
    fn text(&self) -> &'q str {
        &self.analysis.loaded.sources.files[self.file].text
    }

    fn symbols_of(&self, file: usize) -> Vec<Symbol<'q>> {
        Symbols::read(&self.analysis.loaded.files[file])
    }

    /// The word that the cursor touches.
    fn word(&self) -> Option<Span> {
        let text = self.text();
        let is_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
        let start = text[..self.at].trim_end_matches(is_word).len();
        let end = text.len() - text[self.at..].trim_start_matches(is_word).len();
        (start < end).then_some(Span { file: self.file as u32, start: start as u32, end: end as u32 })
    }

    /// The word under the cursor, and the name that declares what it means.
    pub fn declared(&self) -> Option<(Span, Span)> {
        let word = self.word()?;
        let own = || self.symbols_of(self.file).iter().any(|s| s.name.span == word).then_some(word);
        Some((word, self.analysis.uses.get(&word).copied().or_else(own)?))
    }

    /// The item that the cursor is on: its name, the file that declares it, and whether this is the declaration.
    pub fn item(&self) -> Option<(&'q str, &'q Path, bool)> {
        let (word, declared) = self.declared()?;
        let symbols = self.symbols_of(declared.file as usize);
        let item = symbols.iter().find(|s| s.name.span == declared && s.kind == Kind::Item)?;
        Some((&item.name.text, &self.analysis.paths[declared.file as usize], word == declared))
    }

    /// The `Location` of the declaration, or of the file that an import's path names.
    pub fn definition(&self) -> Option<Value> {
        let imports =
            self.analysis.loaded.files[self.file].imports.iter().zip(&self.analysis.loaded.imports[self.file]);
        for (import, target) in imports {
            if editor_span(import.path_span).touches(self.at) {
                let start = Span { file: *target as u32, start: 0, end: 0 };
                return Some(location_of(self.analysis, self.files, start));
            }
        }
        self.declared().map(|(_, declared)| location_of(self.analysis, self.files, declared))
    }

    /// The declaration's text, documentation and file. `proved` describes the function that an item names.
    pub fn hover(&self, proved: Option<String>) -> Option<Value> {
        let (word, declared) = self.declared()?;
        let file = declared.file as usize;
        let symbols = self.symbols_of(file);
        let symbol = symbols.iter().find(|s| s.name.span == declared)?;
        let mut out = code("barchan", &self.header(symbol));
        let docs = docs_above(&self.analysis.loaded.sources.files[file].text, symbol.span.start as usize);
        if !docs.is_empty() {
            out.push_str(&format!("\n\n{}", docs.join("\n")));
        }
        if symbol.kind != Kind::Local {
            out.push_str(&format!("\n\nin `{}`", self.analysis.loaded.sources.files[file].path));
        }
        out.extend(proved.map(|p| format!("\n\n{p}")));
        Some(json!({
            "contents": { "kind": "markdown", "value": out },
            "range": range_of(self.analysis, word),
        }))
    }

    /// A declaration without its code, on one line. A local shows its type.
    fn header(&self, symbol: &Symbol) -> String {
        if symbol.kind == Kind::Local {
            let ty = self.analysis.locals.get(&symbol.name.span);
            return ty.map_or_else(|| symbol.name.text.clone(), |ty| format!("{}: {}", symbol.name.text, ty.shown));
        }
        let text = self.analysis.loaded.sources.text(symbol.span);
        let end = match symbol.kind {
            Kind::Fn | Kind::Library | Kind::Contract => text.find('{'),
            _ => None,
        };
        text[..end.unwrap_or(text.len())].split_whitespace().collect::<Vec<_>>().join(" ")
    }

    pub fn symbols(&self) -> Vec<Value> {
        let index = LineIndex::new(self.text());
        let symbols = self.symbols_of(self.file);
        let show = |i: usize, children: Vec<Value>| {
            let symbol = &symbols[i];
            json!({
                "name": symbol.name.text,
                "kind": symbol.kind.symbol(),
                "range": range(&index, editor_span(symbol.span)),
                "selectionRange": range(&index, editor_span(symbol.name.span)),
                "children": children,
            })
        };
        // No declaration nests deeper than a struct in a library or contract, whose fields are the last level.
        let children = |owner: Option<usize>| -> Vec<usize> {
            let own = |i: &usize| symbols[*i].owner == owner && symbols[*i].kind != Kind::Local;
            (0..symbols.len()).filter(own).collect()
        };
        let leaf = |i: usize| show(i, children(Some(i)).into_iter().map(|c| show(c, vec![])).collect());
        let member = |i: usize| show(i, children(Some(i)).into_iter().map(leaf).collect());
        children(None).into_iter().map(member).collect()
    }

    pub fn completion(&self) -> Vec<Value> {
        let found = match syntax::cursor(self.text(), self.at) {
            Some(Cursor::Import { path }) => self.importable(&path),
            Some(Cursor::Member { base, starts }) => self.members(&self.text()[base], &starts),
            Some(Cursor::Name { after }) => Some(self.names(after.as_deref())),
            None => None,
        };
        let mut seen = HashSet::new();
        let mut found = found.unwrap_or_default();
        // The nearest declaration comes first, and an overload is listed once.
        found.retain(|entry| seen.insert(entry["label"].to_string()));
        found
    }

    fn entry(&self, symbol: &Symbol) -> Value {
        entry(&symbol.name.text, symbol.kind.completion(), &self.header(symbol))
    }

    /// What the file at `path` lets others import. The import may be unfinished, so the program may not have the file.
    fn importable(&self, path: &str) -> Option<Vec<Value>> {
        let importer = &self.analysis.loaded.sources.files[self.file].path;
        let directory = self.analysis.paths[0].parent()?;
        let target = directory.join(resolve(importer, path)).canonicalize().ok()?;
        let text = self.files.text(&target)?;
        let (parsed, ..) = syntax::recover(0, &text);
        let symbols = Symbols::read(&parsed);
        let shared = symbols.iter().filter(|s| s.owner.is_none() && s.kind != Kind::Local && !s.private);
        Some(shared.map(|s| entry(&s.name.text, s.kind.completion(), path)).collect())
    }

    /// The names that mean something at the cursor. `after` is the word before it.
    fn names(&self, after: Option<&str>) -> Vec<Value> {
        let at = self.at as u32;
        let own = self.symbols_of(self.file);
        let within = |span: Span| span.start <= at && at <= span.end;
        let wanted: &[Kind] = match after {
            Some("emit") => &[Kind::Event],
            Some("revert") => &[Kind::Error, Kind::Library, Kind::Contract],
            Some("new" | "is") => &[Kind::Contract],
            // The author is about to name something new.
            Some("let" | "fn" | "mut" | "struct" | "enum" | "library" | "contract" | "interface" | "event") => {
                return vec![];
            }
            _ => &[],
        };
        let fits = |symbol: &Symbol| wanted.is_empty() || wanted.contains(&symbol.kind);
        let mut out = vec![];
        let locals = own.iter().rev().filter(|s| s.scope.is_some_and(within) && s.name.span.end != at);
        out.extend(locals.filter(|s| fits(s)).map(|s| self.entry(s)));
        let owner = own.iter().position(|s| matches!(s.kind, Kind::Library | Kind::Contract) && within(s.span));
        if let Some(owner) = owner {
            self.each_member(self.file, owner, &mut |symbol, inherited| {
                if fits(symbol) && !(inherited && symbol.private) {
                    out.push(self.entry(symbol));
                }
            });
        }
        out.extend(own.iter().filter(|s| s.owner.is_none() && s.kind != Kind::Local && fits(s)).map(|s| self.entry(s)));
        for name in self.analysis.loaded.files[self.file].imports.iter().flat_map(|i| &i.names) {
            let Some(declared) = self.analysis.uses.get(&name.name.span) else { continue };
            let symbols = self.symbols_of(declared.file as usize);
            if let Some(symbol) = symbols.iter().find(|s| s.name.span == *declared && fits(s)) {
                let local = name.alias.as_ref().unwrap_or(&name.name);
                out.push(entry(&local.text, symbol.kind.completion(), &self.header(symbol)));
            }
        }
        if wanted.is_empty() {
            out.extend(NAMESPACES.iter().map(|(name, _)| entry(name, completion::MODULE, "built in")));
            out.extend(BUILTINS.iter().map(|name| entry(name, completion::FUNCTION, "built in")));
            let kind = |is_type| if is_type { (completion::TYPE, "type") } else { (completion::KEYWORD, "keyword") };
            out.extend(syntax::words().map(|(word, is_type)| entry(word, kind(is_type).0, kind(is_type).1)));
        }
        out
    }

    /// Visits what library or contract `owner` of `file` declares, and then what it inherits, nearest first.
    fn each_member(&self, file: usize, owner: usize, visit: &mut dyn FnMut(&Symbol, bool)) {
        let mut queue = vec![(file, owner)];
        let mut next = 0;
        while let Some(&(file, owner)) = queue.get(next).filter(|_| next < MAX_BASES) {
            let symbols = self.symbols_of(file);
            symbols.iter().filter(|s| s.owner == Some(owner)).for_each(|s| visit(s, next > 0));
            // The last base is the most derived.
            for declared in symbols[owner].bases.iter().rev().filter_map(|b| self.analysis.uses.get(&b.span)) {
                let file = declared.file as usize;
                let base = self.symbols_of(file).iter().position(|s| s.name.span == *declared);
                queue.extend(base.map(|b| (file, b)).filter(|b| !queue.contains(b)));
            }
            next += 1;
        }
    }

    /// The members of the expression `base`, which stands in a statement that starts at one of `starts`.
    fn members(&self, base: &str, starts: &[usize]) -> Option<Vec<Value>> {
        let words = |list: &[&str], kind| list.iter().map(|m| entry(m, kind, "built in")).collect::<Vec<_>>();
        match base {
            "super" => {
                let own = self.symbols_of(self.file);
                let within = |s: &Symbol| s.span.start as usize <= self.at && self.at <= s.span.end as usize;
                let owner = own.iter().position(|s| s.kind == Kind::Contract && within(s))?;
                let mut out = vec![];
                self.each_member(self.file, owner, &mut |symbol, inherited| {
                    if inherited && symbol.kind == Kind::Fn && !symbol.private {
                        out.push(self.entry(symbol));
                    }
                });
                return Some(out);
            }
            "bytes" | "string" => return Some(words(&["concat"], completion::FUNCTION)),
            _ if base.starts_with("uint") || base.starts_with("int") => {
                let digits = base.trim_start_matches(|c: char| c.is_ascii_alphabetic());
                if digits.parse::<u16>().is_ok() {
                    return Some(words(&["max", "min"], completion::CONSTANT));
                }
            }
            _ => {}
        }
        let names: Option<Vec<&str>> = base
            .split('.')
            .map(|part| Some(part.trim()).filter(|p| p.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')))
            .collect();
        if let Some(names) = names {
            if let Some((file, owner)) = self.namespace(&names) {
                return Some(self.static_members(file, owner));
            }
            let builtin = NAMESPACES.iter().find(|(name, _)| names == [*name]);
            if let Some((_, members)) = builtin.filter(|_| !self.visible(names[0])) {
                return Some(words(members, completion::FIELD));
            }
        }
        let text = self.text();
        starts.iter().find_map(|start| self.value_members(base, *start, &text[*start..])).or_else(|| {
            // An open brace may leave no sense in what follows. Close every block instead.
            starts.iter().find_map(|start| {
                let open = syntax::open_braces(&text[..*start]).try_into().unwrap_or(0);
                self.value_members(base, *start, &"}".repeat(open))
            })
        })
    }

    /// Whether the program gives the name a meaning at the cursor.
    fn visible(&self, name: &str) -> bool {
        self.names(None).iter().any(|e| e["label"] == name && e["detail"] != "built in")
    }

    /// The library, contract or enum that a path of names means at the cursor, by its file and index there.
    fn namespace(&self, names: &[&str]) -> Option<(usize, usize)> {
        let (first, rest) = names.split_first()?;
        let own = self.symbols_of(self.file);
        let within = |span: Span| span.start as usize <= self.at && self.at <= span.end as usize;
        if own.iter().any(|s| s.scope.is_some_and(within) && s.name.text == *first) {
            return None;
        }
        let is_namespace = |s: &Symbol| matches!(s.kind, Kind::Library | Kind::Contract | Kind::Enum);
        let find = |file: usize, declared: Span| {
            self.symbols_of(file).iter().position(|s| s.name.span == declared && is_namespace(s)).map(|i| (file, i))
        };
        let member = |(file, owner): (usize, usize), name: &str| {
            let mut found = None;
            self.each_member(file, owner, &mut |symbol, _| {
                if symbol.name.text == name && is_namespace(symbol) {
                    found.get_or_insert(symbol.name.span);
                }
            });
            found.and_then(|declared| find(declared.file as usize, declared))
        };
        let around = own.iter().position(|s| matches!(s.kind, Kind::Library | Kind::Contract) && within(s.span));
        let imports = || {
            let mut names = self.analysis.loaded.files[self.file].imports.iter().flat_map(|i| &i.names);
            let name = names.find(|n| n.alias.as_ref().unwrap_or(&n.name).text == *first)?;
            let declared = self.analysis.uses.get(&name.name.span)?;
            find(declared.file as usize, *declared)
        };
        let start = around
            .and_then(|owner| member((self.file, owner), first))
            .or_else(|| {
                let top = own.iter().position(|s| s.owner.is_none() && s.name.text == *first && is_namespace(s));
                top.map(|i| (self.file, i))
            })
            .or_else(imports)?;
        rest.iter().try_fold(start, |at, name| member(at, name))
    }

    /// What `Name.` can be followed by, for a library, contract or enum.
    fn static_members(&self, file: usize, owner: usize) -> Vec<Value> {
        let own = self.symbols_of(self.file);
        let inside = file == self.file && editor_span(own[owner].span).touches(self.at);
        let mut out = vec![];
        self.each_member(file, owner, &mut |symbol, inherited| {
            if symbol.kind != Kind::Storage && (!symbol.private || inside && !inherited) {
                out.push(self.entry(symbol));
            }
        });
        out
    }

    /// The members of a value. The checker tells its type: a copy of the program binds it to a local, in a statement
    /// of its own at `start`, with `rest` after it.
    fn value_members(&self, base: &str, start: usize, rest: &str) -> Option<Vec<Value>> {
        let text = format!("{}let {PROBE} = {base}; {rest}", &self.text()[..start]);
        let sources = &self.analysis.loaded.sources.files;
        let mut open: BTreeMap<PathBuf, String> =
            self.analysis.paths.iter().cloned().zip(sources.iter().map(|f| f.text.clone())).collect();
        open.insert(self.analysis.paths[self.file].clone(), text);
        let asked = analyze(&self.analysis.paths[0], &open, false).ok()?;
        let name = Span {
            file: self.file as u32,
            start: (start + "let ".len()) as u32,
            end: (start + "let ".len() + PROBE.len()) as u32,
        };
        let ty = asked.locals.get(&name)?.clone();
        let words = |list: &[&str]| Some(list.iter().map(|m| entry(m, completion::FIELD, "built in")).collect());
        let Some(declared) = ty.declared else {
            let is_storage = || {
                let root = base.split(['.', '[']).next().unwrap_or(base).trim();
                self.names(None).iter().any(|e| e["label"] == root && e["kind"] == completion::FIELD)
            };
            return match ty.shown.as_str() {
                "address" => words(&ADDRESS_MEMBERS),
                "bytes" | "string" => words(&["length"]),
                list if list.starts_with('[') && !list.contains(';') && is_storage() => {
                    words(&["length", "push", "pop"])
                }
                list if list.starts_with('[') => words(&["length"]),
                _ => None,
            };
        };
        let query = ProgramQuery { analysis: &asked, files: self.files, file: declared.file as usize, at: 0 };
        let symbols = query.symbols_of(query.file);
        let owner = symbols.iter().position(|s| s.name.span == declared)?;
        let mut out = vec![];
        query.each_member(query.file, owner, &mut |symbol, _| {
            if symbol.kind == Kind::Field || symbol.entry {
                out.push(query.entry(symbol));
            }
        });
        Some(out)
    }
}

/// The `///` lines right above the line that `at` is on.
fn docs_above(text: &str, at: usize) -> Vec<&str> {
    let line = text[..at].rfind('\n').map_or(0, |i| i + 1);
    let mut docs: Vec<&str> =
        text[..line].lines().rev().map_while(|l| l.trim().strip_prefix("///")).map(str::trim).collect();
    docs.reverse();
    docs
}

/// Every place in the programs that means what the cursor means, the declaration included.
pub fn references(all: &[Analysis], files: &Files, query: &ProgramQuery) -> Vec<Value> {
    let Some((_, declared)) = query.declared() else { return vec![] };
    let at: &Path = &query.analysis.paths[declared.file as usize];
    let mut found: BTreeMap<(PathBuf, u32), Value> = BTreeMap::new();
    for analysis in all {
        let Some(file) = analysis.paths.iter().position(|p| p == at) else { continue };
        let declared = Span { file: file as u32, ..declared };
        let uses = analysis.uses.iter().filter(|(_, d)| **d == declared).map(|(used, _)| *used);
        for used in uses.chain([declared]) {
            let path = analysis.paths[used.file as usize].clone();
            found.entry((path, used.start)).or_insert_with(|| location_of(analysis, files, used));
        }
    }
    found.into_values().collect()
}
