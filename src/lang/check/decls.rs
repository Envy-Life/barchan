//! Every declaration of a program, and what each name means in each place.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::lang::ast::{self, ContractKind, Decl, FieldKind, Name, Visibility};
use crate::lang::load::Loaded;
use crate::lang::source::{Diag, Span};

/// A declaration, by its index in the matching table of `Decls`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Sym {
    Const(usize),
    Struct(usize),
    Enum(usize),
    Fn(usize),
    /// An index into `Decls::items`, where equal declarations in several files share one entry.
    Item(usize),
    Library(usize),
    Contract(usize),
    /// A storage field or an immutable, by its `ast::FieldKind`.
    Storage(usize),
    Event(usize),
    Error(usize),
}

/// What encloses a declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Owner {
    File,
    Library(usize),
    Contract(usize),
}

/// Where a declaration stands. It decides which names the declaration can use.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Home {
    pub file: usize,
    pub owner: Owner,
}

/// A declaration and its place.
#[derive(Debug)]
pub struct At<'a, T> {
    pub ast: &'a T,
    pub home: Home,
}

// Deriving these would demand them of `T` too.
impl<T> Clone for At<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for At<'_, T> {}

/// Names in source order, for deterministic errors, and by text.
#[derive(Debug, Default)]
pub struct Members<'a> {
    pub list: Vec<(&'a Name, Sym)>,
    /// A name of several functions means the first one that is not private, or else the first.
    pub by_name: HashMap<&'a str, Sym>,
    /// All functions of each name, in source order. A public field's getter is one, but the name means the field.
    pub functions: HashMap<&'a str, Vec<usize>>,
}

impl Members<'_> {
    /// All functions, in source order.
    pub fn all_functions(&self, decls: &Decls) -> Vec<usize> {
        let mut all: Vec<usize> = self.functions.values().flatten().copied().collect();
        all.sort_by_key(|f| decls.fns[*f].ast.name.span.start);
        all
    }
}

/// What an editor asks about the names in the source. The checker fills this in as it goes and never reads it.
#[derive(Debug, Default)]
pub struct Names {
    /// The declared name that each used name means.
    pub uses: RefCell<HashMap<Span, Span>>,
    /// The used names that mean nothing.
    pub unknown: RefCell<HashSet<Span>>,
    /// The type of each local, by its declared name.
    pub locals: RefCell<HashMap<Span, LocalType>>,
}

/// A local's type as the source spells it, and the name of the struct, enum or contract that it is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalType {
    pub shown: String,
    pub declared: Option<Span>,
}

/// `overload` says that both declarations are functions of the same parameter types.
pub fn duplicate(name: &Name, other: Span, overload: bool) -> Diag {
    let why = if overload { " with these parameter types" } else { "" };
    Diag::new(name.span, format!("`{}` is already declared{why}", name.text)).note(other, "the other declaration")
}

#[derive(Debug, Default)]
pub struct Decls<'a> {
    pub consts: Vec<At<'a, ast::Const>>,
    pub structs: Vec<At<'a, ast::Struct>>,
    pub enums: Vec<At<'a, ast::Enum>>,
    /// The getters of public fields are among them.
    pub fns: Vec<At<'a, ast::Function>>,
    /// The field that each getter reads, by the getter's index in `fns`.
    pub getters: HashMap<usize, usize>,
    pub items: Vec<At<'a, ast::Item>>,
    pub libraries: Vec<At<'a, ast::Library>>,
    pub contracts: Vec<At<'a, ast::Contract>>,
    pub storage: Vec<At<'a, ast::Storage>>,
    pub events: Vec<At<'a, ast::Event>>,
    pub errors: Vec<At<'a, ast::Error>>,
    /// The members each library declares.
    pub library_members: Vec<Members<'a>>,
    /// The members each contract declares itself, without the inherited ones.
    pub contract_members: Vec<Members<'a>>,
    /// What each name means in each file, and where the file says so: the declaration or the import.
    files: Vec<HashMap<&'a str, (Sym, Span)>>,
    /// All functions of each name in each file, the imported ones first, and where the file says so.
    pub file_functions: Vec<HashMap<&'a str, Vec<(usize, Span)>>>,
    /// The entry of `items` for each name.
    item_ids: HashMap<&'a str, usize>,
    /// Each file's path, for messages.
    paths: Vec<&'a str>,
    pub names: Rc<Names>,
}

impl<'a> Decls<'a> {
    pub fn collect(loaded: &'a Loaded, names: Rc<Names>) -> Result<Self, Diag> {
        let paths = loaded.sources.files.iter().map(|f| f.path.as_str()).collect();
        let mut d = Decls { paths, names, ..Decls::default() };
        let mut defined = vec![];
        for (file, parsed) in loaded.files.iter().enumerate() {
            let mut list = vec![];
            for decl in &parsed.decls {
                list.push(d.declare(file, decl)?);
            }
            defined.push(d.members(list)?);
        }
        for (file, parsed) in loaded.files.iter().enumerate() {
            let mut scope: HashMap<&str, (Sym, Span)> = HashMap::new();
            let mut functions: HashMap<&str, Vec<(usize, Span)>> = HashMap::new();
            for (import, &target) in parsed.imports.iter().zip(&loaded.imports[file]) {
                for name in &import.names {
                    let sym = d.imported(&name.name, target, &defined[target], &loaded.files[target])?;
                    let local = name.alias.as_ref().unwrap_or(&name.name);
                    d.note(&name.name, sym);
                    d.note(local, sym);
                    match scope.insert(&local.text, (sym, local.span)) {
                        Some((other, span)) if other != sym && !both_functions(other, sym) => {
                            return Err(duplicate(local, span, false));
                        }
                        _ => {}
                    }
                    // The name brings in every function that it means there.
                    if let Sym::Fn(_) = sym {
                        let known = functions.entry(&local.text).or_default();
                        for &f in &defined[target].functions[name.name.text.as_str()] {
                            if !d.is_private(Sym::Fn(f)) && !known.iter().any(|(k, _)| *k == f) {
                                known.push((f, local.span));
                            }
                        }
                    }
                }
            }
            for &(name, sym) in &defined[file].list {
                if let Some((other, span)) = scope.insert(&name.text, (sym, name.span))
                    && !both_functions(other, sym)
                {
                    return Err(duplicate(name, span, false));
                }
                if let Sym::Fn(f) = sym {
                    functions.entry(&name.text).or_default().push((f, name.span));
                }
            }
            d.files.push(scope);
            d.file_functions.push(functions);
        }
        // A member may not reuse a name of its file. `contracts` checks the inherited ones.
        let own = d.library_members.iter().chain(&d.contract_members).flat_map(|m| &m.list);
        for (name, _) in own {
            if let Some((_, other)) = d.in_file(name.span.file as usize, &name.text) {
                return Err(duplicate(name, other, false));
            }
        }
        Ok(d)
    }

    /// Sorts the members by position. Only functions may share a name. `overload` compares their parameter types.
    fn members(&self, mut list: Vec<(&'a Name, Sym)>) -> Result<Members<'a>, Diag> {
        list.sort_by_key(|(name, _)| name.span.start);
        let mut by_name = HashMap::new();
        let mut functions: HashMap<&str, Vec<usize>> = HashMap::new();
        for &(name, sym) in &list {
            if let Sym::Fn(f) = sym {
                functions.entry(&name.text).or_default().push(f);
            }
            match by_name.get(name.text.as_str()) {
                None => {
                    by_name.insert(name.text.as_str(), sym);
                }
                Some(&other) if both_functions(other, sym) => {
                    if self.is_private(other) && !self.is_private(sym) {
                        by_name.insert(&name.text, sym);
                    }
                }
                Some(_) => {
                    let (first, _) = list.iter().find(|(n, _)| n.text == name.text).expect("the name is listed");
                    return Err(duplicate(name, first.span, false));
                }
            }
        }
        Ok(Members { list, by_name, functions })
    }

    fn declare(&mut self, file: usize, decl: &'a Decl) -> Result<(&'a Name, Sym), Diag> {
        let home = Home { file, owner: Owner::File };
        Ok(match decl {
            Decl::Const(c) => (&c.name, Sym::Const(push(&mut self.consts, c, home))),
            Decl::Struct(s) => (&s.name, Sym::Struct(push(&mut self.structs, s, home))),
            Decl::Enum(e) => (&e.name, Sym::Enum(push(&mut self.enums, e, home))),
            Decl::Fn(f) => (&f.name, Sym::Fn(push(&mut self.fns, f, home))),
            Decl::Error(e) => (&e.name, Sym::Error(push(&mut self.errors, e, home))),
            Decl::Item(i) => (&i.name, Sym::Item(self.item(i, home)?)),
            Decl::Library(l) => {
                let id = push(&mut self.libraries, l, home);
                let home = Home { file, owner: Owner::Library(id) };
                let list = self.shared(home, &l.consts, &l.structs, &l.enums, &l.errors, &l.functions);
                self.library_members.push(self.members(list)?);
                (&l.name, Sym::Library(id))
            }
            Decl::Contract(c) => {
                let id = push(&mut self.contracts, c, home);
                let home = Home { file, owner: Owner::Contract(id) };
                let mut list = self.shared(home, &c.consts, &c.structs, &c.enums, &c.errors, &c.functions);
                list.extend(c.storage.iter().map(|s| (&s.name, Sym::Storage(push(&mut self.storage, s, home)))));
                list.extend(c.events.iter().map(|e| (&e.name, Sym::Event(push(&mut self.events, e, home)))));
                let mut members = self.members(list)?;
                for &(name, sym) in &members.list {
                    if let Sym::Storage(i) = sym
                        && let Some(getter) = &self.storage[i].ast.getter
                    {
                        let f = push(&mut self.fns, &**getter, home);
                        self.getters.insert(f, i);
                        members.functions.insert(&name.text, vec![f]);
                    }
                }
                self.contract_members.push(members);
                (&c.name, Sym::Contract(id))
            }
        })
    }

    /// The members that libraries and contracts have in common.
    fn shared(
        &mut self,
        home: Home,
        consts: &'a [ast::Const],
        structs: &'a [ast::Struct],
        enums: &'a [ast::Enum],
        errors: &'a [ast::Error],
        functions: &'a [ast::Function],
    ) -> Vec<(&'a Name, Sym)> {
        let mut list = vec![];
        list.extend(consts.iter().map(|c| (&c.name, Sym::Const(push(&mut self.consts, c, home)))));
        list.extend(structs.iter().map(|s| (&s.name, Sym::Struct(push(&mut self.structs, s, home)))));
        list.extend(enums.iter().map(|e| (&e.name, Sym::Enum(push(&mut self.enums, e, home)))));
        list.extend(errors.iter().map(|e| (&e.name, Sym::Error(push(&mut self.errors, e, home)))));
        list.extend(functions.iter().map(|f| (&f.name, Sym::Fn(push(&mut self.fns, f, home)))));
        list
    }

    /// The export has one function of each name, so files that declare the same item share it.
    fn item(&mut self, item: &'a ast::Item, home: Home) -> Result<usize, Diag> {
        let Some(&i) = self.item_ids.get(item.name.text.as_str()) else {
            self.item_ids.insert(&item.name.text, self.items.len());
            return Ok(push(&mut self.items, item, home));
        };
        let other = self.items[i].ast;
        let same = |a: &[ast::Type], b: &[ast::Type]| {
            a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same_word_type(&a.kind, &b.kind))
        };
        if other.name.span.file == item.name.span.file {
            return Err(duplicate(&item.name, other.name.span, false));
        }
        if !same(&item.params, &other.params) || !same(&item.results, &other.results) {
            let message = format!("item `{}` is declared with two signatures", item.name.text);
            return Err(Diag::new(item.name.span, message).note(other.name.span, "the other declaration"));
        }
        Ok(i)
    }

    fn imported(&self, name: &Name, target: usize, defined: &Members, file: &ast::File) -> Result<Sym, Diag> {
        let path = self.paths[target];
        if let Some(&sym) = defined.by_name.get(name.text.as_str()) {
            if self.is_private(sym) {
                return Err(self.inaccessible(name, sym));
            }
            return Ok(sym);
        }
        self.note_unknown(name);
        let names = file.imports.iter().flat_map(|i| &i.names);
        let reexport = names.map(|n| n.alias.as_ref().unwrap_or(&n.name)).find(|n| n.text == name.text);
        Err(match reexport {
            None => Diag::new(name.span, format!("`{path}` does not define `{}`", name.text)),
            Some(n) => {
                let message = format!("`{path}` does not define `{}`, it only imports it", name.text);
                Diag::new(name.span, message).note(n.span, "import it from the file that defines it")
            }
        })
    }

    /// The declared name, wherever it stands.
    pub fn name(&self, sym: Sym) -> &'a Name {
        match sym {
            Sym::Const(i) => &self.consts[i].ast.name,
            Sym::Struct(i) => &self.structs[i].ast.name,
            Sym::Enum(i) => &self.enums[i].ast.name,
            Sym::Fn(i) => &self.fns[i].ast.name,
            Sym::Item(i) => &self.items[i].ast.name,
            Sym::Library(i) => &self.libraries[i].ast.name,
            Sym::Contract(i) => &self.contracts[i].ast.name,
            Sym::Storage(i) => &self.storage[i].ast.name,
            Sym::Event(i) => &self.events[i].ast.name,
            Sym::Error(i) => &self.errors[i].ast.name,
        }
    }

    /// Records that `used` means `sym`. A later record replaces an earlier one, as when a call chooses an overload.
    pub fn note(&self, used: &Name, sym: Sym) {
        self.names.uses.borrow_mut().insert(used.span, self.name(sym).span);
    }

    pub fn note_unknown(&self, used: &Name) {
        self.names.unknown.borrow_mut().insert(used.span);
    }

    /// The error for a name that means nothing where it stands.
    pub fn unknown(&self, name: &Name) -> Diag {
        self.note_unknown(name);
        let hint = match name.text.as_str() {
            "type" => "; write `uint8.max`, `C.creationCode` or a function's `.selector`",
            "selfdestruct" => "; a contract cannot destroy itself",
            _ => "",
        };
        Diag::new(name.span, format!("unknown name `{}`{hint}", name.text))
    }

    pub fn owner(&self, sym: Sym) -> Owner {
        match sym {
            Sym::Const(i) => self.consts[i].home.owner,
            Sym::Struct(i) => self.structs[i].home.owner,
            Sym::Enum(i) => self.enums[i].home.owner,
            Sym::Fn(i) => self.fns[i].home.owner,
            Sym::Storage(i) => self.storage[i].home.owner,
            Sym::Event(i) => self.events[i].home.owner,
            Sym::Error(i) => self.errors[i].home.owner,
            Sym::Item(_) | Sym::Library(_) | Sym::Contract(_) => Owner::File,
        }
    }

    pub fn visibility(&self, function: usize) -> Option<Visibility> {
        self.fns[function].ast.visibility.map(|(v, _)| v)
    }

    /// Whether only the enclosing library, contract or file can use the declaration.
    pub fn is_private(&self, sym: Sym) -> bool {
        match sym {
            Sym::Fn(i) => self.visibility(i) == Some(Visibility::Private),
            Sym::Storage(i) => self.storage[i].ast.private,
            _ => false,
        }
    }

    /// The functions that contract `c` itself declares under `name`, without the private ones and getters. `super` finds
    /// these.
    pub fn shared_functions(&self, c: usize, name: &str) -> impl Iterator<Item = usize> {
        let declared = self.contract_members[c].functions.get(name).into_iter().flatten().copied();
        declared.filter(|f| !self.is_private(Sym::Fn(*f)) && !self.getters.contains_key(f))
    }

    pub fn inaccessible(&self, used: &Name, sym: Sym) -> Diag {
        let owner = match self.owner(sym) {
            Owner::File => "its file".to_owned(),
            Owner::Library(l) => format!("`{}`", self.libraries[l].ast.name.text),
            Owner::Contract(c) => format!("`{}`", self.contracts[c].ast.name.text),
        };
        Diag::new(used.span, format!("`{}` is private to {owner}", used.text))
            .note(self.name(sym).span, "declared private here")
    }

    /// What `name` means at the file level of `file`, and where the file introduces it.
    pub fn in_file(&self, file: usize, name: &str) -> Option<(Sym, Span)> {
        self.files[file].get(name).copied()
    }

    /// The contract named at the file level of `file`.
    pub fn contract(&self, file: usize, name: &Name) -> Result<usize, Diag> {
        match self.in_file(file, &name.text) {
            Some((sym @ Sym::Contract(c), _)) => {
                self.note(name, sym);
                Ok(c)
            }
            Some((sym, _)) => Err(Diag::new(name.span, format!("`{}` is not a contract", name.text))
                .note(self.name(sym).span, format!("it is {}", self.kind(sym)))),
            None => Err(self.unknown(name)),
        }
    }

    /// The declaration's kind, for a message.
    pub fn kind(&self, sym: Sym) -> &'static str {
        match sym {
            Sym::Const(_) => "a constant",
            Sym::Struct(_) => "a struct",
            Sym::Enum(_) => "an enum",
            Sym::Fn(_) => "a function",
            Sym::Item(_) => "an item",
            Sym::Library(_) => "a library",
            Sym::Contract(_) => "a contract",
            Sym::Storage(i) if self.storage[i].ast.kind == FieldKind::Immutable => "an immutable",
            Sym::Storage(_) => "a storage field",
            Sym::Event(_) => "an event",
            Sym::Error(_) => "an error",
        }
    }

    /// The root file's contract, which is the one to deploy.
    pub fn deployed(&self) -> Result<usize, Diag> {
        let mut found: Option<usize> = None;
        let in_root = |c: &At<ast::Contract>| c.home.file == 0 && c.ast.kind == ContractKind::Contract;
        for (i, c) in self.contracts.iter().enumerate().filter(|(_, c)| in_root(c)) {
            let name = &c.ast.name;
            if let Some(first) = found.replace(i) {
                let first = self.contracts[first].ast.name.span;
                let message = "a program deploys one contract; one that it creates goes in a file of its own";
                return Err(Diag::new(name.span, message).note(first, "the first contract"));
            }
        }
        found.ok_or_else(|| Diag::new(Span::default(), "the root file defines no contract to deploy"))
    }
}

fn both_functions(a: Sym, b: Sym) -> bool {
    matches!((a, b), (Sym::Fn(_), Sym::Fn(_)))
}

fn push<'a, T>(table: &mut Vec<At<'a, T>>, ast: &'a T, home: Home) -> usize {
    table.push(At { ast, home });
    table.len() - 1
}

fn same_word_type(a: &ast::TypeKind, b: &ast::TypeKind) -> bool {
    use ast::TypeKind::{Bool, Uint};
    match (a, b) {
        (Uint(a), Uint(b)) => a == b,
        (Bool, Bool) => true,
        // An item takes no other type.
        _ => false,
    }
}
