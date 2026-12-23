//! Every declaration of a program, and what each name means in each place.

use std::collections::HashMap;

use crate::lang::ast::{self, ContractKind, Decl, Name, Visibility};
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
    Storage(usize),
    Event(usize),
    Error(usize),
}

/// What encloses a declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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
    pub by_name: HashMap<&'a str, Sym>,
}

impl<'a> Members<'a> {
    /// Sorts the members by position and refuses a repeated name.
    fn new(mut list: Vec<(&'a Name, Sym)>) -> Result<Self, Diag> {
        list.sort_by_key(|(name, _)| name.span.start);
        let mut by_name = HashMap::new();
        for &(name, sym) in &list {
            if let Some(other) = by_name.insert(name.text.as_str(), sym) {
                let (first, _) = list.iter().find(|(n, _)| n.text == name.text).expect("the name is listed");
                return Err(duplicate(name, first.span, matches!((sym, other), (Sym::Fn(_), Sym::Fn(_)))));
            }
        }
        Ok(Members { list, by_name })
    }
}

/// `overload` says that both declarations are functions, which Solidity would accept.
pub fn duplicate(name: &Name, other: Span, overload: bool) -> Diag {
    let why = if overload { ", and functions cannot be overloaded" } else { "" };
    Diag::new(name.span, format!("`{}` is already declared{why}", name.text)).note(other, "the other declaration")
}

#[derive(Debug, Default)]
pub struct Decls<'a> {
    pub consts: Vec<At<'a, ast::Const>>,
    pub structs: Vec<At<'a, ast::Struct>>,
    pub enums: Vec<At<'a, ast::Enum>>,
    pub fns: Vec<At<'a, ast::Function>>,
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
    /// The entry of `items` for each name.
    item_ids: HashMap<&'a str, usize>,
    /// Each file's path, for messages.
    paths: Vec<&'a str>,
}

impl<'a> Decls<'a> {
    pub fn collect(loaded: &'a Loaded) -> Result<Self, Diag> {
        let mut d = Decls { paths: loaded.sources.files.iter().map(|f| f.path.as_str()).collect(), ..Decls::default() };
        let mut defined = vec![];
        for (file, parsed) in loaded.files.iter().enumerate() {
            let mut list = vec![];
            for decl in &parsed.decls {
                list.push(d.declare(file, decl)?);
            }
            defined.push(Members::new(list)?);
        }
        for (file, parsed) in loaded.files.iter().enumerate() {
            let mut scope: HashMap<&str, (Sym, Span)> = HashMap::new();
            for (import, &target) in parsed.imports.iter().zip(&loaded.imports[file]) {
                for name in &import.names {
                    let sym = d.imported(&name.name, target, &defined[target], &loaded.files[target])?;
                    let local = name.alias.as_ref().unwrap_or(&name.name);
                    match scope.insert(&local.text, (sym, local.span)) {
                        Some((other, span)) if other != sym => return Err(duplicate(local, span, false)),
                        _ => {}
                    }
                }
            }
            for &(name, sym) in &defined[file].list {
                if let Some((_, other)) = scope.insert(&name.text, (sym, name.span)) {
                    return Err(duplicate(name, other, false));
                }
            }
            d.files.push(scope);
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
                self.library_members.push(Members::new(list)?);
                (&l.name, Sym::Library(id))
            }
            Decl::Contract(c) => {
                let id = push(&mut self.contracts, c, home);
                let home = Home { file, owner: Owner::Contract(id) };
                let mut list = self.shared(home, &c.consts, &c.structs, &c.enums, &c.errors, &c.functions);
                list.extend(c.storage.iter().map(|s| (&s.name, Sym::Storage(push(&mut self.storage, s, home)))));
                list.extend(c.events.iter().map(|e| (&e.name, Sym::Event(push(&mut self.events, e, home)))));
                self.contract_members.push(Members::new(list)?);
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

    /// The function that contract `c` itself declares under `name`, unless it is private.
    pub fn shared_function(&self, c: usize, name: &str) -> Option<usize> {
        match self.contract_members[c].by_name.get(name) {
            Some(&sym @ Sym::Fn(f)) if !self.is_private(sym) => Some(f),
            _ => None,
        }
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
            Some((Sym::Contract(c), _)) => Ok(c),
            Some((sym, _)) => Err(Diag::new(name.span, format!("`{}` is not a contract", name.text))
                .note(self.name(sym).span, format!("it is {}", kind(sym)))),
            None => Err(unknown(name)),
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

pub fn unknown(name: &Name) -> Diag {
    let hint = match name.text.as_str() {
        "type" => "; write `uint8.max`, `C.creationCode` or a function's `.selector`",
        "selfdestruct" => "; a contract cannot destroy itself",
        _ => "",
    };
    Diag::new(name.span, format!("unknown name `{}`{hint}", name.text))
}

/// The declaration's kind, for a message.
pub fn kind(sym: Sym) -> &'static str {
    match sym {
        Sym::Const(_) => "a constant",
        Sym::Struct(_) => "a struct",
        Sym::Enum(_) => "an enum",
        Sym::Fn(_) => "a function",
        Sym::Item(_) => "an item",
        Sym::Library(_) => "a library",
        Sym::Contract(_) => "a contract",
        Sym::Storage(_) => "a storage field",
        Sym::Event(_) => "an event",
        Sym::Error(_) => "an error",
    }
}
