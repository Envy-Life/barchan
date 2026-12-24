//! Declarations and types.

use super::token::{Keyword, Punct, Tok, builtin_type};
use super::{Parser, Role, solidity_hint};
use crate::lang::ast::{
    Block, Const, Constructor, Contract, ContractKind, Decl, Enum, Error, Event, EventField, FieldKind, File, FnKind,
    Function, Import, ImportName, Item, Layout, Library, Mutability, Name, Override, Packing, Param, Storage, Struct,
    Type, TypeKind, Visibility,
};
use crate::lang::source::{Diag, Span};

/// A function modifier.
#[derive(Clone, Copy)]
enum Modifier {
    Visibility(Visibility),
    Mutability(Mutability),
    Virtual,
    Override,
}

impl Modifier {
    fn of(tok: &Tok) -> Option<Modifier> {
        let Tok::Keyword(keyword) = tok else { return None };
        Some(match keyword {
            Keyword::External => Modifier::Visibility(Visibility::External),
            Keyword::Public => Modifier::Visibility(Visibility::Public),
            Keyword::Internal => Modifier::Visibility(Visibility::Internal),
            Keyword::Private => Modifier::Visibility(Visibility::Private),
            Keyword::Pure => Modifier::Mutability(Mutability::Pure),
            Keyword::View => Modifier::Mutability(Mutability::View),
            Keyword::Payable => Modifier::Mutability(Mutability::Payable),
            Keyword::Virtual => Modifier::Virtual,
            Keyword::Override => Modifier::Override,
            _ => return None,
        })
    }

    /// Its kind's place in the order in which modifiers must appear, and the kind's name.
    fn kind(self) -> (u8, &'static str) {
        match self {
            Modifier::Visibility(_) => (0, "visibility"),
            Modifier::Mutability(_) => (1, "mutability"),
            Modifier::Virtual => (2, "`virtual`"),
            Modifier::Override => (3, "`override`"),
        }
    }
}

/// Who can read a field.
struct FieldAccess {
    private: bool,
    public: Option<Span>,
    overrides: Option<Override>,
}

impl FieldAccess {
    /// The getter of the `public` field `name`, which is declared at `span`.
    fn getter(&self, name: &Name, span: Span) -> Option<Box<Function>> {
        let public = self.public?;
        Some(Box::new(Function {
            kind: FnKind::Named,
            name: name.clone(),
            params: vec![],
            visibility: Some((Visibility::External, public)),
            mutability: Mutability::View,
            is_virtual: None,
            overrides: self.overrides.clone(),
            results: vec![],
            body: Some(Block { stmts: vec![], span }),
            span,
        }))
    }
}

impl Parser<'_> {
    pub(super) fn file(&mut self) -> Result<File, Diag> {
        let mut file = File::default();
        while !self.is(Tok::End) {
            self.mark(Role::Start);
            let start = self.span();
            let decl = match self.peek() {
                Tok::Keyword(Keyword::Import) => {
                    file.imports.push(self.import()?);
                    continue;
                }
                Tok::Keyword(Keyword::Const) => Decl::Const(self.constant()?),
                Tok::Keyword(Keyword::Struct) => Decl::Struct(self.structure()?),
                Tok::Keyword(Keyword::Enum) => Decl::Enum(self.enumeration()?),
                Tok::Ident if self.at_error() => Decl::Error(self.error()?),
                Tok::Keyword(Keyword::Fn) => Decl::Fn(self.function()?),
                Tok::Keyword(Keyword::Item) => Decl::Item(self.item()?),
                Tok::Keyword(Keyword::Library) => Decl::Library(self.library()?),
                Tok::Keyword(Keyword::Interface) => Decl::Contract(self.contract(ContractKind::Interface, start)?),
                Tok::Keyword(Keyword::Contract) => Decl::Contract(self.contract(ContractKind::Contract, start)?),
                Tok::Keyword(Keyword::Abstract) => {
                    self.bump();
                    Decl::Contract(self.contract(ContractKind::Abstract, start)?)
                }
                _ => {
                    return Err(self.expected(
                        "`import`, `const`, `struct`, `enum`, `fn`, `item`, `error`, `library`, `interface`, \
                         `abstract` or `contract`",
                    ));
                }
            };
            file.decls.push(decl);
        }
        Ok(file)
    }

    fn import(&mut self) -> Result<Import, Diag> {
        let start = self.bump();
        let names = self.nonempty_list(Punct::LBrace, Punct::RBrace, "an import lists at least one name", |p| {
            let name = p.name("a name to import")?;
            let alias = match p.eat(Keyword::As) {
                Some(_) => Some(p.name("a name after `as`")?),
                None => None,
            };
            Ok(ImportName { name, alias })
        })?;
        // `from` is a common parameter name, so it is a keyword only here.
        if !self.eat_word("from") {
            return Err(self.expected("`from`"));
        }
        if !matches!(self.peek(), Tok::Str { .. }) || !self.text(self.span()).starts_with('"') {
            return Err(self.expected("the imported file's path in double quotes"));
        }
        let path_span = self.bump();
        let path = self.text(path_span).trim_matches('"').to_string();
        let end = self.expect(Punct::Semi)?;
        Ok(Import { path, path_span, names, span: start.to(end) })
    }

    fn constant(&mut self) -> Result<Const, Diag> {
        let start = self.bump();
        let name = self.name("a constant's name")?;
        let ty = self.annotation()?;
        self.expect(Punct::Eq)?;
        let value = self.expr_and_semi()?;
        Ok(Const { name, ty, value, span: start.to(self.last_span()) })
    }

    fn structure(&mut self) -> Result<Struct, Diag> {
        let start = self.bump();
        let name = self.name("a struct's name")?;
        let fields = self.nonempty_list(Punct::LBrace, Punct::RBrace, "a struct has at least one field", |p| {
            let name = p.name("a field's name")?;
            p.expect(Punct::Colon)?;
            Ok((name, p.field_type()?))
        })?;
        Ok(Struct { name, fields, span: start.to(self.last_span()) })
    }

    fn enumeration(&mut self) -> Result<Enum, Diag> {
        let start = self.bump();
        let name = self.name("an enum's name")?;
        let variants = self.nonempty_list(Punct::LBrace, Punct::RBrace, "an enum has at least one variant", |p| {
            p.name("a variant's name")
        })?;
        Ok(Enum { name, variants, span: start.to(self.last_span()) })
    }

    fn item(&mut self) -> Result<Item, Diag> {
        let start = self.bump();
        let name = self.name("an item's name")?;
        let params = self.parens(Self::ty)?;
        self.expect(Punct::Arrow)?;
        let results = self.nonempty_list(Punct::LParen, Punct::RParen, "an item has at least one result", Self::ty)?;
        let end = self.expect(Punct::Semi)?;
        Ok(Item { name, params, results, span: start.to(end) })
    }

    /// Whether an error's declaration is next. `error` is a common name, so it is a keyword only here.
    fn at_error(&self) -> bool {
        self.text(self.span()) == "error" && *self.peek_at(1) == Tok::Ident
    }

    fn error(&mut self) -> Result<Error, Diag> {
        let start = self.bump();
        let name = self.name("an error's name")?;
        let fields = self.parens(|p| Ok((p.name("an error field's name")?, p.annotation()?)))?;
        let end = self.expect(Punct::Semi)?;
        Ok(Error { name, fields, span: start.to(end) })
    }

    fn library(&mut self) -> Result<Library, Diag> {
        let start = self.bump();
        let name = self.name("a library's name")?;
        self.mark(Role::Block);
        let open = self.expect(Punct::LBrace)?;
        let mut library = Library {
            name,
            consts: vec![],
            structs: vec![],
            enums: vec![],
            errors: vec![],
            functions: vec![],
            span: start,
        };
        while !self.is(Punct::RBrace) {
            self.mark(Role::Start);
            match self.peek() {
                Tok::Keyword(Keyword::Const) => library.consts.push(self.constant()?),
                Tok::Keyword(Keyword::Struct) => library.structs.push(self.structure()?),
                Tok::Keyword(Keyword::Enum) => library.enums.push(self.enumeration()?),
                Tok::Keyword(Keyword::Fn) => library.functions.push(self.function()?),
                Tok::Ident if self.at_error() => library.errors.push(self.error()?),
                _ => {
                    let diag = self.expected("`const`, `struct`, `enum`, `error`, `fn` or `}` in a library");
                    return Err(self.note_open(diag, open));
                }
            }
        }
        library.span = start.to(self.bump());
        Ok(library)
    }

    /// A contract from its `contract` or `interface` keyword. `start` is where the declaration begins.
    fn contract(&mut self, kind: ContractKind, start: Span) -> Result<Contract, Diag> {
        self.expect(if kind == ContractKind::Interface { Keyword::Interface } else { Keyword::Contract })?;
        let name = self.name("a contract's name")?;
        let mut bases = vec![];
        if self.eat(Keyword::Is).is_some() {
            bases.push(self.name("a base contract's name")?);
            while self.eat(Punct::Comma).is_some() {
                bases.push(self.name("a base contract's name")?);
            }
        }
        let layout = if self.at_word("layout") { Some(Box::new(self.layout()?)) } else { None };
        if let Some(layout) = layout.as_ref().filter(|_| kind != ContractKind::Contract) {
            let message = "only a contract that is deployed has a layout: name it there";
            return Err(Diag::new(layout.span, message));
        }
        self.mark(Role::Block);
        let open = self.expect(Punct::LBrace)?;
        let mut contract = Contract {
            kind,
            name,
            bases,
            layout,
            consts: vec![],
            structs: vec![],
            enums: vec![],
            errors: vec![],
            storage: vec![],
            events: vec![],
            constructor: None,
            functions: vec![],
            span: start,
        };
        while !self.is(Punct::RBrace) {
            self.mark(Role::Start);
            self.member(&mut contract, open)?;
        }
        contract.span = start.to(self.bump());
        Ok(contract)
    }

    /// Whether the next token is `word`, which is an ordinary name elsewhere.
    fn at_word(&self, word: &str) -> bool {
        self.is(Tok::Ident) && self.text(self.span()) == word
    }

    /// Takes the next token if it is `word`.
    fn eat_word(&mut self, word: &str) -> bool {
        let found = self.at_word(word);
        if found {
            self.bump();
        }
        found
    }

    fn layout(&mut self) -> Result<Layout, Diag> {
        let start = self.bump();
        let packing = match self.text(self.span()) {
            "packed" => Some(Packing::Packed),
            "whole" => Some(Packing::Whole),
            _ => None,
        };
        if packing.is_some() {
            self.bump();
        }
        let base = if self.eat_word("at") { Some(self.head_expr()?) } else { None };
        if packing.is_none() && base.is_none() {
            return Err(self.expected("`packed`, `whole` or `at`"));
        }
        Ok(Layout { packing, base, span: start.to(self.last_span()) })
    }

    fn member(&mut self, contract: &mut Contract, open: Span) -> Result<(), Diag> {
        let at = self.span();
        let is_interface = contract.kind == ContractKind::Interface;
        match self.peek() {
            Tok::Keyword(Keyword::Storage) if is_interface => {
                return Err(Diag::new(at, "an interface has no storage"));
            }
            Tok::Ident if is_interface && self.at_word("immutable") => {
                return Err(Diag::new(at, "an interface has no immutables; declare the getter as a function"));
            }
            Tok::Keyword(Keyword::Constructor) if is_interface => {
                return Err(Diag::new(at, "an interface has no constructor"));
            }
            Tok::Keyword(Keyword::Const) => contract.consts.push(self.constant()?),
            Tok::Keyword(Keyword::Struct) => contract.structs.push(self.structure()?),
            Tok::Keyword(Keyword::Enum) => contract.enums.push(self.enumeration()?),
            Tok::Keyword(Keyword::Storage) => contract.storage.push(self.storage()?),
            Tok::Keyword(Keyword::Event) => contract.events.push(self.event()?),
            Tok::Keyword(Keyword::Fn) => contract.functions.push(self.function()?),
            Tok::Ident if self.at_word("immutable") => contract.storage.push(self.immutable()?),
            Tok::Ident if self.at_error() => contract.errors.push(self.error()?),
            Tok::Ident if self.at_special().is_some() => contract.functions.push(self.special()?),
            Tok::Keyword(Keyword::Constructor) => {
                if let Some(first) = &contract.constructor {
                    return Err(Diag::new(at, "a contract has one constructor").note(first.span, "the first is here"));
                }
                contract.constructor = Some(self.constructor()?);
            }
            _ => {
                let diag = self.expected(
                    "`storage`, `immutable`, `event`, `error`, `constructor`, `receive`, `fallback`, `fn`, `const`, `struct`, \
                     `enum` or `}` in a contract",
                );
                return Err(self.note_open(diag, open));
            }
        }
        Ok(())
    }

    fn storage(&mut self) -> Result<Storage, Diag> {
        let start = self.bump();
        let access = self.field_access()?;
        let transient = *self.peek_at(1) == Tok::Ident && self.eat_word("transient");
        if *self.peek_at(1) == Tok::Ident && self.at_word("immutable") {
            return Err(Diag::new(self.span(), "an immutable is not in storage; write `immutable name: T;`"));
        }
        let name = self.name("a storage field's name")?;
        let mut ty = self.annotation()?;
        let mut keys = vec![];
        while self.eat(Punct::FatArrow).is_some() {
            keys.push(std::mem::replace(&mut ty, self.ty()?));
        }
        // `at` is a common name, so it is a keyword only here.
        let slot = if self.eat_word("at") { Some(self.expr()?) } else { None };
        if !self.is(Punct::Semi) {
            return Err(self.expected(if slot.is_some() { "`;`" } else { "`=>`, `at` or `;`" }));
        }
        let span = start.to(self.bump());
        let kind = if transient { FieldKind::Transient } else { FieldKind::Stored };
        let getter = access.getter(&name, span);
        Ok(Storage { kind, name, private: access.private, getter, keys, ty, slot, span })
    }

    /// `immutable` is an ordinary name elsewhere.
    fn immutable(&mut self) -> Result<Storage, Diag> {
        let start = self.bump();
        let access = self.field_access()?;
        let name = self.name("an immutable's name")?;
        let ty = self.annotation()?;
        if !self.is(Punct::Semi) {
            let mut diag = self.expected("`;`");
            diag.message += match self.peek() {
                Tok::Punct(Punct::Eq) => "; the constructor gives an immutable its value",
                Tok::Punct(Punct::FatArrow) => "; an immutable holds one value, not a mapping",
                _ if self.at_word("at") => "; an immutable has no slot",
                _ => "",
            };
            return Err(diag);
        }
        let span = start.to(self.bump());
        let getter = access.getter(&name, span);
        Ok(Storage {
            kind: FieldKind::Immutable,
            name,
            private: access.private,
            getter,
            keys: vec![],
            ty,
            slot: None,
            span,
        })
    }

    /// `private`, or `public` and what its getter overrides.
    fn field_access(&mut self) -> Result<FieldAccess, Diag> {
        let private = self.eat(Keyword::Private).is_some();
        let public = if private { None } else { self.eat(Keyword::Public) };
        let overrides = match self.eat(Keyword::Override) {
            Some(span) if public.is_none() => {
                let message = if self.is(Keyword::Public) {
                    "`override` goes after `public`"
                } else {
                    "only a `public` field has a getter, which can override a function"
                };
                return Err(Diag::new(span, message));
            }
            Some(span) => Some(self.override_bases(span)?),
            None => None,
        };
        Ok(FieldAccess { private, public, overrides })
    }

    fn event(&mut self) -> Result<Event, Diag> {
        let start = self.bump();
        let name = self.name("an event's name")?;
        let fields = self.parens(|p| {
            let name = p.name("an event field's name")?;
            let ty = p.annotation()?;
            Ok(EventField { name, ty, indexed: p.eat(Keyword::Indexed).is_some() })
        })?;
        let anonymous = self.eat_word("anonymous");
        let end = self.expect(Punct::Semi)?;
        Ok(Event { name, fields, anonymous, span: start.to(end) })
    }

    fn constructor(&mut self) -> Result<Constructor, Diag> {
        let start = self.bump();
        let params = self.params()?;
        let payable = self.eat(Keyword::Payable).is_some();
        let mut bases = vec![];
        while self.is(Tok::Ident) {
            // A stray word such as `memory` is not a base.
            if *self.peek_at(1) != Tok::from(Punct::LParen) && solidity_hint(self.text(self.span())).is_some() {
                break;
            }
            let base = self.name("a base contract's name")?;
            bases.push((base, self.parens(Self::expr)?));
        }
        if Modifier::of(self.peek()).is_some() {
            let message = if self.is(Keyword::Payable) {
                "`payable` goes right after a constructor's parameters"
            } else {
                "a constructor has no visibility, and its only modifier is `payable`"
            };
            return Err(Diag::new(self.span(), message));
        }
        if !self.is(Punct::LBrace) {
            return Err(self.expected("a base constructor call or `{`"));
        }
        let body = self.block()?;
        let span = start.to(body.span);
        Ok(Constructor { params, payable, bases, body, span })
    }

    fn params(&mut self) -> Result<Vec<Param>, Diag> {
        self.parens(|p| {
            let mutable = p.eat(Keyword::Mut).is_some();
            let name = p.name("a parameter's name")?;
            Ok(Param { name, mutable, ty: p.annotation()? })
        })
    }

    /// The kind of `receive(` or `fallback(`. Both are ordinary names elsewhere.
    fn at_special(&self) -> Option<FnKind> {
        let kind = match self.text(self.span()) {
            "receive" => FnKind::Receive,
            "fallback" => FnKind::Fallback,
            _ => return None,
        };
        (*self.peek_at(1) == Tok::from(Punct::LParen)).then_some(kind)
    }

    /// `receive` or `fallback`, which has no `fn`.
    fn special(&mut self) -> Result<Function, Diag> {
        let start = self.span();
        let kind = self.at_special().expect("the caller looked ahead");
        self.function_after(start, kind)
    }

    fn function(&mut self) -> Result<Function, Diag> {
        let start = self.bump();
        self.function_after(start, FnKind::Named)
    }

    /// A function from its name.
    fn function_after(&mut self, start: Span, kind: FnKind) -> Result<Function, Diag> {
        let mut function = Function {
            kind,
            name: self.name("a function's name")?,
            params: self.params()?,
            visibility: None,
            mutability: Mutability::Nonpayable,
            is_virtual: None,
            overrides: None,
            results: vec![],
            body: None,
            span: start,
        };
        self.modifiers(&mut function)?;
        if self.eat(Punct::Arrow).is_some() {
            function.results = self.results()?;
        }
        if self.is(Punct::LBrace) {
            function.body = Some(self.block()?);
        } else if self.eat(Punct::Semi).is_none() {
            return Err(if Modifier::of(self.peek()).is_some() {
                Diag::new(self.span(), format!("`{}` goes before `->`", self.text(self.span())))
            } else if function.results.is_empty() {
                self.expected("a function modifier, `->`, `{` or `;`")
            } else {
                self.expected("`{` or `;`")
            });
        }
        function.span = start.to(self.last_span());
        Ok(function)
    }

    fn modifiers(&mut self, function: &mut Function) -> Result<(), Diag> {
        let mut seen: Vec<(Modifier, Span)> = vec![];
        while let Some(modifier) = Modifier::of(self.peek()) {
            self.check_order(modifier, &seen)?;
            let span = self.bump();
            seen.push((modifier, span));
            match modifier {
                Modifier::Visibility(visibility) => function.visibility = Some((visibility, span)),
                Modifier::Mutability(mutability) => function.mutability = mutability,
                Modifier::Virtual => function.is_virtual = Some(span),
                Modifier::Override => function.overrides = Some(self.override_bases(span)?),
            }
        }
        Ok(())
    }

    /// Checks that the next token, which is `modifier`, may follow those in `seen`.
    fn check_order(&self, modifier: Modifier, seen: &[(Modifier, Span)]) -> Result<(), Diag> {
        let (place, noun) = modifier.kind();
        let Some((other, at)) = seen.iter().find(|(other, _)| other.kind().0 >= place) else { return Ok(()) };
        let span = self.span();
        let (text, first) = (self.text(span), self.text(*at));
        if other.kind().0 > place {
            return Err(Diag::new(span, format!("`{text}` goes before `{first}`")));
        }
        let message = if text == first {
            format!("`{text}` appears twice")
        } else {
            format!("a function has one {noun}, and this one is already `{first}`")
        };
        Err(Diag::new(span, message).note(*at, "the first is here"))
    }

    fn override_bases(&mut self, keyword: Span) -> Result<Override, Diag> {
        if !self.is(Punct::LParen) {
            return Ok(Override { bases: vec![], span: keyword });
        }
        let bases = self.nonempty_list(Punct::LParen, Punct::RParen, "`override()` names no contract", |p| {
            p.name("a base contract's name")
        })?;
        Ok(Override { bases, span: keyword.to(self.last_span()) })
    }

    /// A function's results, after `->`.
    fn results(&mut self) -> Result<Vec<Type>, Diag> {
        if !self.is(Punct::LParen) {
            return Ok(vec![self.ty()?]);
        }
        self.nonempty_list(Punct::LParen, Punct::RParen, "a function without results has no `->`", Self::ty)
    }

    /// `: T`
    fn annotation(&mut self) -> Result<Type, Diag> {
        self.expect(Punct::Colon)?;
        self.ty()
    }

    /// The type of a struct's field, which may be a mapping.
    fn field_type(&mut self) -> Result<Type, Diag> {
        self.nested(|p| {
            let key = p.ty()?;
            if p.eat(Punct::FatArrow).is_none() {
                return Ok(key);
            }
            let value = p.field_type()?;
            let span = key.span.to(value.span);
            Ok(Type { kind: TypeKind::Map(Box::new(key), Box::new(value)), span })
        })
    }

    pub(super) fn ty(&mut self) -> Result<Type, Diag> {
        let start = self.span();
        match self.peek() {
            Tok::Type => Ok(self.builtin()),
            Tok::Ident if self.text(start) == "mapping" && *self.peek_at(1) == Tok::from(Punct::LParen) => {
                Err(self.expected("a type"))
            }
            Tok::Ident => {
                let mut path: Vec<Name> = vec![self.name("a type")?];
                while self.eat(Punct::Dot).is_some() {
                    path.push(self.name("a type's name after `.`")?);
                }
                Ok(Type { kind: TypeKind::Named(path), span: start.to(self.last_span()) })
            }
            Tok::Punct(Punct::LBracket) => self.nested(|p| {
                let open = p.bump();
                let element = p.ty()?;
                if let Some(end) = p.eat(Punct::RBracket) {
                    return Ok(Type { kind: TypeKind::List(Box::new(element)), span: start.to(end) });
                }
                if p.eat(Punct::Semi).is_none() {
                    let diag = p.expected("`;` or `]`");
                    return Err(p.note_open(diag, open));
                }
                let count = p.expr()?;
                let end = p.close(Punct::RBracket, open)?;
                Ok(Type { kind: TypeKind::Array(Box::new(element), Box::new(count)), span: start.to(end) })
            }),
            _ => Err(self.expected("a type")),
        }
    }

    /// The built-in type that is the next token.
    pub(super) fn builtin(&mut self) -> Type {
        let span = self.bump();
        let kind = builtin_type(self.text(span)).expect("the lexer marks only built-in types as `Tok::Type`");
        Type { kind, span }
    }
}
