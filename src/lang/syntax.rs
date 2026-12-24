//! The lexer and parser: one file's text to an `ast::File`.
//!
//! The grammar is that of `docs/language.md`. The parser descends recursively and stops at the first error, which
//! names the token that cannot continue the text before it.

mod cursor;
mod decl;
mod expr;
mod recover;
mod stmt;
#[cfg(test)]
mod tests;
mod token;

use std::ops::Range;

use super::ast::{File, Name};
use super::source::{Diag, Span};
pub(crate) use cursor::{Cursor, cursor};
pub(super) use recover::identifiers;
pub(crate) use recover::{open_braces, recover};
use token::{Keyword, Punct, Tok, Token, lex};

/// How deeply expressions, types and blocks may nest. The limit bounds the stack that the parser and every later
/// recursive pass need, so it covers the height of a chain such as `a + b + c` too.
const MAX_DEPTH: usize = 128;

/// Parses the text of source file `file`.
pub fn parse(file: u32, text: &str) -> Result<File, Diag> {
    read(file, text).map(|(file, _)| file)
}

/// What a token begins, for `lang::format`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Role {
    /// A statement, or a declaration at any level.
    Start,
    /// A `{` around statements or declarations.
    Block,
    Inner,
}

/// The tokens of a file that parses.
pub(super) struct Layout {
    pub tokens: Vec<(Range<usize>, Role)>,
}

pub(super) fn layout(text: &str) -> Result<Layout, Diag> {
    let (_, parser) = read(0, text)?;
    let mut tokens: Vec<_> =
        parser.tokens.iter().map(|t| (t.span.start as usize..t.span.end as usize, Role::Inner)).collect();
    parser.roles.iter().for_each(|(at, role)| tokens[*at].1 = *role);
    // `Tok::End` is no token of the file.
    tokens.pop();
    Ok(Layout { tokens })
}

fn read(file: u32, text: &str) -> Result<(File, Parser<'_>), Diag> {
    let (tokens, lex_error) = lex(file, text);
    let end = tokens.last().expect("the lexer ends with a token").span.start;
    let mut parser = Parser { text, tokens, at: 0, depth: 0, bare_structs: true, roles: vec![] };
    match (parser.file(), lex_error) {
        // The parser ran into the place where the lexer stopped, so the lexer knows the cause.
        (Err(diag), Some(lex_error)) if diag.span.start >= end => Err(lex_error),
        (Err(diag), _) | (Ok(_), Some(diag)) => Err(diag),
        (Ok(file), None) => Ok((file, parser)),
    }
}

/// How to write what `word` means in Solidity, for a word that has no meaning here.
fn solidity_hint(word: &str) -> Option<&'static str> {
    Some(match word {
        "function" => "write `fn`",
        "returns" => "write results as `-> T`",
        "mapping" => "write a mapping as `storage name: K => V;`",
        "constant" => "write `const NAME: T = value;`",
        "immutable" => "write a contract's immutable as `immutable name: T;`",
        "memory" | "calldata" => "values are copied, so nothing has a data location",
        "unchecked" => "write wrapping arithmetic as `+%`, `-%`, `*%`, `/%`",
        "modifier" => "write an internal function and call it first",
        "pragma" => "a file has no version line",
        "do" => "write `while`",
        "payable" => "any `address` can be sent value",
        "assembly" => "there is no inline assembly",
        _ => return None,
    })
}

/// The keywords and the names of common types, for completion. `immutable` starts a declaration, though it may name
/// something else.
pub(crate) fn words() -> impl Iterator<Item = (&'static str, bool)> {
    let types =
        ["uint256", "uint128", "uint64", "uint8", "int256", "bool", "address", "bytes32", "bytes4", "bytes", "string"];
    let keywords = Keyword::ALL.iter().map(|k| k.text()).filter(|k| *k != "_").chain(["immutable"]);
    keywords.map(|k| (k, false)).chain(types.map(|t| (t, true)))
}

struct Parser<'a> {
    text: &'a str,
    /// Ends in `Tok::End`, which is never consumed.
    tokens: Vec<Token>,
    at: usize,
    depth: usize,
    /// Whether `name {` starts a struct literal. In the head of an `if`, `while` or `for` it starts the body instead.
    bare_structs: bool,
    /// The tokens that begin something, by index.
    roles: Vec<(usize, Role)>,
}

impl From<Keyword> for Tok {
    fn from(keyword: Keyword) -> Tok {
        Tok::Keyword(keyword)
    }
}

impl From<Punct> for Tok {
    fn from(punct: Punct) -> Tok {
        Tok::Punct(punct)
    }
}

impl Parser<'_> {
    fn peek(&self) -> &Tok {
        &self.tokens[self.at].tok
    }

    /// The token `n` places ahead.
    fn peek_at(&self, n: usize) -> &Tok {
        &self.tokens[(self.at + n).min(self.tokens.len() - 1)].tok
    }

    fn span(&self) -> Span {
        self.tokens[self.at].span
    }

    /// The span of the last consumed token.
    fn last_span(&self) -> Span {
        self.tokens[self.at.saturating_sub(1)].span
    }

    fn text(&self, span: Span) -> &str {
        &self.text[span.start as usize..span.end as usize]
    }

    fn bump(&mut self) -> Span {
        let span = self.span();
        self.at = (self.at + 1).min(self.tokens.len() - 1);
        span
    }

    /// Notes what the next token begins.
    fn mark(&mut self, role: Role) {
        self.roles.push((self.at, role));
    }

    fn is(&self, tok: impl Into<Tok>) -> bool {
        *self.peek() == tok.into()
    }

    /// Consumes `tok` if it is next.
    fn eat(&mut self, tok: impl Into<Tok>) -> Option<Span> {
        self.is(tok).then(|| self.bump())
    }

    fn expect(&mut self, tok: impl Into<Tok>) -> Result<Span, Diag> {
        let tok = tok.into();
        if *self.peek() == tok {
            return Ok(self.bump());
        }
        let text = match tok {
            Tok::Keyword(keyword) => keyword.text(),
            Tok::Punct(punct) => punct.text(),
            _ => unreachable!("only a keyword or punctuation has one spelling"),
        };
        Err(self.expected(&format!("`{text}`")))
    }

    /// Consumes the bracket that closes `open`.
    fn close(&mut self, close: Punct, open: Span) -> Result<Span, Diag> {
        self.expect(close).map_err(|diag| self.note_open(diag, open))
    }

    /// At the end of the text, points to the bracket that is still open.
    fn note_open(&self, diag: Diag, open: Span) -> Diag {
        let text = format!("this `{}` is not closed", self.text(open));
        if self.is(Tok::End) { diag.note(open, text) } else { diag }
    }

    /// The error that the next token is not `what`.
    fn expected(&self, what: &str) -> Diag {
        let span = self.span();
        let text = self.text(span);
        let found = match self.peek() {
            Tok::End => "the end of the file".to_string(),
            Tok::Keyword(_) => format!("the keyword `{text}`"),
            Tok::Type => format!("the type `{text}`"),
            Tok::Str { .. } => format!("the string {text}"),
            Tok::Ident | Tok::Int { .. } | Tok::Punct(_) => format!("`{text}`"),
        };
        let hint = solidity_hint(text).map(|hint| format!("; {hint}")).unwrap_or_default();
        Diag::new(span, format!("expected {what}, found {found}{hint}"))
    }

    /// A name, which `what` describes in the error.
    fn name(&mut self, what: &str) -> Result<Name, Diag> {
        if !self.is(Tok::Ident) {
            return Err(self.expected(what));
        }
        let span = self.bump();
        Ok(Name { text: self.text(span).to_string(), span })
    }

    /// Items separated by `,` up to `close`, which is consumed. The opening bracket `open` already is.
    fn list<T>(
        &mut self,
        open: Span,
        close: Punct,
        mut item: impl FnMut(&mut Self) -> Result<T, Diag>,
    ) -> Result<Vec<T>, Diag> {
        if self.eat(close).is_some() {
            return Ok(vec![]);
        }
        let first = item(self)?;
        self.list_after(first, open, close, item)
    }

    /// The rest of a `list` whose first item is `first`.
    fn list_after<T>(
        &mut self,
        first: T,
        open: Span,
        close: Punct,
        mut item: impl FnMut(&mut Self) -> Result<T, Diag>,
    ) -> Result<Vec<T>, Diag> {
        let mut items = vec![first];
        while self.eat(close).is_none() {
            if self.eat(Punct::Comma).is_none() {
                let diag = self.expected(&format!("`,` or `{}`", close.text()));
                return Err(self.note_open(diag, open));
            }
            if self.is(close) {
                return Err(Diag::new(self.last_span(), format!("remove this `,` before `{}`", close.text())));
            }
            items.push(item(self)?);
        }
        Ok(items)
    }

    /// `(a, b)`: a list in parentheses.
    fn parens<T>(&mut self, item: impl FnMut(&mut Self) -> Result<T, Diag>) -> Result<Vec<T>, Diag> {
        let open = self.expect(Punct::LParen)?;
        self.list(open, Punct::RParen, item)
    }

    /// A list, with its opening bracket, that must hold something. `empty` is the message when it does not.
    fn nonempty_list<T>(
        &mut self,
        open: Punct,
        close: Punct,
        empty: &str,
        item: impl FnMut(&mut Self) -> Result<T, Diag>,
    ) -> Result<Vec<T>, Diag> {
        let open = self.expect(open)?;
        if self.is(close) {
            return Err(Diag::new(open.to(self.span()), empty));
        }
        self.list(open, close, item)
    }

    /// Runs `parse` one level deeper.
    fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> Result<T, Diag>) -> Result<T, Diag> {
        if self.depth == MAX_DEPTH {
            return Err(too_deep(self.span()));
        }
        self.depth += 1;
        let result = parse(self);
        self.depth -= 1;
        result
    }
}

fn too_deep(span: Span) -> Diag {
    Diag::new(span, format!("this nests more than {MAX_DEPTH} levels deep; split it up"))
}
