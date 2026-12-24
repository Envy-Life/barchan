//! Tokens of Rattle source. Unknown characters become one-character symbols, so lexing never fails: `≡` and `→`
//! inside a clause are tokens like any other.

use super::Span;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    Ident,
    /// A decimal, hexadecimal, octal or binary integer with its underscores and suffix removed; `None` if it
    /// does not fit `u128` or is not an integer.
    Int(Option<u128>),
    /// A string, character or byte literal, or a lifetime.
    Text,
    /// A `///` comment's text. Other comments are skipped.
    Doc(String),
    Symbol,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

/// Matched in order, so a longer symbol precedes its prefix.
const SYMBOLS: [&str; 24] = [
    "<<=", ">>=", "..=", "::", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "+=", "-=", "*=", "/=",
    "%=", "&=", "|=", "^=", "..", "$",
];

pub fn lex(text: &str) -> Vec<Token> {
    let mut out = vec![];
    scan(text, |kind, span| out.extend(kind.map(|kind| Token { kind, span })));
    out
}

/// Every token and every comment of `text`, in order. Only whitespace lies between them, so a tool that must not
/// lose text can account for all of it.
pub fn lex_with_comments(text: &str) -> Vec<Span> {
    let mut out = vec![];
    scan(text, |_, span| out.push(span));
    out
}

/// Calls `each` with every token in order, and with `None` for a comment that `lex` skips.
fn scan(text: &str, mut each: impl FnMut(Option<TokenKind>, Span)) {
    let mut at = 0;
    while let Some(c) = text[at..].chars().next() {
        let rest = &text[at..];
        let start = at;
        let kind = if c.is_whitespace() {
            at += c.len_utf8();
            continue;
        } else if rest.starts_with("//") {
            let line = rest.split('\n').next().unwrap_or(rest);
            at += line.len();
            match line.strip_prefix("///") {
                Some(doc) if !doc.starts_with('/') => {
                    Some(TokenKind::Doc(doc.strip_prefix(' ').unwrap_or(doc).trim_end().to_owned()))
                }
                _ => None,
            }
        } else if rest.starts_with("/*") {
            at += block_comment(rest);
            None
        } else if c.is_ascii_digit() {
            let len = rest.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).unwrap_or(rest.len());
            at += len;
            Some(TokenKind::Int(integer(&rest[..len])))
        } else if c == '_' || c.is_alphabetic() {
            at += rest.find(|c: char| !(c == '_' || c.is_alphanumeric())).unwrap_or(rest.len());
            Some(TokenKind::Ident)
        } else if c == '"' {
            at += quoted(rest, '"');
            Some(TokenKind::Text)
        } else if c == '\'' {
            at += quote_or_lifetime(rest);
            Some(TokenKind::Text)
        } else {
            at += SYMBOLS.iter().find(|s| rest.starts_with(**s)).map_or(c.len_utf8(), |s| s.len());
            Some(TokenKind::Symbol)
        };
        each(kind, Span::new(start, at));
    }
}

/// The length of the nested block comment `rest` starts with; all of `rest` if it never closes.
fn block_comment(rest: &str) -> usize {
    let mut depth = 0;
    let mut at = 0;
    while at < rest.len() {
        if rest[at..].starts_with("/*") {
            depth += 1;
            at += 2;
        } else if rest[at..].starts_with("*/") {
            depth -= 1;
            at += 2;
            if depth == 0 {
                return at;
            }
        } else {
            at += rest[at..].chars().next().map_or(1, char::len_utf8);
        }
    }
    rest.len()
}

/// The length of the literal `rest` starts with, through its closing `quote`.
fn quoted(rest: &str, quote: char) -> usize {
    let mut escaped = false;
    for (i, c) in rest.char_indices().skip(1) {
        match c {
            _ if escaped => escaped = false,
            '\\' => escaped = true,
            c if c == quote => return i + c.len_utf8(),
            _ => {}
        }
    }
    rest.len()
}

/// `'a'` and `'\n'` are characters; `'a` alone is a lifetime.
fn quote_or_lifetime(rest: &str) -> usize {
    let mut chars = rest.char_indices().skip(1);
    match (chars.next(), chars.next()) {
        (Some((_, '\\')), _) | (Some(_), Some((_, '\''))) => quoted(rest, '\''),
        _ => 1 + rest[1..].find(|c: char| !(c == '_' || c.is_alphanumeric())).unwrap_or(rest.len() - 1),
    }
}

fn integer(word: &str) -> Option<u128> {
    let digits: String = word.chars().filter(|c| *c != '_').collect();
    let (radix, digits) = match digits.get(..2) {
        Some("0x") => (16, &digits[2..]),
        Some("0o") => (8, &digits[2..]),
        Some("0b") => (2, &digits[2..]),
        _ => (10, digits.as_str()),
    };
    let end = digits.find(['u', 'i']).unwrap_or(digits.len());
    u128::from_str_radix(&digits[..end], radix).ok()
}
