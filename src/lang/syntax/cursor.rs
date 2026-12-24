//! What stands before a cursor in text that is being typed, for completion.

use std::ops::Range;

use super::recover::statement_start;
use super::token::{Keyword, Punct, Tok, Token, lex};

/// How many brackets around a cursor may start the statement that holds it. A struct literal has a `{` too.
const MAX_STARTS: usize = 3;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Cursor {
    /// A name, after this keyword or `Name` if one stands right before it.
    Name { after: Option<String> },
    /// A member of the expression in the range. The statement around it starts at one of `starts`, the nearest first.
    Member { base: Range<usize>, starts: Vec<usize> },
    /// A name of the import from this path.
    Import { path: String },
}

/// Reads the text around `at`. The name being typed may already have some letters. `None` in a comment, a string or a
/// number.
pub(crate) fn cursor(text: &str, at: usize) -> Option<Cursor> {
    let is_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let start = text[..at].trim_end_matches(is_word).len();
    if text[start..at].starts_with(|c: char| c.is_ascii_digit()) {
        return None;
    }
    // A name at the cursor is a token only outside comments and strings.
    let (mut tokens, _) = lex(0, &format!("{}x", &text[..start]));
    tokens.pop();
    if tokens.pop().is_none_or(|t| t.tok != Tok::Ident || t.span.start as usize != start) {
        return None;
    }
    let is = |i: usize, punct: Punct| tokens[i].tok == Tok::Punct(punct);
    let Some(last) = tokens.len().checked_sub(1) else { return Some(Cursor::Name { after: None }) };
    if is(last, Punct::Dot) {
        let first = postfix_start(&tokens[..last])?;
        let mut starts = vec![];
        let mut next = first;
        for _ in 0..MAX_STARTS {
            let start = statement_start(&tokens, next);
            starts.push(tokens[start].span.start as usize);
            if start == 0 {
                break;
            }
            next = start - 1;
        }
        return Some(Cursor::Member {
            base: tokens[first].span.start as usize..tokens[last].span.start as usize,
            starts,
        });
    }
    let statement = statement_start(&tokens, tokens.len());
    if tokens.get(statement).is_some_and(|t| t.tok == Tok::Keyword(Keyword::Import)) {
        let (rest, _) = lex(0, &text[at..]);
        let path = rest.iter().take_while(|t| t.tok != Tok::Punct(Punct::Semi)).find_map(|t| match &t.tok {
            // The lexer gives a path only after `from`, and any other text as a string.
            Tok::Str { bytes, .. } => String::from_utf8(bytes.clone()).ok(),
            _ => None,
        })?;
        return Some(Cursor::Import { path });
    }
    let word = &tokens[last];
    let after = matches!(word.tok, Tok::Keyword(_) | Tok::Ident);
    Some(Cursor::Name { after: after.then(|| text[word.span.start as usize..word.span.end as usize].to_owned()) })
}

/// The first token of the names, calls and indexes that `tokens` ends with.
fn postfix_start(tokens: &[Token]) -> Option<usize> {
    let mut i = tokens.len();
    loop {
        i = i.checked_sub(1)?;
        match &tokens[i].tok {
            Tok::Punct(Punct::RParen | Punct::RBracket) => {
                i = opening(tokens, i)?;
                let called = i.checked_sub(1).map(|k| &tokens[k].tok);
                if matches!(called, Some(Tok::Ident | Tok::Type | Tok::Punct(Punct::RParen | Punct::RBracket))) {
                    continue;
                }
            }
            Tok::Ident | Tok::Type | Tok::Keyword(Keyword::Caller | Keyword::This | Keyword::Super) => {}
            _ => return None,
        }
        if i == 0 || tokens[i - 1].tok != Tok::Punct(Punct::Dot) {
            return Some(i);
        }
        i -= 1;
    }
}

/// The bracket that `tokens[close]` closes.
fn opening(tokens: &[Token], close: usize) -> Option<usize> {
    let mut depth = 0usize;
    (0..=close).rev().find(|i| {
        match &tokens[*i].tok {
            Tok::Punct(Punct::RParen | Punct::RBracket) => depth += 1,
            Tok::Punct(Punct::LParen | Punct::LBracket) => depth -= 1,
            _ => {}
        }
        depth == 0
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The cursor at `|`.
    fn at(text: &str) -> Option<Cursor> {
        cursor(&text.replacen('|', "", 1), text.find('|').unwrap())
    }

    #[test]
    fn finds_the_expression_before_a_dot() {
        for (text, base, starts) in [
            ("f() { let x = a.b(1, [2]).c[i].le| }", "a.b(1, [2]).c[i]", vec!["let x"]),
            ("f() { if b + caller.| { } }", "caller", vec!["if b"]),
            ("f() { x = W { l: w.| }; }", "w", vec!["l: w", "x = W", "f()"]),
            ("f() { g((a + b).|); }", "(a + b)", vec!["g(("]),
        ] {
            let Some(Cursor::Member { base: found, starts: at }) = at(text) else { panic!("{text}") };
            let whole = text.replacen('|', "", 1);
            assert_eq!(&whole[found], base);
            for (at, start) in at.iter().zip(&starts) {
                assert!(whole[*at..].starts_with(start), "{text}: {start}");
            }
        }
    }

    #[test]
    fn tells_names_from_text() {
        let name = |after: Option<&str>| Some(Cursor::Name { after: after.map(str::to_owned) });
        assert_eq!(at("|"), name(None));
        assert_eq!(at("f() { emit Tra|"), name(Some("emit")));
        assert_eq!(at("f() { x + |"), name(None));
        let import = Some(Cursor::Import { path: "./a.barchan".to_owned() });
        assert_eq!(at("import { a, | } from \"./a.barchan\"; import { b } from \"./b.barchan\";"), import);
        for text in ["// a.|", "/* a.| */", "f(\"a.|\")", "f(12|)", "f(0xa|)", "f(1.|)"] {
            assert_eq!(at(text), None, "{text}");
        }
    }
}
