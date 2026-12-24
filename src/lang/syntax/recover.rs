//! Parsing of unfinished text: leaves out what the parser cannot read, so that an editor keeps the rest.

use std::ops::Range;

use super::super::ast::File;
use super::super::source::{Diag, Span};
use super::parse;
use super::token::{Keyword, Punct, Tok, Token, lex};

/// How many parts of a file may be left out. A text that needs more is out of balance, and no part of it is certain.
const MAX_SKIPS: usize = 32;

/// Parses what it can of the text. Returns the first error, and what the file leaves out. That is all of the text when
/// nothing in the file is certain: its braces do not match, or too much is broken. The spans in the file are those of
/// the text.
pub(crate) fn recover(file: u32, text: &str) -> (File, Option<Diag>, Vec<Span>) {
    let all = Span { file, start: 0, end: text.len() as u32 };
    let mut left = text.to_owned();
    let mut first = None;
    let mut skipped: Vec<Span> = vec![];
    for _ in 0..MAX_SKIPS {
        let error = match parse(file, &left) {
            Ok(parsed) => {
                let parts = skipped.iter().map(|s| &text[s.start as usize..s.end as usize]);
                if parts.map(open_braces).sum::<isize>() != 0 {
                    skipped.push(all);
                }
                return (parsed, first, skipped);
            }
            Err(error) => error,
        };
        let part = broken_part(file, &left, error.span.start as usize);
        first.get_or_insert(error);
        if left[part.clone()].trim().is_empty() {
            break;
        }
        // Bytes and not characters, so that nothing after them moves.
        let blank = left[part.clone()].bytes().map(|b| if b == b'\n' { '\n' } else { ' ' }).collect::<String>();
        left.replace_range(part.clone(), &blank);
        skipped.push(Span { file, start: part.start as u32, end: part.end as u32 });
    }
    (File::default(), first, vec![all])
}

/// How many more `{` than `}` a part of a text has.
pub(crate) fn open_braces(part: &str) -> isize {
    let (tokens, _) = lex(0, part);
    tokens.iter().fold(0, |open, token| match token.tok {
        Tok::Punct(Punct::LBrace) => open + 1,
        Tok::Punct(Punct::RBrace) => open - 1,
        _ => open,
    })
}

/// The identifiers in a part of a text.
pub(in crate::lang) fn identifiers(text: &str) -> Vec<&str> {
    let (tokens, _) = lex(0, text);
    let names = tokens.iter().filter(|t| t.tok == Tok::Ident);
    names.map(|t| &text[t.span.start as usize..t.span.end as usize]).collect()
}

/// The part of the statement or declaration around `at` that the parser cannot read: what stands before `at`, or from
/// there to its end if nothing does.
fn broken_part(file: u32, text: &str, at: usize) -> Range<usize> {
    let (tokens, lex_error) = lex(file, text);
    let start = |i: usize| tokens[i].span.start as usize;
    let error = tokens.partition_point(|t| (t.span.end as usize) <= at).min(tokens.len() - 1);
    let first = statement_start(&tokens, error);
    if tokens[error].tok == Tok::End && lex_error.is_some() {
        // The lexer stopped at a character or an open string. The next line may be fine.
        let line = text[start(error)..].find('\n').map_or(text.len(), |n| start(error) + n);
        return start(first)..line;
    }
    if first < error {
        return start(first)..start(error);
    }
    start(error)..tokens[statement_end(&tokens, error)].span.end as usize
}

/// The first token after the last `;`, `{` or `}` before token `i`, outside parentheses.
pub(super) fn statement_start(tokens: &[Token], i: usize) -> usize {
    let mut depth = 0usize;
    for (k, token) in tokens[..i].iter().enumerate().rev() {
        match &token.tok {
            Tok::Punct(Punct::RParen | Punct::RBracket) => depth += 1,
            Tok::Punct(Punct::LParen | Punct::LBracket) => depth = depth.saturating_sub(1),
            // The names of an import are no block.
            Tok::Punct(Punct::LBrace) if k > 0 && tokens[k - 1].tok == Tok::Keyword(Keyword::Import) => {}
            Tok::Punct(Punct::Semi | Punct::LBrace | Punct::RBrace) if depth == 0 => return k + 1,
            _ => {}
        }
    }
    0
}

/// The last token of the statement that token `i` is in: a `;`, the end of a block, or what stands before the end of
/// the block around it.
fn statement_end(tokens: &[Token], i: usize) -> usize {
    let mut depth = 0usize;
    for (k, token) in tokens.iter().enumerate().skip(i) {
        match &token.tok {
            Tok::Punct(Punct::LBrace) => depth += 1,
            Tok::Punct(Punct::RBrace) if depth <= 1 => return if depth == 0 && k > i { k - 1 } else { k },
            Tok::Punct(Punct::RBrace) => depth -= 1,
            Tok::Punct(Punct::Semi) if depth == 0 => return k,
            _ => {}
        }
    }
    tokens.len() - 1
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::ast::Decl;

    /// The names of the functions that are left, and the texts that are not.
    fn left(text: &str) -> (Vec<String>, Vec<&str>) {
        let (file, error, skipped) = recover(0, text);
        assert_eq!(error, parse(0, text).err());
        let name = |d: &Decl| match d {
            Decl::Fn(f) => f.name.text.clone(),
            _ => panic!("only functions here"),
        };
        let skipped = skipped.iter().map(|s| &text[s.start as usize..s.end as usize]).collect();
        (file.decls.iter().map(name).collect(), skipped)
    }

    #[test]
    fn leaves_out_only_the_broken_statement() {
        for (broken, skipped) in [
            ("let é = b.\n    ", vec!["let é = b."]),
            ("let x = b.", vec!["let x = b.\n"]),
            ("let x = b + ;", vec!["let x = b + ", ";"]),
            ("if (b.) { return 1; }", vec!["if (b.", ") { return 1; }"]),
            ("foo(\"open);", vec!["foo(\"open);"]),
        ] {
            let text = format!("fn a(b: uint8) -> uint8 {{ {broken}\nreturn b; }}\nfn c() {{ }}");
            assert_eq!(left(&text), (vec!["a".to_owned(), "c".to_owned()], skipped), "{broken}");
        }
    }

    #[test]
    fn leaves_out_a_broken_declaration() {
        let (names, skipped) = left("fn a() { }\nfn b(x: ) -> bool { return true; }\nfn c() { }");
        assert_eq!(names, ["a", "c"]);
        assert_eq!(skipped, ["fn b(x: ", ") -> bool { return true; }"]);
    }

    /// Nothing says where `a` ends, so nothing after it is certain. The search must still end.
    #[test]
    fn gives_up_on_text_out_of_balance() {
        let text = "fn a() { if (true) { \nfn b() { }\nfn c() { }";
        let (names, _) = left(text);
        assert!(!names.contains(&"b".to_owned()), "{names:?}");
        let many = "@\n".repeat(MAX_SKIPS + 1);
        assert_eq!(left(&many), (vec![], vec![many.as_str()]));
    }

    #[test]
    fn lists_the_identifiers_of_a_part() {
        assert_eq!(identifiers("let fee: uint8 = Fees.share(a) + \"x\""), ["fee", "Fees", "share", "a"]);
    }
}
