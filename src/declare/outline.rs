//! RFC 0031: the names in a `CONTRACT` file for an editor, read even while the file does not parse.
//!
//! `syntax` stops at the first error, which is right for a build and useless while an author types. This reader
//! only looks at words and brackets. It never decides whether the file is valid.

use crate::syntax::{Name, Span};

/// What a declaration declares.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum DeclKind {
    Item,
    Extern,
    Storage,
    Event,
    Endpoint,
    Constructor,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct OutlineDecl {
    pub(crate) kind: DeclKind,
    pub(crate) name: Name,
    /// From the keyword through the last word before the next declaration.
    pub(crate) span: Span,
    /// The declaration without its body.
    pub(crate) signature: Span,
}

/// The words, symbols and declarations of a file.
pub(crate) struct Outline {
    /// Each word or one-character symbol outside comments.
    pub(crate) words: Vec<Name>,
    pub(crate) decls: Vec<OutlineDecl>,
}

/// The keyword that starts each kind of declaration.
fn decl_kind(word: &str) -> Option<DeclKind> {
    Some(match word {
        "item" => DeclKind::Item,
        "extern" => DeclKind::Extern,
        "storage" => DeclKind::Storage,
        "event" => DeclKind::Event,
        "pure" | "view" | "nonpayable" => DeclKind::Endpoint,
        "constructor" => DeclKind::Constructor,
        _ => return None,
    })
}

fn is_name(word: &str) -> bool {
    word.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
}

impl Outline {
    pub(crate) fn read(text: &str) -> Self {
        let words = words(text);
        // Declaration keywords are reserved, so each occurrence starts a declaration.
        let starts: Vec<usize> = (0..words.len()).filter(|i| decl_kind(&words[*i].text).is_some()).collect();
        let decls = starts
            .iter()
            .enumerate()
            .filter_map(|(n, &at)| {
                let kind = decl_kind(&words[at].text)?;
                let own = &words[at..starts.get(n + 1).copied().unwrap_or(words.len())];
                let name = if kind == DeclKind::Constructor { &own[0] } else { own.get(1)? };
                let brace = own.iter().position(|w| w.text == "{").unwrap_or(own.len());
                let start = own[0].span;
                is_name(&name.text).then(|| OutlineDecl {
                    kind,
                    name: name.clone(),
                    span: start.to(own[own.len() - 1].span),
                    signature: start.to(own[brace.max(1) - 1].span),
                })
            })
            .collect();
        Self { words, decls }
    }

    pub(crate) fn decl(&self, name: &str) -> Option<&OutlineDecl> {
        self.decls.iter().find(|d| d.kind != DeclKind::Endpoint && d.name.text == name)
    }

    /// The declaration whose text holds `at`.
    pub(crate) fn decl_at(&self, at: usize) -> Option<&OutlineDecl> {
        self.decls.iter().rev().find(|d| d.span.start <= at)
    }

    /// The parameters and `let` names in scope at `at`, outermost first.
    pub(crate) fn locals(&self, at: usize) -> Vec<Name> {
        let Some(decl) = self.decl_at(at) else { return vec![] };
        let mut scopes: Vec<Vec<Name>> = vec![vec![]];
        let own: Vec<&Name> =
            self.words.iter().filter(|w| w.span.start >= decl.span.start && w.span.end <= decl.span.end).collect();
        let has_locals = matches!(decl.kind, DeclKind::Endpoint | DeclKind::Constructor);
        let mut in_body = false;
        let mut binding = false;
        for (i, word) in own.iter().enumerate() {
            if in_body && word.span.start >= at {
                break;
            }
            match word.text.as_str() {
                "{" => {
                    in_body = true;
                    scopes.push(vec![]);
                }
                "}" if scopes.len() > 1 => {
                    scopes.pop();
                }
                "let" => binding = true,
                "=" => binding = false,
                name if is_name(name) => {
                    let labelled = !in_body && own.get(i + 1).is_some_and(|w| w.text == ":");
                    if has_locals && (binding || labelled) && name != "_" {
                        scopes.last_mut().expect("the outermost scope").push((*word).clone());
                    }
                }
                _ => {}
            }
        }
        scopes.concat()
    }
}

fn words(text: &str) -> Vec<Name> {
    let mut out = vec![];
    let mut at = 0;
    while let Some(c) = text[at..].chars().next() {
        let rest = &text[at..];
        let len = match c {
            '#' => {
                at += rest.find('\n').unwrap_or(rest.len());
                continue;
            }
            c if c.is_whitespace() => {
                at += c.len_utf8();
                continue;
            }
            c if c.is_ascii_alphanumeric() || c == '_' => {
                rest.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).unwrap_or(rest.len())
            }
            c => c.len_utf8(),
        };
        out.push(Name { text: rest[..len].to_owned(), span: Span::new(at, at + len) });
        at += len;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "\
item spend(uint256) -> (uint256) # item no
storage supply: uint256 @ 0
view f(a: uint256) -> (uint256) {
    let x = supply
    if x == a { let inner = spend(a) } else { let other =
    }
    return x
}
";

    fn locals(needle: &str) -> Vec<String> {
        let at = TEXT.find(needle).unwrap() + needle.len();
        Outline::read(TEXT).locals(at).into_iter().map(|n| n.text).collect()
    }

    /// `let other =` has no value, so the parser rejects this file.
    #[test]
    fn names_are_read_from_a_file_that_does_not_parse() {
        assert!(super::super::parse(TEXT).is_err());
        let outline = Outline::read(TEXT);
        let names: Vec<_> = outline.decls.iter().map(|d| (d.kind, d.name.text.as_str())).collect();
        assert_eq!(names, [(DeclKind::Item, "spend"), (DeclKind::Storage, "supply"), (DeclKind::Endpoint, "f")]);
        assert_eq!(outline.decls[2].signature.text(TEXT), "view f(a: uint256) -> (uint256)");
        assert_eq!(locals("let x = "), ["a", "x"]);
        assert_eq!(locals("spend(a"), ["a", "x", "inner"]);
        assert_eq!(locals("let other ="), ["a", "x", "other"]);
        assert_eq!(locals("return "), ["a", "x"]);
        assert_eq!(locals("item spend"), Vec::<String>::new());
    }
}
