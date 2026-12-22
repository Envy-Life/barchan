//! Program sources, positions in them, and the error that names a position.

use std::fmt;

/// A byte range in one source file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Span {
    /// The file's index in `Sources::files`.
    pub file: u32,
    /// The first byte.
    pub start: u32,
    /// The byte after the last one.
    pub end: u32,
}

impl Span {
    /// The range from the start of `self` to the end of `other`, in the same file.
    pub fn to(self, other: Span) -> Span {
        debug_assert_eq!(self.file, other.file);
        Span { file: self.file, start: self.start, end: other.end }
    }
}

/// One source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceFile {
    /// The file's path relative to the root file's directory, `/`-separated and normalized, e.g.
    /// `../policy/owned.barchan`. It identifies the file in diagnostics, manifests and published sources.
    pub path: String,
    pub text: String,
}

/// Every file of a program. The root file is first, and the others follow in first-import order.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Sources {
    pub files: Vec<SourceFile>,
    /// Other normalized paths by which an import names a file, each with that file's `path`. Only a path that leaves
    /// the root directory and enters it again by name needs one, so this is almost always empty.
    pub aliases: Vec<(String, String)>,
}

impl Sources {
    pub fn file(&self, span: Span) -> &SourceFile {
        &self.files[span.file as usize]
    }

    /// The source text that `span` covers.
    pub fn text(&self, span: Span) -> &str {
        &self.file(span).text[span.start as usize..span.end as usize]
    }

    /// The line and column of the span's start, both from 1. The column counts characters.
    pub fn line_col(&self, span: Span) -> (usize, usize) {
        let before = &self.file(span).text[..span.start as usize];
        let line_start = before.rfind('\n').map_or(0, |i| i + 1);
        (before.matches('\n').count() + 1, before[line_start..].chars().count() + 1)
    }

    /// Resolves the diagnostic's positions into an error that can outlive these sources.
    pub fn error(&self, diag: Diag) -> LangError {
        let place = |span| {
            let (line, column) = self.line_col(span);
            Place { path: self.file(span).path.clone(), line, column }
        };
        LangError {
            at: place(diag.span),
            message: diag.message,
            notes: diag.notes.into_iter().map(|(span, text)| (place(span), text)).collect(),
        }
    }
}

/// A failure at a position, before its position is resolved.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diag {
    /// The source that must change.
    pub span: Span,
    pub message: String,
    /// Other positions that explain the failure, such as the conflicting declaration.
    pub notes: Vec<(Span, String)>,
}

impl Diag {
    pub fn new(span: Span, message: impl Into<String>) -> Diag {
        Diag { span, message: message.into(), notes: vec![] }
    }

    #[must_use]
    pub fn note(mut self, span: Span, text: impl Into<String>) -> Diag {
        self.notes.push((span, text.into()));
        self
    }
}

/// A resolved position.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Place {
    pub path: String,
    pub line: usize,
    pub column: usize,
}

impl fmt::Display for Place {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}:{}", self.path, self.line, self.column)
    }
}

/// A program that does not compile. `path:line:col: message`, then one indented line per note.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LangError {
    pub at: Place,
    pub message: String,
    pub notes: Vec<(Place, String)>,
}

impl fmt::Display for LangError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.at, self.message)?;
        for (at, text) in &self.notes {
            write!(f, "\n  {at}: {text}")?;
        }
        Ok(())
    }
}

impl std::error::Error for LangError {}
