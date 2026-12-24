//! A tolerant, span-preserving reader of Rattle source (RFC 0031).
//!
//! Rattle's MIR keeps no source positions, so tools that must point at an author's expression read the source
//! themselves. This module owns the text side only: it never decides whether a program is valid. Rattle does
//! that. A construct outside the subset below becomes `ExprKind::Unknown` or `ItemKind::Other`, so a consumer
//! that needs certainty (the source map) can decline instead of guessing.
//!
//! Every `Span` is a half-open byte range of the file that was parsed.

mod lex;
mod parse;

pub use lex::{Token, TokenKind, lex, lex_with_comments};
pub use parse::parse;

/// A half-open byte range `start..end` of one source file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }

    /// The smallest span covering `self` and `other`.
    pub fn to(self, other: Span) -> Span {
        Span { start: self.start.min(other.start), end: self.end.max(other.end) }
    }

    /// Whether the byte offset `at` touches this span, its end included, as an editor cursor does.
    pub fn touches(self, at: usize) -> bool {
        self.start <= at && at <= self.end
    }

    /// The text this span covers, or an empty string if it is not a range of `text`.
    pub fn text(self, text: &str) -> &str {
        text.get(self.start..self.end).unwrap_or("")
    }
}

/// A name and where it is written.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Name {
    pub text: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Item {
    /// The whole item, its attributes and doc comments excluded.
    pub span: Span,
    pub public: bool,
    /// The `///` comment lines above the item, markers removed.
    pub docs: Vec<String>,
    pub kind: ItemKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ItemKind {
    Fn(FnItem),
    /// `mod name;` (`items` is `None`) or `mod name { ... }`.
    Mod {
        name: Name,
        items: Option<Vec<Item>>,
    },
    /// One imported path, with the name it binds. `use a::{b, c as d}` yields one item each.
    Use {
        path: Vec<Name>,
        alias: Name,
    },
    Const {
        name: Name,
        value: Option<Expr>,
    },
    /// Anything else: a struct, an impl, a macro, or text that does not parse.
    Other {
        name: Option<Name>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnItem {
    pub name: Name,
    pub params: Vec<Param>,
    /// The result type as written, or `None` for unit.
    pub result: Option<Span>,
    pub clauses: Vec<Clause>,
    pub body: Option<Block>,
    /// `fn` through the end of the result type: what an editor shows as the signature.
    pub signature: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub name: Name,
    pub ty: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClauseKind {
    Requires,
    Ensures,
}

/// A `requires { ... }` or `ensures { ... }` clause. Its proposition is AnTT, which this module does not read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Clause {
    pub kind: ClauseKind,
    /// `sum` in `ensures sum { ... }`.
    pub name: Option<Name>,
    pub span: Span,
    /// The proposition between the braces, trimmed.
    pub proposition: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Block {
    pub span: Span,
    pub stmts: Vec<Stmt>,
    /// The expression without a `;` that the block evaluates to.
    pub tail: Option<Box<Expr>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stmt {
    pub span: Span,
    pub kind: StmtKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StmtKind {
    /// `let <pattern> = <value>;`. `names` are the bindings in order; `_` binds nothing and is omitted.
    Let {
        names: Vec<Name>,
        value: Option<Expr>,
    },
    Expr(Expr),
    /// `name! { ... }` in statement position, such as `prove!`, which emits no MIR.
    Macro {
        name: Name,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Expr {
    /// Parentheses around the expression are part of its span.
    pub span: Span,
    pub kind: ExprKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExprKind {
    Int(u128),
    Bool(bool),
    /// `x` or `math::scale`.
    Path(Vec<Name>),
    Binary {
        op: BinaryOp,
        op_span: Span,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Call {
        callee: Vec<Name>,
        args: Vec<Expr>,
    },
    If {
        test: Box<Expr>,
        then_block: Block,
        else_branch: Option<Box<Expr>>,
    },
    Tuple(Vec<Expr>),
    /// `pair.0` or `value.name`.
    Field {
        base: Box<Expr>,
        field: Name,
    },
    Block(Block),
    Return(Option<Box<Expr>>),
    /// Valid or not, a form this reader does not model. No operation may be inferred from it.
    Unknown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Lt,
    Gt,
    Le,
    Ge,
    Eq,
    Ne,
    And,
    Or,
}

/// Converts byte offsets of one text to 1-based lines and columns. Columns count characters, as Rattle's and
/// `CONTRACT`'s diagnostics do; `utf16_column` gives the 0-based UTF-16 column that editors use.
#[derive(Debug, Clone)]
pub struct LineIndex<'t> {
    text: &'t str,
    starts: Vec<usize>,
}

impl<'t> LineIndex<'t> {
    pub fn new(text: &'t str) -> Self {
        let starts = std::iter::once(0).chain(text.match_indices('\n').map(|(i, _)| i + 1)).collect();
        Self { text, starts }
    }

    /// The 0-based line holding `offset`, and the text from that line's start to `offset`.
    fn split(&self, offset: usize) -> (usize, &'t str) {
        let mut offset = offset.min(self.text.len());
        while !self.text.is_char_boundary(offset) {
            offset -= 1;
        }
        let line = self.starts.partition_point(|s| *s <= offset) - 1;
        (line, &self.text[self.starts[line]..offset])
    }

    /// The 1-based line and character column of `offset`.
    pub fn line_column(&self, offset: usize) -> (usize, usize) {
        let (line, before) = self.split(offset);
        (line + 1, before.chars().count() + 1)
    }

    /// The 0-based line and UTF-16 column of `offset`.
    pub fn utf16_position(&self, offset: usize) -> (usize, usize) {
        let (line, before) = self.split(offset);
        (line, before.encode_utf16().count())
    }

    /// The 1-based line without the whitespace around it.
    pub fn line(&self, line: usize) -> Option<Span> {
        let start = *self.starts.get(line.checked_sub(1)?)?;
        let text = self.text[start..].lines().next().unwrap_or("");
        let start = start + text.len() - text.trim_start().len();
        Some(Span::new(start, start + text.trim().len()))
    }

    /// The byte offset of the 1-based line and character column, clamped to the line's end.
    pub fn offset(&self, line: usize, column: usize) -> Option<usize> {
        self.locate(line.checked_sub(1)?, column.checked_sub(1)?, |_| 1)
    }

    /// The byte offset of the 0-based line and UTF-16 column, clamped to the line's end.
    pub fn offset_utf16(&self, line: usize, column: usize) -> Option<usize> {
        self.locate(line, column, char::len_utf16)
    }

    fn locate(&self, line: usize, column: usize, width: impl Fn(char) -> usize) -> Option<usize> {
        let start = *self.starts.get(line)?;
        let mut left = column;
        for (i, c) in self.text[start..].char_indices() {
            if left == 0 || c == '\n' {
                return Some(start + i);
            }
            left = left.saturating_sub(width(c));
        }
        Some(self.text.len())
    }
}
