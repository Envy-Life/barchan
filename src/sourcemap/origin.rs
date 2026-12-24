//! What each piece of generated Yul was written for.
//!
//! The generators know why they write a statement or call. For a source map they say so in a solc location comment
//! before it, whose range is only the number of an `Origin` in a table (`Marks`). solc copies the range to each
//! instruction it makes, so an instruction leads to exactly one origin and nothing is inferred from positions. solc
//! never compares the range with a text, and the comments change no bytecode, which `sourcemap::map_code` checks.

use std::cell::RefCell;

use crate::lang::source::Span;

/// Why the generator wrote some Yul, and what the author wrote that asked for it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Origin {
    pub role: Role,
    pub precision: Precision,
    /// In the files of the map. For generated code, the declaration that it serves, if one does.
    pub span: Option<Span>,
}

/// How exactly an origin answers which source an instruction comes from.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Precision {
    /// The span is the expression that this code computes.
    Expression,
    /// The span is the statement that this code runs.
    Statement,
    /// The span only declares the function that this code belongs to.
    Declaration,
    /// The compiler's own code: dispatch, decoding, creation. The span, if any, is the declaration that needs it.
    Generated,
    /// A helper that several places call. Only the call tells which one asked for it.
    Shared,
    /// The span is a line of the published Yul, because the build names no source.
    Yul,
}

impl Origin {
    /// Code that belongs to no source.
    pub const NOWHERE: Origin = Origin { role: Role::Compute, precision: Precision::Generated, span: None };
}

impl Precision {
    pub fn name(self) -> &'static str {
        match self {
            Precision::Expression => "expression",
            Precision::Statement => "statement",
            Precision::Declaration => "declaration",
            Precision::Generated => "generated",
            Precision::Shared => "shared",
            Precision::Yul => "yul",
        }
    }
}

/// What a piece of Yul does. The debugger names a failure by the role of the check that reverted.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Role {
    /// Selector dispatch, including the revert for an unknown selector.
    Dispatch,
    /// Rejects value sent to code that takes none.
    CallValue,
    /// Rejects calldata, or constructor arguments, of the wrong length.
    ArgumentLength,
    /// Decodes an argument and rejects one that is not a value of its type.
    ArgumentDecoding,
    /// Decodes a `bytes` value and rejects one that does not hold the asked types.
    Decoding,
    /// Rejects an operation whose result does not fit its type.
    Arithmetic,
    /// Rejects a zero divisor.
    Divisor,
    Require,
    Assert,
    /// An explicit `revert`.
    Revert,
    /// Rejects a stored word that is not a value of its type.
    StoredValue,
    /// Rejects a call target without code.
    ExternalCode,
    /// Calls another contract and rejects its failure.
    ExternalCall,
    /// Rejects return data that does not hold the declared results.
    ExternalResult,
    /// Creates a contract and rejects its failure.
    Create,
    /// Installs the runtime.
    Install,
    /// A shared helper. Its name tells what it checks.
    Helper,
    /// Anything else: it computes, stores, logs or returns.
    Compute,
}

/// The origins of one generated Yul text, in the order of its comments.
#[derive(Debug, Default)]
pub struct Marks(RefCell<Vec<Origin>>);

impl Marks {
    fn add(&self, origin: Origin) -> usize {
        let mut all = self.0.borrow_mut();
        all.push(origin);
        all.len() - 1
    }

    /// A line that maps the Yul after it to `origin`.
    pub fn line(&self, origin: Origin) -> String {
        let id = self.add(origin);
        format!("/// @src 0:{id}:{}", id + 1)
    }

    /// `line`, for the middle of a line. It ends with a space.
    pub fn inline(&self, origin: Origin) -> String {
        let id = self.add(origin);
        format!("/** @src 0:{id}:{} */ ", id + 1)
    }

    pub fn into_origins(self) -> Vec<Origin> {
        self.0.into_inner()
    }
}

/// The comment before each object, from which solc reads its list of source files. `file` is solc's own input: only
/// an input has a number.
pub fn use_source(file: &str) -> String {
    format!("/// @use-src 0:\"{file}\"")
}

/// Lines of Yul under construction, each after its mark when a map is wanted.
pub struct Lines<'m> {
    marks: Option<&'m Marks>,
    place: (Precision, Option<Span>),
    lines: Vec<String>,
}

impl<'m> Lines<'m> {
    /// Lines of generated code, until `at` says otherwise.
    pub fn new(marks: Option<&'m Marks>) -> Lines<'m> {
        Lines { marks, place: (Precision::Generated, None), lines: vec![] }
    }

    /// No lines yet, for the same map.
    pub fn fresh(&self) -> Lines<'m> {
        Lines::new(self.marks)
    }

    /// The lines that follow come from `span`.
    pub fn at(&mut self, precision: Precision, span: Option<Span>) {
        self.place = (precision, span);
    }

    /// A line at `depth`, which does `role`.
    pub fn put(&mut self, depth: usize, role: Role, text: impl AsRef<str>) {
        let (precision, span) = self.place;
        self.lines.extend(self.marks.map(|m| m.line(Origin { role, precision, span })));
        self.lines.push(format!("{:indent$}{}", "", text.as_ref(), indent = 4 * depth));
    }

    /// Lines that need no mark, or have theirs.
    pub fn extend(&mut self, lines: impl IntoIterator<Item = String>) {
        self.lines.extend(lines);
    }

    pub fn into_lines(self) -> Vec<String> {
        self.lines
    }
}
