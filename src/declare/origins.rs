//! Where each part of a resolved plan is written in its `CONTRACT` file (RFC 0029), and the labels that the plan
//! drops because only a reader or an ABI consumer uses them.
//!
//! The parser records these beside its declarations, so a source map never guesses a location from the text.
//! Everything is in the plan's order: `endpoints[i]` describes `Plan::endpoints[i]`, and a body's `steps[s]`
//! describes the step numbered `s`.

use std::collections::BTreeMap;

use crate::lang::source;

/// A half-open byte range of the `CONTRACT` file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Span {
    pub(crate) start: usize,
    pub(crate) end: usize,
}

impl Span {
    /// This span in a source map, whose first file is the `CONTRACT`.
    pub(crate) fn mapped(self) -> source::Span {
        source::Span { file: 0, start: self.start as u32, end: self.end as u32 }
    }
}

/// A parameter or event field: its label and its whole `label: type` text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Labelled {
    pub(crate) label: String,
    pub(crate) span: Span,
}

/// An endpoint's or the constructor's origins.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct BodyOrigins {
    /// The declaration up to its body, such as `view balanceOf(account: address) -> (uint256)`.
    pub(crate) head: Span,
    pub(crate) params: Vec<Labelled>,
    /// Each step's statement, by step number. An `if` spans only its condition, since its arms hold other steps.
    pub(crate) steps: Vec<Span>,
    /// The final `return`, or the head without one.
    pub(crate) end: Span,
}

/// The origins of a whole file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Origins {
    /// The whole file, for code that no single declaration explains, such as the selector switch.
    pub(crate) file: Span,
    /// Each `item` declaration, by name.
    pub(crate) items: BTreeMap<String, Span>,
    /// Each `extern` declaration, by name.
    pub(crate) externs: BTreeMap<String, Span>,
    /// Each event's field labels, in `Plan::events` order.
    pub(crate) events: Vec<Vec<String>>,
    pub(crate) constructor: Option<BodyOrigins>,
    pub(crate) endpoints: Vec<BodyOrigins>,
}
