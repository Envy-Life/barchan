//! Where the Yul of an exported Rattle function comes from: its expressions when the Rattle source is at hand and
//! lines up with the MIR, else the declaration that names the function to the contract.

use std::collections::HashMap;

use super::align::align;
use super::origin::Precision;
use super::sources::Sources;
use crate::lang::source::Span;
use crate::mir::export::Export;
use crate::mir::ir::{Function, Loc};
use crate::syntax;

/// The place of each function of an export, and of its operations.
#[derive(Debug, Default)]
pub struct Items {
    functions: HashMap<u64, Span>,
    operations: HashMap<(u64, Loc), Span>,
    /// Why some function has no expressions although there are sources.
    pub unplaced: Vec<String>,
}

impl Items {
    /// Only the declarations: `declared` gives a function's by its name.
    pub fn declared(export: &Export, declared: impl Fn(&str) -> Option<Span>) -> Items {
        let functions = export.functions.iter().filter_map(|f| Some((f.item_id, declared(f.name())?))).collect();
        Items { functions, ..Items::default() }
    }

    /// Adds the expressions of every function that `sources` defines. Its files come after `before` others in the map.
    pub fn locate(&mut self, export: &Export, sources: &Sources, before: usize) {
        for f in &export.functions {
            let Some(found) = sources.function(&f.path) else {
                self.unplaced.push(format!("{} was not found in the Rattle sources", f.qualified_name()));
                continue;
            };
            let resolve = |name: &[syntax::Name]| sources.resolve(found, name);
            let text = &sources.files[found.file].text;
            let span =
                |s: syntax::Span| Span { file: (before + found.file) as u32, start: s.start as u32, end: s.end as u32 };
            match align(f, &export.functions, found.item, text, &resolve) {
                Ok(sites) => self.operations.extend(sites.into_iter().map(|(loc, s)| ((f.item_id, loc), span(s.span)))),
                Err(e) => self.unplaced.push(format!("{} does not line up with its MIR: {e:#}", f.qualified_name())),
            }
        }
    }

    /// The place of the operation at `loc` in `f`, or of `f` itself.
    pub fn place(&self, f: &Function, loc: Option<&Loc>) -> (Precision, Option<Span>) {
        let operation = loc.and_then(|loc| self.operations.get(&(f.item_id, loc.clone())));
        match operation {
            Some(span) => (Precision::Expression, Some(*span)),
            None => (Precision::Declaration, self.functions.get(&f.item_id).copied()),
        }
    }
}
