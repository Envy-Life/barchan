//! Rattle MIR as the translator sees it: the typed IR, the export reader, the subset check, the interpreter
//! and the domain analysis.

pub mod analysis;
pub mod export;
pub mod interp;
pub mod ir;
pub mod validate;
