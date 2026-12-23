//! RFC 0030: contracts written as programs in `.barchan` files.
//!
//! `docs/language.md` defines the language. The stages, in order:
//!
//! 1. `load` reads the root file and its imports, and `syntax` parses each into an `ast::File`.
//! 2. `check` resolves names, types and inheritance into an `ir::Program`.
//! 3. `yul` lowers the program, with the proved functions of a MIR export, to one Yul object.
//!
//! `interp` runs an `ir::Program` on the host. It shares no arithmetic with `yul`, so the two check each other.

pub mod ast;
pub mod check;
pub mod interp;
pub mod ir;
pub mod layout;
pub mod load;
pub mod project;
pub mod publish;
pub mod source;
pub mod syntax;
pub mod yul;

/// The root file's name, in the crate's directory.
pub const FILE: &str = "contract.barchan";
