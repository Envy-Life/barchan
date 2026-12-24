//! RFC 0030: contracts written as programs in `.barchan` files.
//!
//! `docs/language.md` defines the language. The stages, in order:
//!
//! 1. `load` reads the root file and its imports, and `syntax` parses each into an `ast::File`.
//! 2. `check` resolves names, types and inheritance into an `ir::Program`.
//! 3. `yul` lowers the program, with the proved functions of a MIR export, to one Yul object.
//!
//! `analysis` runs the first two on unfinished text, for editors.
//!
//! `interp` runs an `ir::Program` on the host. It shares no arithmetic with `yul`, so the two check each other.

use std::thread;

pub mod analysis;
pub mod ast;
pub mod check;
mod format;
pub mod interp;
pub mod ir;
pub mod layout;
pub mod load;
pub mod project;
pub mod publish;
pub mod source;
pub mod syntax;
pub mod yul;

pub use format::format;

/// The root file's name, in the crate's directory.
pub const FILE: &str = "contract.barchan";

/// The parser and the checker recurse over expressions, blocks, types and chains of constants. `syntax` and
/// `check::types` limit how deep each goes, and this much stack holds the deepest of them in any build. The system
/// commits only the pages that are used.
const DEEP_STACK: usize = 256 << 20;

/// Runs `f` on a thread with `DEEP_STACK`, so that no program overflows the caller's stack. The error says why the
/// system started no thread.
fn on_deep_stack<T: Send>(f: impl FnOnce() -> T + Send) -> Result<T, String> {
    thread::scope(|scope| match thread::Builder::new().stack_size(DEEP_STACK).spawn_scoped(scope, f) {
        Ok(thread) => Ok(thread.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic))),
        Err(e) => Err(format!("cannot start a thread to read the program: {e}")),
    })
}
