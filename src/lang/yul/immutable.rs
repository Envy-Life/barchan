//! Immutables: words of the deployed code.
//!
//! The creation code keeps them in the first words of memory for frames, where they start as zero. When the constructor
//! is done, it copies the runtime to memory and puts each word into its places there. Only a constructor assigns one, but
//! a function may read one both during creation and later. So a read is a call of a helper, whose text differs between
//! the two code blocks.

use super::MEMORY_START;
use super::ops::Helpers;
use super::tree::{S, Y, run};
use crate::lang::ir::Program;

/// The first byte of memory that the creation code of `p` has for frames.
pub fn memory_end(p: &Program) -> usize {
    MEMORY_START + 32 * p.immutables.len()
}

/// Where the creation code keeps immutable `i`.
fn word(i: usize) -> Y {
    Y::num(MEMORY_START).offset(i)
}

fn reader(i: usize) -> String {
    format!("immutable_{i}")
}

/// The immutable's value, in either code block.
pub fn read(i: usize) -> Y {
    Y::call(reader(i), [])
}

/// Whether the function `name` reads an immutable. It makes no call and reads no memory above `memory_end`.
pub fn is_read(name: &str) -> bool {
    name.strip_prefix("immutable_").is_some_and(|i| !i.is_empty() && i.bytes().all(|b| b.is_ascii_digit()))
}

/// Assigns the immutable, in the creation code.
pub fn assign(i: usize, y: Y) -> S {
    run("mstore", [word(i), y])
}

/// The immutable's name as an argument in Yul.
fn name(p: &Program, i: usize) -> Y {
    Y::Num(format!("\"{}\"", p.immutables[i].qualified_name()))
}

/// Defines the reads for the runtime, or for the creation code.
pub fn define_reads(p: &Program, helpers: &mut Helpers, in_runtime: bool) {
    for i in 0..p.immutables.len() {
        let value = if in_runtime { Y::call("loadimmutable", [name(p, i)]) } else { Y::load(word(i)) };
        helpers.0.insert(reader(i), format!("function {}() -> r {{\n    r := {value}\n}}", reader(i)));
    }
}

/// Puts each immutable into the runtime at `runtime` in memory. solc ignores one that the runtime never reads.
pub fn install(p: &Program, runtime: &Y) -> impl Iterator<Item = S> {
    let set = |i| run("setimmutable", [runtime.clone(), name(p, i), Y::load(word(i))]);
    (0..p.immutables.len()).map(set)
}
