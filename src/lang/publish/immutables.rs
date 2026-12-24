//! Immutables in the bytecode: where they are, and what a deployed contract holds there.
//!
//! `runtime.hex` has zeros in those places, and the creation code fills them in. So deployed code equals `runtime.hex`
//! only apart from them, and whatever compares the two has to say what it found there.

use anyhow::{Result, ensure};
use num_bigint::BigUint;
use serde_json::{Value, json};

use super::describe::spelled;
use crate::lang::interp;
use crate::lang::ir::{Immutable, Program};
use crate::tools::solc::{ImmutableReferences, immutable_references};

/// The key in `build.json`, which an artifact also has.
pub const REFERENCES: &str = "immutableReferences";

/// Reads the places that `json` gives for the immutables of `program` in `runtime`. Only solc can tell whether they are
/// the right ones.
pub(super) fn parse_references(program: &Program, json: &Value, runtime: &[u8]) -> Result<ImmutableReferences> {
    let has = |n: usize| if n == 0 { "has no immutables" } else { "has immutables" };
    ensure!(
        json.is_null() == program.immutables.is_empty(),
        "build.json: `{REFERENCES}` is {}, but the program {}",
        if json.is_null() { "absent" } else { "present" },
        has(program.immutables.len())
    );
    let references = immutable_references(json, runtime)?;
    let known = |name: &String| program.immutables.iter().any(|i| i.qualified_name() == *name);
    if let Some(name) = references.keys().find(|name| !known(name)) {
        anyhow::bail!("build.json: `{REFERENCES}` has `{name}`, which is no immutable of the program");
    }
    Ok(references)
}

/// What deployed code holds for one immutable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Installed {
    /// `Contract.name`.
    pub name: String,
    pub ty: String,
    /// The word in each of its places, in the order of the code. Empty for an immutable that the runtime never reads.
    pub words: Vec<[u8; 32]>,
    /// Whether the places agree on one value of its type, as they do in all code that the creation code installs.
    pub valid: bool,
}

impl Installed {
    /// The value in the deployed code, or `None` if the code does not hold it.
    pub fn json(&self) -> Value {
        let hex = |w: &[u8; 32]| format!("0x{}", hex::encode(w));
        json!({ "name": self.name, "type": self.ty, "value": self.words.first().map(hex) })
    }

    /// The name and the value, as a number for a number.
    pub fn line(&self) -> String {
        let value = match self.words.first() {
            None => "not in the runtime".to_owned(),
            Some(w) if self.ty.starts_with("uint") => BigUint::from_bytes_be(w).to_string(),
            Some(w) => format!("0x{}", hex::encode(w)),
        };
        format!("{}: {} = {value}", self.name, self.ty)
    }
}

/// `code` with zeros in the places of `references`, as in `runtime.hex`. A place outside of `code` is ignored, because
/// the lengths then differ too.
pub fn blank(references: &ImmutableReferences, code: &[u8]) -> Vec<u8> {
    let mut code = code.to_vec();
    for &start in references.values().flatten() {
        if let Some(word) = code.get_mut(start..start + 32) {
            word.fill(0);
        }
    }
    code
}

/// The immutables of `program` in `code`, which must equal its runtime apart from them.
pub fn installed(program: &Program, references: &ImmutableReferences, code: &[u8]) -> Vec<Installed> {
    let one = |i: &Immutable| {
        let name = i.qualified_name();
        let places = references.get(&name).into_iter().flatten();
        let words: Vec<[u8; 32]> =
            places.map(|&start| code[start..start + 32].try_into().expect("a place is 32 bytes")).collect();
        let valid = words.iter().all(|w| *w == words[0] && interp::is_value(program, &i.ty, w));
        Installed { name, ty: spelled(program, &i.ty), words, valid }
    };
    program.immutables.iter().map(one).collect()
}
