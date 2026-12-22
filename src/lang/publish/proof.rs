//! The `proof` of a program's manifest: what a build may record there, and what a reader accepts.

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use crate::artifacts::{self, PROVED, Recorded};
use crate::guard;
use crate::lang::ir::Program;
use crate::mir::analysis;
use crate::mir::export::Export;

/// The `proof.status` of a program that declares no items: there was nothing to prove, and nothing is proved.
pub const UNPROVED: &str = "unproved";
/// The `proof.status` of a program built from a saved export, whose proofs weren't checked.
pub const UNCHECKED: &str = "unchecked";

/// The `proof` of a program without items.
pub fn no_items_proof() -> Value {
    json!({ "status": UNPROVED, "note": "the program declares no Rattle items, and its own functions have no proof" })
}

/// The `proof` of a program built from a saved export.
pub fn unchecked_proof() -> Value {
    json!({ "status": UNCHECKED, "note": "built from a saved MIR export; no Rattle proof was checked" })
}

/// Fails unless `proof` is exactly what a build of this program records. `export` must be valid, or this may panic: only
/// a valid function has a model. The digests of proof files can only be checked for their form, because the files are
/// not published. So a `proved` status that passes is a record of a proof, not a proof.
pub(super) fn check(proof: &Value, program: &Program, export: Option<&Export>) -> Result<()> {
    let status = proof["status"].as_str().unwrap_or_default();
    let expected = match export {
        None => {
            ensure!(status == UNPROVED, "`proof.status` is `{status}`, but the program declares no items to prove");
            no_items_proof()
        }
        Some(_) if status == UNCHECKED => unchecked_proof(),
        Some(export) => {
            let items: Vec<&str> = program.items.iter().map(|i| i.name.as_str()).collect();
            ensure!(status == PROVED, "`proof.status` is `{status}`, but the program declares {}", items.join(", "));
            proved(proof, export)?
        }
    };
    for part in ["crate", "guard"] {
        ensure!(proof[part] == expected[part], "`proof.{part}` is not a record of the items in mir.txt");
    }
    ensure!(*proof == expected, "`proof` is not what a build with status `{status}` records");
    Ok(())
}

/// The record of a checked build of `export`, with the labels and digests that only `proof` holds taken from it.
fn proved(proof: &Value, export: &Export) -> Result<Value> {
    let recorded = |pointer: &str, target: String, file: String| -> Result<Recorded> {
        let sha256 = proof.pointer(pointer).and_then(Value::as_str).filter(|s| is_digest(s));
        let sha256 = sha256.with_context(|| format!("`proof{}` is not a SHA-256", pointer.replace('/', ".")))?;
        Ok(Recorded { target, file, sha256: sha256.to_owned() })
    };
    let label = |pointer: &str| -> Result<(&str, &str)> {
        let label = proof.pointer(pointer).and_then(Value::as_str).unwrap_or_default();
        split_label(label).with_context(|| format!("`proof{}` is not a target's label", pointer.replace('/', ".")))
    };
    let (package, _) = label("/crate/target")?;
    let (harness_package, harness) = label("/crate/harness/target")?;
    let krate = &export.crate_name;
    let evm = format!("//{package}:evm");
    let harness_target = format!("//{harness_package}:{harness}");
    let guards: Vec<Value> = export
        .functions
        .iter()
        .map(|f| Ok(guard::manifest_entry(f, &analysis::model(f, &export.functions)?)))
        .collect::<Result<_>>()?;
    let guard =
        recorded("/guard/sha256", format!("//gen/{krate}_evm_guard:proved"), format!("{krate}_evm_guard.typing"))?;
    let crate_proof = artifacts::crate_proof(
        &recorded("/crate/sha256", evm.clone(), format!("{krate}.typing"))?,
        &recorded("/crate/verified_mir/sha256", evm, "evm.verified.mir".to_owned())?,
        &recorded("/crate/harness/sha256", harness_target, format!("{harness}.typing"))?,
    );
    Ok(artifacts::proved_record(crate_proof, &guard, guards))
}

/// Whether `s` is a SHA-256 in lowercase hex.
pub(super) fn is_digest(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// The package and name of a label `//<package>:<name>` in the main repository.
pub(super) fn split_label(label: &str) -> Option<(&str, &str)> {
    let plain = |s: &str| {
        !s.is_empty() && s != "." && s != ".." && s.bytes().all(|b| b.is_ascii_alphanumeric() || b"_-.".contains(&b))
    };
    let (package, name) = label.strip_prefix("//")?.split_once(':')?;
    (package.split('/').all(plain) && plain(name)).then_some((package, name))
}
