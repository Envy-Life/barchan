//! Pins the pure (wrapper-less) output byte for byte. RFC 0005 proves properties of these exact runtimes, so
//! the shared dispatch refactor of RFC 0002 must leave them unchanged. `RATTLE_EVM_BLESS=1` rewrites the
//! snapshots; only do that for a deliberate, reviewed change to the pure output.

use std::path::{Path, PathBuf};

use rattle_evm::codegen;
use rattle_evm::mir::export;
use rattle_evm::mir::validate::validate;

fn path(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures").join(rel)
}

fn check(snapshot: &str, actual: &str) {
    let file = path(&format!("pure/{snapshot}"));
    if std::env::var_os("RATTLE_EVM_BLESS").is_some() {
        std::fs::write(&file, actual).unwrap();
    }
    let expected = std::fs::read_to_string(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    assert!(expected == actual, "{snapshot} changed:\n{actual}");
}

#[test]
fn pure_output_is_unchanged() {
    for name in ["counter", "add_two", "steps", "real-counter"] {
        let e = export::parse(&std::fs::read_to_string(path(&format!("{name}.txt"))).unwrap()).unwrap();
        for f in &e.functions {
            validate(f).unwrap();
        }
        // The path `build` and `translate` take for a crate without EVM.json.
        let (abi, yul) = codegen::contract(&e, None).unwrap();
        check(&format!("{name}.yul"), &yul);
        check(&format!("{name}.abi.json"), &(serde_json::to_string_pretty(&abi.json()).unwrap() + "\n"));
    }
}
