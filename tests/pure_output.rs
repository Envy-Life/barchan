//! Pins the pure (wrapper-less) output byte for byte. RFC 0005 proves properties of these exact runtimes, so
//! the shared dispatch refactor of RFC 0002 must leave them unchanged. `BARCHAN_BLESS=1` rewrites the
//! snapshots; only do that for a deliberate, reviewed change to the pure output.

mod common;

use barchan::codegen;
use barchan::mir::export;
use barchan::mir::validate::validate;
use barchan::tools::solc::Profile;

use common::{snapshot, text};

#[test]
fn pure_output_is_unchanged() {
    for name in ["counter", "add_two", "steps", "real-counter"] {
        let e = export::parse(&text(name)).unwrap();
        for f in &e.functions {
            validate(f).unwrap();
        }
        // The path `build` and `translate` take for a crate without EVM.json.
        let (abi, yul) = codegen::contract(&e, None, Profile::Default).unwrap();
        snapshot(&format!("tests/fixtures/pure/{name}.yul"), &yul);
        snapshot(
            &format!("tests/fixtures/pure/{name}.abi.json"),
            &(serde_json::to_string_pretty(&abi.json()).unwrap() + "\n"),
        );
    }
}
