//! RFC 0017: a crate declared in `CONTRACT` publishes the plan its former hand-written `EVM.json` spelled out,
//! byte for byte, so the ABI, Yul and bytecode are unchanged too.
//!
//! `tests/fixtures/declare/` keeps the four files as they were before the crates moved to declarations. The
//! checked builds' artifact digests, before and after, are in that directory's README.

mod common;

use std::path::Path;

use rattle_evm::codegen;
use rattle_evm::declare;
use rattle_evm::wrapper::Wrapper;

use common::{declared, load, wrapper};

const EXAMPLES: [&str; 4] = ["ledger", "ledger_alt", "token", "token_alt"];

fn legacy(name: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/declare").join(format!("{name}.json"));
    std::fs::read_to_string(path).unwrap()
}

#[test]
fn declarations_publish_the_hand_written_plans() {
    for name in EXAMPLES {
        assert_eq!(declared(name), legacy(name), "{name}");
        assert_eq!(wrapper(&declared(name)), wrapper(&legacy(name)), "{name}");
    }
}

/// The token's two layouts still lower to different code, through the roots alone.
#[test]
fn the_roots_still_distinguish_the_token_layouts() {
    let lower = |name: &str| codegen::contract(&load("token/real-token"), Some(&wrapper(&declared(name)))).unwrap();
    let ((abi, yul), (alt_abi, alt_yul)) = (lower("token"), lower("token_alt"));
    assert_eq!(abi.json(), alt_abi.json());
    assert_ne!(yul, alt_yul);
    let roots = |name: &str| match wrapper(&declared(name)) {
        Wrapper::Contract(plan) => plan.state.iter().map(|f| (f.name.clone(), f.root)).collect::<Vec<_>>(),
        other => panic!("{other:?}"),
    };
    assert_eq!(roots("token"), [("supply".into(), 0), ("balances".into(), 1), ("allowances".into(), 2)]);
    assert_eq!(roots("token_alt"), [("supply".into(), 7), ("balances".into(), 3), ("allowances".into(), 5)]);
}

/// A crate holds one configuration: declarations beside an `EVM.json` are rejected, naming both files.
#[test]
fn a_crate_with_both_files_is_ambiguous() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("EVM.json"), legacy("token")).unwrap();
    let text = std::fs::read_to_string(Path::new("rattle/examples/token").join(declare::FILE)).unwrap();
    std::fs::write(dir.path().join(declare::FILE), text).unwrap();
    let err = format!("{:#}", Wrapper::load(dir.path()).unwrap_err());
    assert!(err.contains("both EVM.json and CONTRACT"), "{err}");
}
