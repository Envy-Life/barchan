//! RFC 0017: a crate declared in `CONTRACT` publishes the plan its former hand-written `EVM.json` spelled out,
//! byte for byte, so the ABI, Yul and bytecode are unchanged too.
//!
//! `tests/fixtures/declare/` keeps the four files as they were before the crates moved to declarations. The
//! checked builds' artifact digests, before and after, are in that directory's README.
//!
//! The crates declared from the start have no hand-written plan, so `tests/fixtures/declare/published/` pins the
//! plan each one publishes instead. A change to the declarations, the parser or the lowering that alters a step
//! number or a value changes these bytes. `RATTLE_EVM_BLESS=1` rewrites them; only do that for a deliberate,
//! reviewed change to a published plan.

mod common;

use std::path::Path;

use rattle_evm::codegen;
use rattle_evm::wrapper::Wrapper;

use common::{declared, load, wrapper};

const EXAMPLES: [&str; 4] = ["ledger", "ledger_alt", "token", "token_alt"];

/// The crates declared in `CONTRACT` from the start.
const DECLARED: [&str; 4] = ["managed_token", "managed_token_alt", "word_math", "word_math_alt"];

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

#[test]
fn declared_plans_are_pinned() {
    for name in DECLARED {
        let file = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/fixtures/declare/published/{name}.json"));
        if std::env::var_os("RATTLE_EVM_BLESS").is_some() {
            std::fs::write(&file, declared(name)).unwrap();
        }
        let pinned = std::fs::read_to_string(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
        assert!(declared(name) == pinned, "{name}'s published plan changed:\n{}", declared(name));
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
