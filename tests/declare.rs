//! RFC 0017: a crate declared in `CONTRACT` publishes the plan its former hand-written `EVM.json` spelled out,
//! byte for byte, so the ABI, Yul and bytecode are unchanged too.
//!
//! `tests/fixtures/declare/` keeps the four files as they were before the crates moved to declarations. The
//! checked builds' artifact digests, before and after, are in that directory's README.
//!
//! The crates declared from the start have no hand-written plan, so `tests/fixtures/declare/published/` pins the
//! plan each one publishes instead. A change to the declarations, the parser or the lowering that alters a step
//! number or a value changes these bytes. `BARCHAN_BLESS=1` rewrites them; only do that for a deliberate,
//! reviewed change to a published plan.

mod common;

use barchan::codegen;
use barchan::tools::solc::Profile;
use barchan::wrapper::Wrapper;

use common::{declared, fixture, load, snapshot, wrapper};

const EXAMPLES: [&str; 4] = ["ledger", "ledger_alt", "token", "token_alt"];

/// The crates declared in `CONTRACT` from the start. Each has an `_alt` crate, pinned against it below or, for
/// RFC 0018's and RFC 0033's, by its own snapshot.
const DECLARED: [&str; 8] =
    ["managed_token", "word_math", "word_div", "word_div_alt", "pool", "pool_alt", "vault", "vault_alt"];

fn legacy(name: &str) -> String {
    std::fs::read_to_string(fixture(&format!("declare/{name}.json"))).unwrap()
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
        snapshot(&format!("tests/fixtures/declare/published/{name}.json"), &declared(name));
    }
}

/// `word_math_alt` changes only its code, so it publishes `word_math`'s plan. `managed_token_alt` moves only its
/// storage roots.
#[test]
fn the_alt_plans_differ_from_theirs_only_as_declared() {
    assert_eq!(declared("word_math_alt"), declared("word_math"));
    let json = |name: &str| serde_json::from_str::<serde_json::Value>(&declared(name)).unwrap();
    let mut expected = json("managed_token");
    let state = expected["state"].as_array_mut().unwrap();
    for (field, root) in state.iter_mut().zip([7, 3, 5, 9, 6]) {
        field["root"] = root.into();
    }
    assert_eq!(json("managed_token_alt"), expected);
}

/// The token's two layouts still lower to different code, through the roots alone.
#[test]
fn the_roots_still_distinguish_the_token_layouts() {
    let lower = |name: &str| {
        codegen::contract(&load("token/real-token"), Some(&wrapper(&declared(name))), Profile::Default).unwrap()
    };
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
