//! RFC 0018: full-width division from the `divmod` builtin and the proved `div_check` certificate item, from
//! the real `mir 5` exports of `rattle/examples/word_div{,_alt}` to the call matrix.
//!
//! Most tests need no tools. The `#[ignore]`d tests need the pinned solc and Anvil (`BARCHAN_SOLC`,
//! `BARCHAN_ANVIL`): they run both examples' matrices and mutant runtimes whose `divmod` is wrong, which must
//! revert rather than return a wrong word. They are not proved runs: use `barchan test rattle/examples/word_div`.

mod common;

use std::path::{Path, PathBuf};

use num_bigint::BigUint;
use serde_json::{Value, json};

use barchan::artifacts;
use barchan::codegen;
use barchan::evmtest;
use barchan::mir::analysis::{admission, paths};
use barchan::mir::export::{self, Export};
use barchan::mir::interp::interpret_all;
use barchan::mir::ir::Function;
use barchan::mir::validate::validate_export;
use barchan::oracle::Oracle;
use barchan::tools::solc::Profile;
use barchan::vectors::Vectors;
use barchan::word::limbs;
use common::{declared, example, publish, swap_bytecode, text, tools, wrapper};

const DIV: &str = "word_div/real-word_div";
const ALT: &str = "word_div/real-word_div_alt";
const M: &str = "115792089237316195423570985008687907853269984665640564039457584007913129639935";
const HALF: &str = "57896044618658097711785492504343953926634992332820282019728792003956564819968";

fn n(s: &str) -> BigUint {
    s.parse().unwrap()
}

fn function<'e>(e: &'e Export, name: &str) -> &'e Function {
    e.function(name).unwrap()
}

/// `div_check` on the words `a`, `b`, `q`, `r`, as words, or `None` where the certificate is refused.
fn check(e: &Export, words: [&BigUint; 4]) -> Option<Vec<BigUint>> {
    let args: Vec<u128> = words.iter().flat_map(|w| limbs(w)).collect();
    let out = interpret_all(function(e, "div_check"), &e.functions, &args)?;
    Some(out.chunks(2).map(|c| BigUint::from(c[0]) + (BigUint::from(c[1]) << 128u32)).collect())
}

#[test]
fn the_real_exports_read_as_schema_5() {
    for fixture in [DIV, ALT] {
        let e = export::parse(&text(fixture)).unwrap();
        assert_eq!((e.schema, e.adapter_version.as_str()), (5, "0.5.0"), "{fixture}");
        validate_export(&e).unwrap();
        let counts: Vec<usize> = e.functions.iter().map(|f| paths(f, &e.functions).unwrap().len()).collect();
        // `mul_words` does not branch, so the certificate check stays well inside the 64-path limit.
        assert_eq!(counts, [4, 4, 16], "{fixture}: wide_mul, mul_words, div_check");
        assert_eq!(function(&e, "div_check").callees(), [function(&e, "mul_words").item_id]);
    }
}

/// The translator's interpreter admits exactly the certificates `a = q·b + r` with `r < b`.
#[test]
fn the_interpreter_admits_only_true_certificates() {
    let e = export::parse(&text(DIV)).unwrap();
    let (m, half, zero, one) = (n(M), n(HALF), n("0"), n("1"));
    let low = &half - 1u8;
    assert_eq!(check(&e, [&m, &half, &one, &low]), Some(vec![one.clone(), low.clone()]), "M / 2²⁵⁵");
    assert_eq!(check(&e, [&m, &half, &n("2"), &low]), None, "a quotient one too large");
    assert_eq!(check(&e, [&m, &half, &zero, &m]), None, "r = M is not below b");
    assert_eq!(check(&e, [&m, &half, &one, &half]), None, "r = b");
    assert_eq!(check(&e, [&m, &one, &m, &zero]), Some(vec![m.clone(), zero.clone()]), "M / 1");
    assert_eq!(check(&e, [&n("7"), &zero, &zero, &zero]), None, "no remainder is below a zero divisor");
    assert_eq!(check(&e, [&n("7"), &zero, &zero, &n("7")]), None, "nor 7 / 0 = 0 rem 7");
    // q·b overflows a word although q·b + r mod 2²⁵⁶ would equal a.
    assert_eq!(check(&e, [&zero, &half, &n("2"), &zero]), None, "q·b = 2²⁵⁶");
    // The carry from the low limbs reaches the high limb: (2¹²⁸ − 1) + 1 = 2¹²⁸.
    let w = n("340282366920938463463374607431768211456");
    assert_eq!(check(&e, [&w, &(&w + 1u8), &zero, &w]), Some(vec![zero.clone(), w.clone()]));
    assert_eq!(check(&e, [&w, &(&w - 1u8), &one, &one]), Some(vec![one.clone(), one.clone()]));
}

/// The guard predicate holds the strict checks of the certificate.
#[test]
fn the_admission_predicate_checks_the_certificate() {
    let e = export::parse(&text(DIV)).unwrap();
    let names: Vec<String> = (0..8).map(|i| format!("p{i}")).collect();
    let pred = admission(&paths(function(&e, "div_check"), &e.functions).unwrap(), &names);
    assert!(pred.contains("(p7 ≡ p3)") && pred.contains("¬ (p7 ≡ p3)"), "{pred}");
    assert!(pred.contains("(1 ≤ (p2 - p6))"), "r < b in the low limb: {pred}");
    assert!(pred.contains("(1 ≤ (p3 - p7))"), "r < b in the high limb: {pred}");
    assert!(pred.contains("((p5 * p3) ≤ 0)"), "both high limbs of q·b may not be nonzero: {pred}");
}

/// `divmod` reverts on a zero divisor, then binds `div` and `mod`, which go to `div_check` as limbs.
#[test]
fn divmod_lowers_to_a_checked_quotient() {
    let e = export::parse(&text(DIV)).unwrap();
    let (abi, yul) = codegen::contract(&e, Some(&wrapper(&declared("word_div"))), Profile::Default).unwrap();
    let sigs: Vec<String> = abi.functions.iter().map(|f| f.signature()).collect();
    assert_eq!(sigs, ["divmod(uint256,uint256)"]);
    let body = "                if iszero(a_1) { revert(0, 0) }
                let d0_0 := div(a_0, a_1)
                let d0_1 := mod(a_0, a_1)
                let s1_0, s1_1, s1_2, s1_3 := fn_div_check(";
    assert!(yul.contains(body), "{yul}");
    assert!(yul.contains("and(d0_0, 340282366920938463463374607431768211455), shr(128, d0_0)"), "{yul}");
    assert!(yul.contains("mstore(0, or(s1_0, shl(128, s1_1)))\n                mstore(32, or(s1_2, shl(128, s1_3)))"));
}

/// A plan that uses a `divmod` result other than as an item call's argument is rejected when it is lowered, as
/// a declaration is when it is read.
#[test]
fn unchecked_divmod_results_are_rejected() {
    let e = export::parse(&text(DIV)).unwrap();
    let plan: Value = serde_json::from_str(&declared("word_div")).unwrap();
    let with = |steps: Value, returns: Value| {
        let mut v = plan.clone();
        v["endpoints"][0]["steps"] = steps;
        v["endpoints"][0]["returns"] = returns;
        v.to_string()
    };
    let divmod = json!({ "divmod": ["arg.0", "arg.1"] });
    let call = json!({ "call": "div_check", "args": ["arg.0", "arg.1", "step.0.0", "step.0.1"] });
    let unchecked = "divmod results must be checked by an item: pass them to an item call";
    let cases = [
        (
            with(json!([divmod]), json!(["step.0.0", "step.0.1"])),
            format!("field `returns`: value 0: `step.0.0`: {unchecked}"),
        ),
        (
            with(
                json!([divmod, { "require": { "ne": ["step.0.1", "const.uint256.0"] } }, call]),
                json!(["step.2.0", "step.2.1"]),
            ),
            format!("step 1: `step.0.1`: {unchecked}"),
        ),
        (
            with(json!([divmod, { "divmod": ["step.0.0", "arg.1"] }]), json!(["arg.0", "arg.1"])),
            format!("step 1: the dividend: `step.0.0`: {unchecked}"),
        ),
        (
            with(json!([{ "divmod": ["arg.0", "const.bool.1"] }]), json!(["arg.0", "arg.1"])),
            "the divisor of `divmod` is bool; it takes uint256".to_owned(),
        ),
        (
            with(
                json!([divmod, { "call": "div_check", "args": ["arg.0", "arg.1", "step.0.0", "step.0.2"] }]),
                json!(["arg.0", "arg.1"]),
            ),
            "`step.0.2`: `divmod` has 2 results".to_owned(),
        ),
    ];
    for (config, needle) in cases {
        let err = match codegen::contract(&e, Some(&wrapper(&config)), Profile::Default) {
            Ok(_) => panic!("accepted:\n{config}"),
            Err(err) => format!("{err:#}"),
        };
        assert!(err.contains(&needle), "{needle}: {err}");
    }
}

#[test]
fn the_vectors_hold_the_rfc_rows() {
    let v = Vectors::parse(&example("word_div", "VECTORS")).unwrap();
    assert_eq!(v, Vectors::parse(&example("word_div_alt", "VECTORS")).unwrap());
    let oracle = Oracle::parse(&example("word_div", "ORACLE")).unwrap();
    let model = oracle.words("divmod").unwrap();
    let rows = v.expand("divmod", model.inputs()).unwrap();
    let (m, half) = (n(M), n(HALF));
    let w = |e: u32| BigUint::from(1u8) << e;
    let mut required = vec![
        vec![m.clone(), half.clone()],
        vec![n("7"), n("0")],
        vec![m.clone(), n("1")],
        vec![m.clone(), m.clone()],
        vec![n("7"), m.clone()],
    ];
    for d in [w(128) - 1u8, w(128), w(128) + 1u8, w(64) - 1u8, w(64), w(64) + 1u8] {
        required.push(vec![m.clone(), d]);
    }
    for row in required {
        assert!(rows.contains(&row), "missing divmod {row:?}");
    }
    assert_eq!(model.eval(&[m, half.clone()]), Some(vec![n("1"), half - 1u8]));
    // Fixed rows, 6⁴ half-limb boundaries and 1024 generated inputs.
    assert_eq!(rows.len(), 46 + 1296 + 1024);
}

// ---------------------------------------------------------------------------------------------------------
// On the pinned solc and Anvil.

fn run(dir: &Path, anvil: &Path, oracle: &str) -> evmtest::Report {
    let oracle = Oracle::parse(oracle).unwrap();
    let vectors = Vectors::parse(&example("word_div", "VECTORS")).unwrap();
    evmtest::run_contract(&artifacts::published(dir).unwrap(), anvil, &oracle, &vectors, None).unwrap()
}

fn published(tmp: &Path, name: &str, fixture: &str, crate_name: &str, solc: &Path) -> PathBuf {
    publish(&tmp.join(name), solc, fixture, Some(&declared(crate_name)))
}

/// End to end from the real exports. Not a proved run.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_examples_run_on_anvil() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    for (fixture, crate_name) in [(DIV, "word_div"), (ALT, "word_div_alt")] {
        let dir = published(tmp.path(), crate_name, fixture, crate_name, &solc);
        let report = run(&dir, &anvil, &example(crate_name, "ORACLE"));
        for p in &report.passed {
            println!("{fixture}: PASS {p}");
        }
        assert!(report.failed.is_empty(), "{fixture}: {:#?}", report.failed);
    }
}

/// The alternate contract returns the remainder first, so it fails the `divmod` model on the RFC row.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_alt_crate_fails_the_divmod_model() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let dir = published(tmp.path(), "alt", ALT, "word_div_alt", &solc);
    let report = run(&dir, &anvil, "divmod divmod\n");
    let needle = format!("divmod({M}, {HALF})");
    assert!(report.failed.iter().any(|f| f.contains(&needle)), "{:#?}", report.failed);
}

/// Mutant runtimes whose unproved `divmod` lowering is wrong. `div_check` must refuse each wrong certificate, so
/// every input on which the model returns words now reverts, and no input returns a word the model does not
/// expect. Without the zero-divisor check the EVM's `div` and `mod` give 0 and 0, and `div_check` still refuses
/// them because no remainder is below 0, so that mutant passes the matrix.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_wrong_divmod_reverts_instead_of_returning() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let quotient = "let d0_0 := div(a_0, a_1)";
    let remainder = "let d0_1 := mod(a_0, a_1)";
    let mutants: [(&str, String, String); 4] = [
        ("a quotient one too large", quotient.into(), "let d0_0 := add(div(a_0, a_1), 1)".into()),
        ("a quotient one too small", quotient.into(), "let d0_0 := sub(div(a_0, a_1), 1)".into()),
        ("a remainder one too large", remainder.into(), "let d0_1 := add(mod(a_0, a_1), 1)".into()),
        (
            "quotient and remainder exchanged",
            format!("{quotient}\n                {remainder}"),
            "let d0_1 := div(a_0, a_1)\n                let d0_0 := mod(a_0, a_1)".into(),
        ),
    ];
    let row = format!("divmod({M}, {HALF})");
    for (i, (what, from, to)) in mutants.iter().enumerate() {
        let dir = published(tmp.path(), &format!("m{i}"), DIV, "word_div", &solc);
        let yul = std::fs::read_to_string(dir.join("word_div.yul")).unwrap();
        assert_eq!(yul.matches(from.as_str()).count(), 1, "{what}");
        swap_bytecode(&dir, &solc, &yul.replacen(from.as_str(), to, 1));
        let report = run(&dir, &anvil, &example("word_div", "ORACLE"));
        let wrong: Vec<&String> = report.failed.iter().filter(|f| f.contains("divmod(")).collect();
        assert!(wrong.iter().any(|f| f.contains(&row)), "{what}: the RFC row is not caught: {:#?}", report.failed);
        let returned: Vec<&&String> = wrong.iter().filter(|f| !f.contains("got Reverted([])")).collect();
        assert!(returned.is_empty(), "{what}: a wrong certificate returned: {returned:#?}");
    }
    // Without the zero check the certificate check alone rejects every zero divisor.
    let dir = published(tmp.path(), "nozero", DIV, "word_div", &solc);
    let yul = std::fs::read_to_string(dir.join("word_div.yul")).unwrap();
    let zero = "                if iszero(a_1) { revert(0, 0) }\n";
    assert_eq!(yul.matches(zero).count(), 1);
    swap_bytecode(&dir, &solc, &yul.replacen(zero, "", 1));
    let report = run(&dir, &anvil, &example("word_div", "ORACLE"));
    assert!(report.failed.is_empty(), "{:#?}", report.failed);
}
