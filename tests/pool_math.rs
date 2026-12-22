//! RFC 0018: the pool's arithmetic items, from the real `mir 5` export of `rattle/examples/pool` to the call
//! matrix.
//!
//! The items are tested on their own here, as the pool's first phase exposed them: `tests/fixtures/pool/math`
//! holds that phase's pure `CONTRACT`, which passes each quotient's certificate as arguments, its `ORACLE` of
//! word models and its `VECTORS`. The pool crate itself is now the stateful contract, tested by its `SCENARIOS`.
//!
//! Most tests need no tools. The `#[ignore]`d tests need the pinned solc and Anvil (`BARCHAN_SOLC`,
//! `BARCHAN_ANVIL`): they run the pure plan's matrix over the real export, the fee-less mutant model and
//! mutant runtimes that the matrix must reject. They are not proved runs: `barchan test
//! rattle/examples/pool` proves the items and runs them inside the pool contract.

mod common;

use std::path::{Path, PathBuf};

use num_bigint::BigUint;

use barchan::artifacts;
use barchan::evmtest;
use barchan::mir::analysis::paths;
use barchan::mir::export::{self, Export};
use barchan::mir::interp::interpret_all;
use barchan::mir::validate::validate_export;
use barchan::oracle::Oracle;
use barchan::vectors::Vectors;
use barchan::wrapper::Wrapper;
use common::{edit_fn, publish, swap_bytecode, text, tools};

const POOL: &str = "pool/real-pool";
const CAP: u128 = (1 << 112) - 1;

/// The pure plan's directory, beside the real export.
fn math_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/pool/math")
}

/// A file of the pure plan: `CONTRACT`, `ORACLE` or `VECTORS`.
fn math(file: &str) -> String {
    std::fs::read_to_string(math_dir().join(file)).unwrap()
}

/// The `EVM.json` that the pure plan's `CONTRACT` declares.
fn declared_math() -> String {
    let file = Wrapper::load(&math_dir()).unwrap().expect("a CONTRACT");
    String::from_utf8(file.bytes).unwrap()
}

fn export() -> Export {
    export::parse(&text(POOL)).unwrap()
}

/// Runs an item on words below 2¹²⁸, each passed as its low limb and a zero high limb, and returns the low
/// limbs of its result words, which must have zero high limbs.
fn run(e: &Export, item: &str, words: &[u128]) -> Option<Vec<u128>> {
    let limbs: Vec<u128> = words.iter().flat_map(|w| [*w, 0]).collect();
    let out = interpret_all(e.function(item).unwrap(), &e.functions, &limbs)?;
    assert!(out.chunks(2).all(|c| c[1] == 0), "{item}{words:?}: a result above 2¹²⁸: {out:?}");
    Some(out.chunks(2).map(|c| c[0]).collect())
}

#[test]
fn the_real_export_reads_as_schema_5() {
    let e = export();
    assert_eq!((e.schema, e.adapter_version.as_str()), (5, "0.5.0"));
    validate_export(&e).unwrap();
    let counts: Vec<(String, usize)> =
        e.functions.iter().map(|f| (f.name().to_owned(), paths(f, &e.functions).unwrap().len())).collect();
    let want = [
        ("mul_add", 1),
        ("swap_quote", 1),
        ("swap_settle", 1),
        ("seed", 1),
        ("capped", 1),
        ("join_terms", 1),
        ("join_cost", 2),
        ("exit_terms", 1),
        ("exit_payout", 1),
        ("credit_shares", 1),
        ("debit_shares", 1),
    ];
    assert_eq!(counts, want.map(|(n, c)| (n.to_owned(), c)));
    let mul_add = e.function("mul_add").unwrap().item_id;
    for item in ["swap_quote", "swap_settle", "join_terms", "join_cost", "exit_terms", "exit_payout"] {
        assert!(e.function(item).unwrap().callees().contains(&mul_add), "{item} calls mul_add");
    }
}

/// `mul_add` forms `a·b + c` up to 2²⁴⁶ exactly, and rejects an operand of 2¹²³.
#[test]
fn mul_add_forms_wide_products() {
    let e = export();
    let f = e.function("mul_add").unwrap();
    let top = (1u128 << 123) - 1;
    for (a, b, c) in [(0, 0, 0), (top, top, top), (u64::MAX as u128, 1 << 64, 7), (997 * CAP, CAP, 0)] {
        let [lo, hi] = interpret_all(f, &e.functions, &[a, b, c]).unwrap()[..] else { panic!("two limbs") };
        let want = BigUint::from(a) * b + c;
        assert_eq!(BigUint::from(lo) + (BigUint::from(hi) << 128u32), want, "mul_add({a}, {b}, {c})");
    }
    assert_eq!(interpret_all(f, &e.functions, &[1 << 123, 1, 0]), None);
}

/// The RFC's rows on the translator's interpreter: 100 X pays 906 Y, a minimum of 907 and the fee-less
/// payout revert, 100 Y pays 9 X, 1 Y pays nothing, and reserves of 2⁸⁰ X and 1,997 Y pay 997 and 996.
#[test]
fn the_swap_meets_the_rfc_rows() {
    let e = export();
    let settle = |args: [u128; 6]| run(&e, "swap_settle", &args);
    assert_eq!(run(&e, "swap_quote", &[1000, 10000, 100]), Some(vec![997_000_000, 1_099_700]));
    assert_eq!(settle([1000, 10000, 100, 906, 906, 671_800]), Some(vec![906, 1100, 9094]));
    assert_eq!(1100 * 9094, 10_003_400);
    assert_eq!(settle([1000, 10000, 100, 907, 906, 671_800]), None, "minOut 907");
    assert_eq!(settle([1000, 10000, 100, 0, 909, 100]), None, "the fee-less payout");
    assert_eq!(settle([1000, 10000, 100, 0, 907, 671_800]), None, "q one too high");
    assert_eq!(settle([1000, 10000, 100, 0, 905, 671_800 + 1_099_700]), None, "r not below den");
    assert_eq!(settle([10000, 1000, 100, 0, 9, 8_802_700]), Some(vec![9, 10100, 991]));
    assert_eq!(settle([10000, 1000, 1, 0, 0, 997_000]), None, "the output rounds to zero");
    let x = 1u128 << 80;
    let (num, den) = (997 * x * 1997, 1000 * x + 997 * x);
    assert_eq!(settle([x, 1997, x, 0, num / den, num % den]), Some(vec![997, 2 * x, 1000]));
    let (num, den) = (997 * (x - 1) * 1997, 1000 * x + 997 * (x - 1));
    assert_eq!(settle([x, 1997, x - 1, 0, num / den, num % den]), Some(vec![996, 2 * x - 1, 1001]));
    assert!(den > u64::MAX as u128, "a denominator above 64 bits");
    let den = 1997 * x;
    assert_eq!(settle([x, 1997, x, 0, 996, den]), None, "r equal to den");
}

/// After the 906 swap a second provider adds 10 shares for (11, 91) and burns them for (11, 90); the first
/// burns all 1,000 for (1100, 9095). Amounts up to the cap are accepted and one more is not.
#[test]
fn liquidity_meets_the_rfc_rows() {
    let e = export();
    let max = u128::MAX;
    assert_eq!(run(&e, "join_terms", &[1000, 10, 1100]), Some(vec![11_999, 1000]));
    assert_eq!(run(&e, "join_cost", &[1000, 10, 1100, 11, 11, 999]), Some(vec![11, 1111]));
    assert_eq!(run(&e, "join_cost", &[1000, 10, 9094, max, 91, 939]), Some(vec![91, 9185]));
    assert_eq!(run(&e, "join_cost", &[1000, 10, 1100, 10, 11, 999]), None, "cost above maxX");
    assert_eq!(run(&e, "credit_shares", &[1000, 0, 10]), Some(vec![1010, 10]));
    assert_eq!(run(&e, "exit_payout", &[1010, 10, 1111, 11, 11, 0]), Some(vec![11, 1100]));
    assert_eq!(run(&e, "exit_payout", &[1010, 10, 9185, 90, 90, 950]), Some(vec![90, 9095]));
    assert_eq!(run(&e, "debit_shares", &[1010, 10, 10]), Some(vec![1000, 0]));
    assert_eq!(run(&e, "debit_shares", &[1010, 9, 10]), None, "more than owned");
    assert_eq!(run(&e, "exit_payout", &[1000, 1000, 1100, 0, 1100, 0]), Some(vec![1100, 0]));
    assert_eq!(run(&e, "exit_payout", &[1000, 1000, 9095, 0, 9095, 0]), Some(vec![9095, 0]));
    assert_eq!(run(&e, "debit_shares", &[1000, 1000, 1000]), Some(vec![0, 0]));
    assert_eq!(run(&e, "seed", &[CAP, CAP]), Some(vec![CAP]));
    assert_eq!(run(&e, "seed", &[CAP + 1, 1]), None);
    assert_eq!(run(&e, "credit_shares", &[CAP - 1, 0, 1]), Some(vec![CAP, 1]));
    assert_eq!(run(&e, "credit_shares", &[CAP, 0, 1]), None);
    assert_eq!(run(&e, "capped", &[CAP]), Some(vec![CAP]));
    assert_eq!(run(&e, "capped", &[CAP + 1]), None);
    assert_eq!(interpret_all(e.function("capped").unwrap(), &e.functions, &[0, 1]), None, "a high limb");
}

#[test]
fn the_vectors_hold_the_rfc_rows() {
    let v = Vectors::parse(&math("VECTORS")).unwrap();
    let oracle = Oracle::parse(&math("ORACLE")).unwrap();
    let rows = |name: &str| v.expand(name, oracle.words(name).unwrap().inputs()).unwrap();
    let w = |vs: &[u128]| vs.iter().map(|v| BigUint::from(*v)).collect::<Vec<_>>();
    let swap = rows("swap");
    for row in [
        [1000, 10000, 100, 906, 906, 671_800],
        [1000, 10000, 100, 907, 906, 671_800],
        [1000, 10000, 100, 0, 909, 100],
        [1000, 10000, 100, 0, 907, 671_800],
        [1000, 10000, 100, 0, 905, 671_800 + 1_099_700],
        [10000, 1000, 100, 0, 9, 8_802_700],
        [10000, 1000, 1, 0, 0, 997_000],
    ] {
        assert!(swap.contains(&w(&row)), "missing swap {row:?}");
    }
    let add = rows("addLiquidity");
    assert!(add.contains(&w(&[1000, 0, 10, 1100, 9094, 11, 91, 11, 999, 91, 939])));
    let remove = rows("removeLiquidity");
    assert!(remove.contains(&w(&[1010, 10, 10, 1111, 9185, 11, 90, 11, 0, 90, 950])));
    assert!(remove.contains(&w(&[1000, 1000, 1000, 1100, 9095, 1100, 9095, 1100, 0, 9095, 0])));
    let seed = rows("seed");
    assert!(seed.contains(&w(&[CAP, CAP])) && seed.contains(&w(&[CAP + 1, 1])));
}

// ---------------------------------------------------------------------------------------------------------
// On the pinned solc and Anvil.

fn matrix(dir: &Path, anvil: &Path, oracle: &str) -> evmtest::Report {
    let oracle = Oracle::parse(oracle).unwrap();
    let vectors = Vectors::parse(&math("VECTORS")).unwrap();
    evmtest::run_contract(&artifacts::published(dir).unwrap(), anvil, &oracle, &vectors, None).unwrap()
}

fn published(tmp: &Path, name: &str, solc: &Path) -> PathBuf {
    publish(&tmp.join(name), solc, POOL, Some(&declared_math()))
}

/// End to end from the real export. Not a proved run.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_pure_plan_runs_on_anvil() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let dir = published(tmp.path(), "pool", &solc);
    let report = matrix(&dir, &anvil, &math("ORACLE"));
    for p in &report.passed {
        println!("PASS {p}");
    }
    assert!(report.failed.is_empty(), "{:#?}", report.failed);
}

/// A fee-less quote pays 909 on the first row, and the vectors tell it apart from the contract on that row
/// and the 906 row: the contract rejects the fee-less certificate and accepts the true one.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_feeless_model_fails_the_matrix() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let dir = published(tmp.path(), "pool", &solc);
    let report = matrix(&dir, &anvil, &math("ORACLE").replace("swap pool_swap\n", "swap pool_swap_feeless\n"));
    for needle in ["swap(1000, 10000, 100, 0, 909, 100)", "swap(1000, 10000, 100, 906, 906, 671800)"] {
        assert!(report.failed.iter().any(|f| f.contains(needle)), "{needle}: {:#?}", report.failed);
    }
}

/// A named edit of the published Yul and the call whose failure must report it.
type Mutant = (&'static str, Box<dyn Fn(&str) -> String>, &'static str);

/// Mutant runtimes: each drops or changes one check, and the matrix must report the named call.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_matrix_catches_mutant_runtimes() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let mutants: [Mutant; 5] = [
        (
            "minOut is unchecked",
            Box::new(|y| edit_fn(y, "fn_swap_settle", "if lt(p_8, p_6) { revert(0, 0) }", "", 1)),
            "swap(1000, 10000, 100, 907, 906, 671800)",
        ),
        (
            "the remainder may reach the denominator",
            Box::new(|y| edit_fn(y, "fn_swap_settle", "if lt(t_44, 1) { revert(0, 0) }", "", 1)),
            // 2⁸⁰ X pays exactly 997 Y, so `(996, den)` satisfies the equation with `r = den`.
            "swap(1208925819614629174706176, 1997, 1208925819614629174706176, 0, 996, 2414224861770414461888233472)",
        ),
        (
            "the certificate is checked against the fee-less quote",
            Box::new(|y| {
                let y = edit_fn(
                    y,
                    "fn_swap_settle",
                    "fn_mul_add(p_8, t_27, p_10)",
                    "fn_mul_add(p_8, add(p_0, p_4), p_10)",
                    1,
                );
                edit_fn(&y, "fn_swap_settle", "fn_mul_add(t_26, p_2, 0)", "fn_mul_add(p_4, p_2, 0)", 1)
            }),
            "swap(1000, 10000, 100, 0, 909, 100)",
        ),
        (
            "the cost rounds down",
            Box::new(|y| edit_fn(y, "fn_join_cost", "fn_mul_add(p_2, p_4, t_23)", "fn_mul_add(p_2, p_4, 0)", 1)),
            "addLiquidity(1000, 0, 10, 1100, 9094, 11, 91, 11, 999, 91, 939)",
        ),
        (
            "a provider may burn more than it owns",
            Box::new(|y| edit_fn(y, "fn_debit_shares", "if lt(p_2, p_4) { revert(0, 0) }", "", 1)),
            "removeLiquidity(1010, 9, 10, 1111, 9185, 0, 0, 11, 0, 90, 950)",
        ),
    ];
    for (i, (what, mutate, needle)) in mutants.iter().enumerate() {
        let dir = published(tmp.path(), &format!("m{i}"), &solc);
        let yul = std::fs::read_to_string(dir.join("pool.yul")).unwrap();
        let mutated = mutate(&yul);
        assert_ne!(mutated, yul, "{what}: the edit changed nothing");
        swap_bytecode(&dir, &solc, &mutated);
        let report = matrix(&dir, &anvil, &math("ORACLE"));
        assert!(report.failed.iter().any(|f| f.contains(needle)), "{what}: not caught; failures {:#?}", report.failed);
    }
}
