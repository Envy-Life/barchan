//! RFC 0017: checked `uint256` multiplication and division, nested branches and calls, from the real `mir 5`
//! exports of `rattle/examples/word_math{,_alt}` to the call matrix.
//!
//! Most tests need no tools. The `#[ignore]`d tests need the pinned solc and Anvil (`RATTLE_EVM_SOLC`,
//! `RATTLE_EVM_ANVIL`): they run both examples' matrices and the mutant runtimes the matrix must reject. They
//! are not proved runs: use `rattle-evm test rattle/examples/word_math`.

mod common;

use std::path::{Path, PathBuf};

use num_bigint::BigUint;
use serde_json::json;

use common::{declared, publish, swap_bytecode, text, tools, wrapper};
use rattle_evm::artifacts;
use rattle_evm::codegen;
use rattle_evm::evmtest;
use rattle_evm::guard::guard_crate;
use rattle_evm::mir::analysis::{Model, admission, model, paths};
use rattle_evm::mir::export::{self, Export};
use rattle_evm::mir::interp::interpret_all;
use rattle_evm::mir::ir::{Local, Op, Operand, item_id};
use rattle_evm::mir::validate::{validate, validate_export};
use rattle_evm::oracle::Oracle;
use rattle_evm::vectors::Vectors;

const MATH: &str = "word_math/real-word_math";
const ALT: &str = "word_math/real-word_math_alt";
const T: u128 = u128::MAX;
const D: u128 = u64::MAX as u128;

fn example(name: &str, file: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("rattle/examples").join(name).join(file);
    std::fs::read_to_string(path).unwrap()
}

/// Replaces exactly one occurrence of `from`.
fn edit(text: &str, from: &str, to: &str) -> String {
    assert_eq!(text.matches(from).count(), 1, "`{from}` must occur once");
    text.replacen(from, to, 1)
}

/// The error from reading `text` and validating the whole export.
fn export_err(text: &str) -> String {
    match export::parse(text) {
        Ok(e) => format!("{:#}", validate_export(&e).expect_err("accepted")),
        Err(err) => format!("{err:#}"),
    }
}

fn function<'e>(e: &'e Export, name: &str) -> &'e rattle_evm::mir::ir::Function {
    e.function(name).unwrap()
}

/// The words of a tuple of limbs, low limb first.
fn words(limbs: &[u128]) -> Vec<BigUint> {
    limbs.chunks(2).map(|c| BigUint::from(c[0]) + (BigUint::from(c[1]) << 128u32)).collect()
}

#[test]
fn the_real_exports_read_as_schema_5() {
    for fixture in [MATH, ALT] {
        let e = export::parse(&text(fixture)).unwrap();
        assert_eq!((e.schema, e.adapter_version.as_str()), (5, "0.5.0"), "{fixture}");
        validate_export(&e).unwrap();
        let counts: Vec<usize> = e.functions.iter().map(|f| paths(f, &e.functions).unwrap().len()).collect();
        assert_eq!(counts, [4, 8, 1, 10], "{fixture}: wide_mul, mul_words, div_words, choose");
        let choose = function(&e, "choose");
        assert!(choose.nests());
        assert_eq!(choose.callees().len(), 2);
        assert_eq!(function(&e, "mul_words").callees(), [function(&e, "wide_mul").item_id]);
    }
}

/// The RFC rows on the translator's interpreter, which runs calls and only the selected arm.
#[test]
fn the_interpreter_meets_the_rfc_rows() {
    let e = export::parse(&text(MATH)).unwrap();
    let run = |name: &str, args: &[u128]| interpret_all(function(&e, name), &e.functions, args);
    assert_eq!(run("mul_words", &[T, T, 1, 0]), Some(vec![T, T]), "M × 1");
    assert_eq!(run("mul_words", &[T, T, 2, 0]), None, "M × 2");
    assert_eq!(run("mul_words", &[T, 0, T, 0]), Some(vec![1, T - 1]), "(2¹²⁸ − 1)²");
    assert_eq!(run("div_words", &[7, 0, 2]), Some(vec![3, 0]), "7 / 2");
    assert_eq!(run("div_words", &[7, 0, 0]), None, "7 / 0");
    assert_eq!(run("div_words", &[7, 0, D + 1]), None, "a divisor of 2⁶⁴ is outside the precondition");
    let m = BigUint::from(1u8) << 256u32;
    let quotient = run("div_words", &[T, T, D]).unwrap();
    assert_eq!(words(&quotient)[0], (&m - 1u8) / BigUint::from(D));
    // M × 2 and a zero divisor each sit in an unselected nested arm.
    let half = run("choose", &[1, T, T, 2, 0, 2]).unwrap();
    assert_eq!(words(&half)[0], (&m - 1u8) / 2u8);
    assert_eq!(run("choose", &[0, T, T, 1, 0, 0]), Some(vec![T, T]));
    assert_eq!(run("choose", &[2, T, T, 2, 0, 0]), Some(vec![T, T]));
    assert_eq!(run("choose", &[0, T, T, 2, 0, 1]), None);
    assert_eq!(run("choose", &[1, 7, 0, 1, 0, 0]), None);
    let alt = export::parse(&text(ALT)).unwrap();
    let swapped = interpret_all(function(&alt, "choose"), &alt.functions, &[0, 7, 0, 3, 0, 2]);
    assert_eq!(swapped, Some(vec![3, 0]), "the alternate crate divides when k = 0");
}

/// Each new guard kind reaches the admission predicate, and the predicate of a caller holds its callees'.
#[test]
fn the_admission_predicate_inlines_calls() {
    let e = export::parse(&text(MATH)).unwrap();
    let names: Vec<String> = (0..6).map(|i| format!("p{i}")).collect();
    let div = admission(&paths(function(&e, "div_words"), &e.functions).unwrap(), &names);
    assert!(div.contains("(0 < p2)"), "{div}");
    assert!(div.contains("(p2 ≤ 18446744073709551615)"), "{div}");
    assert!(div.contains("((p1 % p2) * 18446744073709551616 ≤ 340282366920938463463374607431768211455)"), "{div}");
    let choose = paths(function(&e, "choose"), &e.functions).unwrap();
    // Eight multiplication paths under `k < 2 ∧ k = 0`, one division path and the pass-through.
    let tests = |p: &rattle_evm::mir::analysis::WordPath| p.tests.iter().map(|(_, t)| *t).collect::<Vec<_>>();
    assert_eq!(choose.iter().filter(|p| tests(p).starts_with(&[true, true])).count(), 8);
    assert_eq!(choose.iter().filter(|p| tests(p) == [true, false]).count(), 1);
    let rest = choose.iter().find(|p| tests(p) == [false]).unwrap();
    assert!(rest.guards.is_empty(), "the pass-through runs no strict operation: {:?}", rest.guards);
    let pred = admission(&choose, &names);
    assert!(pred.contains("(0 < p5)") && pred.contains("(p1 * p4 ≤ "), "{pred}");

    let models: Vec<Model> = e.functions.iter().map(|f| model(f, &e.functions).unwrap()).collect();
    let g = guard_crate(&e, &models);
    let (_, lib) = g.files.iter().find(|(p, _)| *p == "src/lib.rt").unwrap();
    assert!(lib.contains("pub fn admitted_choose(p0: u128, p1: u128, p2: u128, p3: u128, p4: u128, p5: u128)"));
    assert!(lib.contains("word_math::div_words(p0, p1, p2)"), "{lib}");
}

/// A selected helper's guards run inside its nested arm: the Yul calls each helper in its own `switch` case.
#[test]
fn the_helpers_run_only_in_their_arms() {
    let e = export::parse(&text(MATH)).unwrap();
    let (abi, yul) = codegen::contract(&e, Some(&wrapper(&declared("word_math")))).unwrap();
    let sigs: Vec<String> = abi.functions.iter().map(|f| f.signature()).collect();
    assert_eq!(sigs, ["mul(uint256,uint256)", "div(uint256,uint64)", "select(uint64,uint256,uint256,uint64)"]);
    let choose = &yul[yul.find("function fn_choose").unwrap()..];
    let body = &choose[..choose.find("\n            }\n").unwrap()];
    let inner = body.find("switch t_11").unwrap();
    assert!(body.find("fn_mul_words(").unwrap() > inner, "{body}");
    assert!(body.find("fn_div_words(").unwrap() > inner, "{body}");
    // Every exported helper the items reach is declared once, callees included.
    for f in ["fn_wide_mul(", "fn_mul_words(", "fn_div_words(", "fn_choose("] {
        assert_eq!(yul.matches(&format!("function {f}")).count(), 1, "{f}");
    }
    assert!(yul.contains("if gt(mul(p_1, p_2), 340282366920938463463374607431768211455) { revert(0, 0) }"));
    assert!(yul.contains("if iszero(p_2) { revert(0, 0) }"));
}

#[test]
fn schema_5_forms_are_checked() {
    let real = text(MATH);
    let e = export::parse(&real).unwrap();
    let mul = function(&e, "mul_words").item_id;
    let wide = function(&e, "wide_mul").item_id;
    let call = format!("op 0 call 8 {wide} 2 copy 0 copy 2");
    let cases = [
        (
            "an unknown callee",
            edit(&real, &call, "op 0 call 8 7 2 copy 0 copy 2"),
            "item 7, which the export does not include",
        ),
        (
            "a call the exporter left unsupported",
            edit(&real, &call, "op 0 unsupported Call"),
            "statement Call is unsupported unless it calls another function the crate exports",
        ),
        (
            "a call of the wrong arity",
            edit(&real, &call, &format!("op 0 call 8 {wide} 1 copy 0")),
            "with 1 arguments; it takes 2",
        ),
        (
            "a function that calls itself",
            edit(&real, &call, &format!("op 0 call 8 {mul} 4 copy 0 copy 1 copy 2 copy 3")),
            "recursion is unsupported",
        ),
        (
            "a field past the tuple",
            edit(&real, "op 2 assign 6 extract copy 8 0 1", "op 2 assign 6 extract copy 8 0 2"),
            "extracts field 2",
        ),
        (
            "a field of a limb",
            edit(&real, "op 2 assign 6 extract copy 8 0 1", "op 2 assign 6 extract copy 5 0 1"),
            "extracts a field of a u128",
        ),
        (
            "a schema 5 header without nesting or calls",
            text("contract/real-balance_math")
                .replace("rattle-evm-mir 4", "rattle-evm-mir 5")
                .replace("rattle-evm-export 0.4.0", "rattle-evm-export 0.5.0"),
            "no nested branch and no call",
        ),
        (
            "a nested branch under schema 4",
            real.replace("rattle-evm-mir 5", "rattle-evm-mir 4").replace("0.5.0", "0.4.0"),
            "unknown op `call`",
        ),
    ];
    for (what, input, needle) in cases {
        let err = export_err(&input);
        assert!(err.contains(needle), "{what}: {err}");
    }
    // A call is checked against its callee, which one function alone cannot show.
    let err = validate(function(&e, "mul_words")).unwrap_err().to_string();
    assert!(err.contains("a call is checked against its callee in the whole export"), "{err}");
}

/// A tuple local built on one arm of a branch and built again after it; the nested branch in `op 2.then` only makes
/// the export schema 5, which `extract` needs. Had the Yul generator kept the first `construct` past its arm, it
/// would return (9, 9) for (9, 5), where the MIR returns (5, 9).
const REBUILT: &str = "rattle-evm-mir 5
adapter rattle-evm-export 0.5.0
compiler 178810e5606b0129
limits max-type-depth 128
crate probe
target //scratch/probe:probe
functions 1
function 4285268062499735958 probe::rebuilt
generics 0 2
terms 2
term 0 type u128
term 1 tuple 2 0 0
entry start
params 2 u128 u128
result term.1
locals 7
local 0 param u128
local 1 param u128
local 2 var bool
local 3 var term.1
local 4 var u128
local 5 var term.1
local 6 var term.1
ops 5 11
op 0 assign 2 binary lt - u128 copy 0 copy 1
op 1 cond copy 2 then 1 else 0
op 1.then.0 assign 3 construct term.1 0 2 copy 0 copy 1
op 2 cond copy 2 then 1 else 2
op 2.then.0 cond copy 2 then 1 else 1
op 2.then.0.then.0 assign 4 binary add strict u128 copy 1 const u128 0
op 2.then.0.else.0 assign 4 binary add strict u128 copy 1 const u128 0
op 2.else.0 assign 3 construct term.1 0 2 copy 1 copy 0
op 2.else.1 assign 4 extract copy 3 0 0
op 3 assign 5 construct term.1 0 2 copy 4 copy 0
op 4 return copy 5
end
";

#[test]
fn a_tuple_rebuilt_after_one_arm_reads_its_own_fields() {
    let e = export::parse(REBUILT).unwrap();
    validate_export(&e).unwrap();
    let f = function(&e, "rebuilt");
    assert_eq!(interpret_all(f, &e.functions, &[9, 5]), Some(vec![5, 9]), "the MIR rebuilds the tuple");
    // On the path where p0 ≥ p1, local 4 is the rebuilt tuple's field 0, p1.
    let yul = codegen::body::function(f, &e.functions).join("\n");
    assert!(yul.contains("        t_4 := p_1\n"), "{yul}");
    assert!(!yul.contains("t_4 := p_0"), "{yul}");
}

/// A tuple local built on the `then` arm and read there, and built with its fields swapped only inside a nested arm
/// of the `else` arm. The Yul emits the `else` arm first; had it kept that arm's tuple, the `then` arm would read
/// p1 where the MIR reads p0.
const SWAPPED: &str = "rattle-evm-mir 5
adapter rattle-evm-export 0.5.0
compiler 178810e5606b0129
limits max-type-depth 128
crate probe
target //scratch/probe:probe
functions 1
function 7757013654045099531 probe::swapped
generics 0 2
terms 2
term 0 type u128
term 1 tuple 2 0 0
entry start
params 2 u128 u128
result term.0
locals 6
local 0 param u128
local 1 param u128
local 2 var bool
local 3 var term.1
local 4 var u128
local 5 var u128
ops 3 9
op 0 assign 2 binary lt - u128 copy 0 copy 1
op 1 cond copy 2 then 2 else 2
op 1.then.0 assign 3 construct term.1 0 2 copy 0 copy 1
op 1.then.1 assign 4 extract copy 3 0 0
op 1.else.0 cond copy 2 then 1 else 1
op 1.else.0.then.0 assign 3 construct term.1 0 2 copy 1 copy 0
op 1.else.0.else.0 assign 5 operand const u128 0
op 1.else.1 assign 4 operand const u128 7
op 2 return copy 4
end
";

#[test]
fn a_tuple_built_in_one_arm_stays_in_it() {
    let e = export::parse(SWAPPED).unwrap();
    validate_export(&e).unwrap();
    let f = function(&e, "swapped");
    assert_eq!(interpret_all(f, &e.functions, &[1, 5]), Some(vec![1]));
    assert_eq!(interpret_all(f, &e.functions, &[5, 1]), Some(vec![7]));
    let yul = codegen::body::function(f, &e.functions).join("\n");
    let then_arm = &yul[yul.find("    default {\n        t_4").expect("the outer then arm")..];
    assert!(then_arm.starts_with("    default {\n        t_4 := p_0\n"), "{yul}");
}

/// `l3` is tested inside the first branch, then assigned a different test and branched on again. The second branch
/// must be decided afresh: on (1, 5) the first `l3` is true and the second false, so the function returns 7.
fn reassigned() -> String {
    let id = item_id(&["probe", "reassigned"]);
    format!(
        "rattle-evm-mir 5
adapter rattle-evm-export 0.5.0
compiler 178810e5606b0129
limits max-type-depth 128
crate probe
target //scratch/probe:probe
functions 1
function {id} probe::reassigned
generics 0 1
terms 1
term 0 type u128
entry start
params 2 u128 u128
result term.0
locals 6
local 0 param u128
local 1 param u128
local 2 var bool
local 3 var bool
local 4 var u128
local 5 var u128
ops 5 11
op 0 assign 2 binary lt - u128 copy 0 copy 1
op 1 cond copy 2 then 2 else 0
op 1.then.0 assign 3 binary lt - u128 copy 0 copy 1
op 1.then.1 cond copy 3 then 1 else 1
op 1.then.1.then.0 assign 4 operand copy 0
op 1.then.1.else.0 assign 4 operand copy 1
op 2 assign 3 binary lt - u128 copy 1 copy 0
op 3 cond copy 3 then 1 else 1
op 3.then.0 assign 5 binary sub strict u128 copy 0 copy 1
op 3.else.0 assign 5 operand const u128 7
op 4 return copy 5
end
"
    )
}

#[test]
fn a_reassigned_test_local_is_decided_again() {
    let e = export::parse(&reassigned()).unwrap();
    validate_export(&e).unwrap();
    let f = function(&e, "reassigned");
    assert_eq!(interpret_all(f, &e.functions, &[1, 5]), Some(vec![7]));
    let all = paths(f, &e.functions).unwrap();
    let arms = |p: &rattle_evm::mir::analysis::WordPath| p.tests.iter().map(|(_, t)| *t).collect::<Vec<_>>();
    let path = all.iter().find(|p| arms(p) == [true, true, false]).expect("a < b, then b ≥ a");
    assert!(path.guards.is_empty(), "{:?}", path.guards);
    let names = ["p0".to_owned(), "p1".to_owned()];
    assert!(admission(&all, &names).contains("(p0 < p1)"), "(1, 5) is admitted");
}

/// A chain of `n + 1` functions, each but the last calling the next twice and returning the first result.
fn chain(n: usize) -> String {
    let id = |i: usize| item_id(&["probe".to_owned(), format!("f{i}")]);
    let mut s = format!(
        "rattle-evm-mir 5\nadapter rattle-evm-export 0.5.0\ncompiler 178810e5606b0129\nlimits max-type-depth 128\n\
         crate probe\ntarget //scratch/probe:probe\nfunctions {}\n",
        n + 1
    );
    for i in 0..=n {
        s += &format!(
            "function {} probe::f{i}\ngenerics 0 0\nterms 0\nentry start\nparams 1 u128\nresult u128\n",
            id(i)
        );
        if i < n {
            let next = id(i + 1);
            s += &format!(
                "locals 3\nlocal 0 param u128\nlocal 1 var u128\nlocal 2 var u128\nops 3 3\n\
                 op 0 call 1 {next} 1 copy 0\nop 1 call 2 {next} 1 copy 0\nop 2 return copy 1\nend\n"
            );
        } else {
            s += "locals 1\nlocal 0 param u128\nops 1 1\nop 0 return copy 0\nend\n";
        }
    }
    s
}

/// A callee shared by two call sites is searched and walked once: a chain of 64 doubled calls would otherwise
/// take 2⁶⁴ steps.
#[test]
fn a_doubly_calling_chain_is_checked_in_linear_time() {
    let e = export::parse(&chain(64)).unwrap();
    validate_export(&e).unwrap();
    let p = paths(&e.functions[0], &e.functions).unwrap();
    assert_eq!(p.len(), 1);
    assert_eq!(p[0].results, [rattle_evm::mir::analysis::Expr::Param(0)]);
}

/// `wide_mul` calling `mul_words` would close a cycle through `mul_words`'s own call.
#[test]
fn recursion_is_rejected() {
    let mut e = export::parse(&text(MATH)).unwrap();
    let mul = function(&e, "mul_words").clone();
    let wide = e.functions.iter_mut().find(|f| f.name() == "wide_mul").unwrap();
    let dst = wide.locals.len() as u32;
    wide.locals.push(Local { id: dst, param: false, ty: mul.result.clone() });
    let args = [0, 1, 0, 1].map(Operand::Local).to_vec();
    wide.body.insert(0, Op::Call { dst, callee: mul.item_id, args });
    let err = validate_export(&e).unwrap_err().to_string();
    assert!(err.contains("recursion is unsupported"), "{err}");
    assert!(err.contains("word_math::wide_mul -> word_math::mul_words -> word_math::wide_mul"), "{err}");
}

/// A divisor that only the dispatcher bounds: without `_below`, `div_words` admits divisors of 2⁶⁴ and more
/// whose remainders happen to be small, so its admission is weaker than its precondition and the guard proof
/// would fail. The analysis shows the missing guard.
#[test]
fn the_divisor_bound_is_a_guard() {
    let e = export::parse(&text(MATH)).unwrap();
    let mut div = function(&e, "div_words").clone();
    div.body.remove(0);
    validate(&div).unwrap();
    let names: Vec<String> = (0..3).map(|i| format!("p{i}")).collect();
    let pred = admission(&paths(&div, &[]).unwrap(), &names);
    assert!(!pred.contains("18446744073709551615"), "{pred}");
    assert_eq!(interpret_all(&div, &[], &[7, 0, D + 1]), Some(vec![0, 0]));
}

#[test]
fn the_vectors_hold_the_rfc_rows() {
    let v = Vectors::parse(&example("word_math", "VECTORS")).unwrap();
    assert_eq!(v, Vectors::parse(&example("word_math_alt", "VECTORS")).unwrap());
    let oracle = Oracle::parse(&example("word_math", "ORACLE")).unwrap();
    let m = (BigUint::from(1u8) << 256u32) - 1u8;
    let w = |n: u128| BigUint::from(n);
    let rows = |name: &str| {
        let model = oracle.words(name).unwrap();
        v.expand(name, model.inputs()).unwrap()
    };
    let (mul, div, select) = (rows("mul"), rows("div"), rows("select"));
    for row in [vec![m.clone(), w(1)], vec![m.clone(), w(2)], vec![w(2), m.clone()]] {
        assert!(mul.contains(&row), "missing mul {row:?}");
    }
    for row in [vec![w(7), w(2)], vec![w(7), w(0)]] {
        assert!(div.contains(&row), "missing div {row:?}");
    }
    for row in [vec![w(1), m.clone(), w(2), w(2)], vec![w(0), m.clone(), w(1), w(0)], vec![w(2), m.clone(), w(2), w(0)]]
    {
        assert!(select.contains(&row), "missing select {row:?}");
    }
    // Fixed rows, 6⁴ half-limb boundaries and 1024 generated inputs; 4 · 36 · 1 + … for `div`.
    assert_eq!(mul.len(), 10 + 1296 + 1024);
    assert_eq!(div.len(), 7 + 36 * 4 + 1024);
    assert_eq!(select.len(), 8 + 4 * 16 * 16 * 4 + 1024);
}

// ---------------------------------------------------------------------------------------------------------
// On the pinned solc and Anvil.

fn run(dir: &Path, anvil: &Path, oracle: &str) -> evmtest::Report {
    let oracle = Oracle::parse(oracle).unwrap();
    let vectors = Vectors::parse(&example("word_math", "VECTORS")).unwrap();
    evmtest::run_contract(dir, anvil, &oracle, &vectors, None).unwrap()
}

fn published(tmp: &Path, name: &str, fixture: &str, crate_name: &str, solc: &Path) -> PathBuf {
    publish(&tmp.join(name), solc, fixture, Some(&declared(crate_name)))
}

/// End to end from the real exports. Not a proved run.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_examples_run_on_anvil() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    for (fixture, crate_name) in [(MATH, "word_math"), (ALT, "word_math_alt")] {
        let dir = published(tmp.path(), crate_name, fixture, crate_name, &solc);
        let m = common::manifest(&dir);
        assert_eq!(m["schema"], artifacts::SCHEMA_4);
        assert_eq!(m["mir"]["schema"], json!(5));
        let report = run(&dir, &anvil, &example(crate_name, "ORACLE"));
        for p in &report.passed {
            println!("{fixture}: PASS {p}");
        }
        assert!(report.failed.is_empty(), "{fixture}: {:#?}", report.failed);
    }
}

/// The alternate crate selects the other helper, so it fails the `select` model on the RFC's nested rows.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_alt_crate_fails_the_select_model() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let dir = published(tmp.path(), "alt", ALT, "word_math_alt", &solc);
    let report = run(&dir, &anvil, "mul mul\ndiv div\nselect select\n");
    let m = "115792089237316195423570985008687907853269984665640564039457584007913129639935";
    let needle = format!("models agree on select(1, {m}, 2, 2)");
    assert!(report.failed.iter().any(|f| f.contains(&needle)), "{:#?}", report.failed);
}

/// A named edit of the published Yul and the call whose failure must report it.
type Mutant = (&'static str, Box<dyn Fn(&str) -> String>, String);

/// Mutant runtimes: each differs from the published Yul in one place, and the matrix must report it. Removing one
/// guard of `ah·bl` alone is an equivalent mutant: the EVM adds exactly in 256 bits, so the guard of the last
/// addition, `+ (0 - bh)`, still rejects any sum above a limb. The two mutants that remove guards of that arm
/// therefore remove the last one with another.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_matrix_catches_mutant_runtimes() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let max = "340282366920938463463374607431768211455";
    let m = "115792089237316195423570985008687907853269984665640564039457584007913129639935";
    let zero_guard = "                if iszero(p_2) { revert(0, 0) }\n";
    let w = "340282366920938463463374607431768211456";
    let mutants: [Mutant; 8] = [
        (
            "both high limbs may be nonzero",
            Box::new(|y| edit(y, "if lt(0, p_3) { revert(0, 0) }", "")),
            format!("mul({w}, {w})"),
        ),
        (
            "the high limb product is unchecked",
            Box::new(move |y| edit(y, &format!("if gt(mul(p_0, p_3), {max}) {{ revert(0, 0) }}"), "")),
            format!("mul(2, {m})"),
        ),
        ("a zero divisor divides", Box::new(move |y| y.replace(zero_guard, "")), "div(7, 0)".to_owned()),
        (
            "the ah·bl product and the last sum are unchecked",
            Box::new(move |y| {
                let y = edit(y, &format!("if gt(mul(p_1, p_2), {max}) {{ revert(0, 0) }}"), "");
                edit(&y, &format!("if gt(t_12, sub({max}, t_11)) {{ revert(0, 0) }}"), "")
            }),
            format!("mul({m}, 2)"),
        ),
        (
            "the sums with ah·bl are unchecked",
            Box::new(move |y| {
                let y = edit(y, &format!("if gt(t_6, sub({max}, t_13)) {{ revert(0, 0) }}"), "");
                edit(&y, &format!("if gt(t_12, sub({max}, t_11)) {{ revert(0, 0) }}"), "")
            }),
            // (2⁶⁴ − 1) + 2¹²⁸ times 2¹²⁸ − 1, a `halves` row.
            format!("mul(340282366920938463481821351505477763071, {max})"),
        ),
        (
            "the low limb product drops its carry",
            Box::new(|y| edit(y, "t_18 := add(t_17, 1)", "t_18 := t_17")),
            format!("mul({max}, {max})"),
        ),
        (
            "the multiplication runs before the nested branch",
            Box::new(|y| {
                edit(
                    y,
                    "let t_11 := eq(p_0, 0)",
                    "let h_0, h_1 := fn_mul_words(p_1, p_2, p_3, p_4)\nlet t_11 := eq(p_0, 0)",
                )
            }),
            format!("select(1, {m}, 2, 2)"),
        ),
        (
            "the division runs before the nested branch",
            Box::new(|y| {
                edit(y, "let t_11 := eq(p_0, 0)", "let h_0, h_1 := fn_div_words(p_1, p_2, p_5)\nlet t_11 := eq(p_0, 0)")
            }),
            format!("select(0, {m}, 1, 0)"),
        ),
    ];
    for (i, (what, mutate, needle)) in mutants.iter().enumerate() {
        let dir = published(tmp.path(), &format!("m{i}"), MATH, "word_math", &solc);
        let yul = std::fs::read_to_string(dir.join("word_math.yul")).unwrap();
        let mutated = mutate(&yul);
        assert_ne!(mutated, yul, "{what}: the edit changed nothing");
        swap_bytecode(&dir, &solc, &mutated);
        let report = run(&dir, &anvil, &example("word_math", "ORACLE"));
        assert!(
            report.failed.iter().any(|f| f.contains(needle.as_str())),
            "{what}: not caught; failures {:#?}",
            report.failed
        );
    }
}
