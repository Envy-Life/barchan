//! RFC 0010: the word profile and the contract plan, from the real `mir 4` exports to the call matrix.
//!
//! Most tests need no tools: they read the real exports of `rattle/examples/balance_math{,_alt}`, check the
//! reader, validator, path analysis and guard crate, and lower the example plan. The `#[ignore]`d tests need the
//! pinned solc and Anvil (`RATTLE_EVM_SOLC`, `RATTLE_EVM_ANVIL`). They run the example matrix and the negative
//! controls the RFC asks for. They are not proved runs: use `rattle-evm test rattle/examples/balance_math`.

mod common;

use std::path::{Path, PathBuf};

use serde_json::json;

use common::{publish, swap_bytecode, text, tools, wrapper};
use rattle_evm::artifacts;
use rattle_evm::codegen;
use rattle_evm::codegen::abi::AbiType;
use rattle_evm::contract::Runner;
use rattle_evm::evmtest::{self, plan::HostRows, plan::host_inputs};
use rattle_evm::guard::{guard_crate, manifest_entry, parse_word_table, word_table_crate};
use rattle_evm::mir::analysis::{MAX_PATHS, Model, admission, model, paths};
use rattle_evm::mir::export;
use rattle_evm::mir::interp::interpret_all;
use rattle_evm::mir::ir::{BinOp, IntTy, Local, Op, Operand, Ty};
use rattle_evm::mir::validate::validate;
use rattle_evm::oracle::Oracle;
use rattle_evm::vectors::Vectors;
use rattle_evm::word::limbs;
use rattle_evm::wrapper::Wrapper;

const MATH: &str = "contract/real-balance_math";
const ALT: &str = "contract/real-balance_math_alt";

fn example(name: &str, file: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("rattle/examples").join(name).join(file);
    std::fs::read_to_string(path).unwrap()
}

fn plan_text() -> String {
    example("balance_math", "EVM.json")
}

const T: u128 = u128::MAX;

/// Replaces exactly one occurrence of `from`.
fn edit(text: &str, from: &str, to: &str) -> String {
    assert_eq!(text.matches(from).count(), 1, "`{from}` must occur once");
    text.replacen(from, to, 1)
}

fn parse_err(text: &str) -> String {
    match export::parse(text) {
        Ok(e) => match e.functions.iter().try_for_each(validate) {
            Ok(()) => panic!("accepted"),
            Err(err) => format!("{err:#}"),
        },
        Err(err) => format!("{err:#}"),
    }
}

#[test]
fn the_real_exports_read_as_schema_4() {
    for fixture in [MATH, ALT] {
        let e = export::parse(&text(fixture)).unwrap();
        assert_eq!(e.schema, 4, "{fixture}");
        assert_eq!(e.adapter_version, "0.4.0", "{fixture}");
        let names: Vec<&str> = e.functions.iter().map(|f| f.name()).collect();
        assert_eq!(names, ["move_balance", "covers"], "{fixture}");
        for f in &e.functions {
            validate(f).unwrap();
        }
        assert_eq!(e.functions[0].result.to_string(), "(u128, u128, u128, u128)");
        assert_eq!(e.functions[1].result.to_string(), "bool");
    }
}

#[test]
fn the_interpreter_follows_the_limbs() {
    let e = export::parse(&text(MATH)).unwrap();
    let mv = &e.functions[0];
    // (s, d, a) = (2¹²⁸, 0, 1): the debit borrows from the high limb.
    assert_eq!(interpret_all(mv, &[], &[0, 1, 0, 0, 1, 0]), Some(vec![T, 0, 1, 0]));
    // (1, 2¹²⁸ − 1, 1): the credit carries into the high limb.
    assert_eq!(interpret_all(mv, &[], &[1, 0, T, 0, 1, 0]), Some(vec![0, 0, 0, 1]));
    // a > s leaves the domain.
    assert_eq!(interpret_all(mv, &[], &[0, 0, 1, 0, 1, 0]), None);
    let alt = export::parse(&text(ALT)).unwrap();
    assert_eq!(interpret_all(&alt.functions[0], &[], &[0, 1, 0, 0, 1, 0]), Some(vec![1, 0, T, 0]));
    let covers = &e.functions[1];
    assert_eq!(interpret_all(covers, &[], &[0, 1, T, 0]), Some(vec![1]));
    assert_eq!(interpret_all(covers, &[], &[T, 0, 0, 1]), Some(vec![0]));
}

#[test]
fn schema_4_forms_are_checked() {
    let real = text(MATH);
    let cases = [
        ("a bare term", edit(&real, "result term.1", "result term"), "names its term, as `term.<i>`"),
        (
            "a forward tuple field",
            edit(&real, "term 1 tuple 4 0 0 0 0", "term 1 tuple 4 0 0 0 1"),
            "field term 1 is not an earlier term",
        ),
        ("a term outside the table", edit(&real, "result term.1", "result term.7"), "`term.7` is not in the 2 terms"),
        (
            "a construct of the wrong arity",
            edit(
                &real,
                "construct term.1 0 4 copy 8 copy 9 copy 11 copy 12",
                "construct term.1 0 3 copy 8 copy 9 copy 11",
            ),
            "from 3 fields",
        ),
        (
            "a return of a limb from a tuple function",
            edit(&real, "op 9 return copy 6", "op 9 return copy 8"),
            "op 9: returns a u128, but the function returns (u128, u128, u128, u128)",
        ),
        ("a schema 3 header", edit(&real, "rattle-evm-mir 4", "rattle-evm-mir 3"), "adapter"),
        (
            "a wrapping multiplication",
            edit(
                &real,
                "op 2.else.0 assign 9 binary sub strict u128 copy 1 copy 5",
                "op 2.else.0 assign 9 binary mul wrapping u128 copy 1 copy 5",
            ),
            "op 2.else.0: Wrapping `mul` is unsupported; only strict arithmetic is",
        ),
        ("a call in schema 4", edit(&real, "op 3 assign 18", "op 3 call 18 1 0"), "unknown op `call`"),
        (
            // The adapter's spelling of a branch inside an arm.
            "a nested branch",
            edit(&real, "op 2.then.0 assign 16 binary sub strict u128 copy 1 copy 5", "op 2.then.0 unsupported Cond"),
            "op 2.then.0: statement Cond is unsupported",
        ),
    ];
    for (what, input, needle) in cases {
        let err = parse_err(&input);
        assert!(err.contains(needle), "{what}: {err}");
    }
}

/// RFC 0017: a word function may branch inside an arm. A branch on a test its enclosing arm already decided
/// follows the same arm, so it adds no path.
#[test]
fn a_nested_word_branch_is_accepted() {
    let mut f = export::parse(&text(MATH)).unwrap().functions[0].clone();
    let Op::Cond { then_ops, .. } = &mut f.body[2] else { panic!("op 2 is a branch") };
    then_ops.insert(0, Op::Cond { test: Operand::Local(7), then_ops: vec![], else_ops: vec![] });
    validate(&f).unwrap();
    assert_eq!(paths(&f, &[]).unwrap().len(), 4);
}

/// The analysis stops at `MAX_PATHS` instead of enumerating every path first: 40 independent branches would
/// be 2⁴⁰ paths.
#[test]
fn too_many_paths_fail_fast() {
    // Each branch tests a fresh comparison of the parameters, so no two branches are decided together.
    let mut f = export::parse(&text(MATH)).unwrap().functions[1].clone();
    let ret = f.body.pop().expect("covers ends in a return");
    for k in 0..40u32 {
        let dst = f.locals.len() as u32;
        f.locals.push(Local { id: dst, param: false, ty: Ty::Bool });
        f.body.push(Op::Binary {
            dst,
            op: BinOp::Lt,
            mode: None,
            ty: Ty::Int(IntTy::U128),
            lhs: Operand::Local(k % 4),
            rhs: Operand::Local((k + 1) % 4),
        });
        f.body.push(Op::Cond { test: Operand::Local(dst), then_ops: vec![], else_ops: vec![] });
    }
    f.body.push(ret);
    validate(&f).unwrap();
    let started = std::time::Instant::now();
    let err = paths(&f, &[]).unwrap_err().to_string();
    assert!(err.contains(&format!("more than {MAX_PATHS} paths")), "{err}");
    assert!(started.elapsed().as_secs() < 5, "took {:?}", started.elapsed());
}

#[test]
fn a_word_function_needs_a_plan() {
    let e = export::parse(&text(MATH)).unwrap();
    let err = codegen::contract(&e, None).unwrap_err().to_string();
    assert!(err.contains("EVM.json version 2"), "{err}");
}

#[test]
fn the_admission_predicate_has_one_disjunct_per_path() {
    let e = export::parse(&text(MATH)).unwrap();
    let mv = paths(&e.functions[0], &[]).unwrap();
    assert_eq!(mv.len(), 4);
    let names: Vec<String> = (0..6).map(|i| format!("p{i}")).collect();
    let pred = admission(&mv, &names);
    assert_eq!(pred.matches(" ⊎ ").count(), 3, "{pred}");
    // The debit's high limb is guarded on every path, and so is the credit's.
    assert_eq!(pred.matches("(p5 ≤ p1)").count(), 4, "{pred}");
    assert_eq!(pred.matches("(p3 + p5 ≤ 340282366920938463463374607431768211455)").count(), 4, "{pred}");
    let covers = paths(&e.functions[1], &[]).unwrap();
    assert_eq!(covers.len(), 1);
    assert_eq!(admission(&covers, &names[..4]), "(p0 ≡ p0)");

    let models: Vec<Model> = e.functions.iter().map(|f| model(f, &e.functions).unwrap()).collect();
    let g = guard_crate(&e, &models);
    let lib = &g.files.iter().find(|(p, _)| *p == "src/lib.rt").unwrap().1;
    for needle in [
        "pub fn admitted_move_balance(p0: u128, p1: u128, p2: u128, p3: u128, p4: u128, p5: u128) -> (u128, u128, u128, u128)",
        &format!("requires {{ {pred} }}"),
        "balance_math::move_balance(p0, p1, p2, p3, p4, p5)",
        "pub fn admitted_covers(p0: u128, p1: u128, p2: u128, p3: u128) -> bool",
    ] {
        assert!(lib.contains(needle), "missing `{needle}` in\n{lib}");
    }
    let entry = manifest_entry(&e.functions[0], &models[0]);
    assert_eq!(entry["paths"], 4);
    assert_eq!(entry["admission"], pred);
}

#[test]
fn the_word_table_round_trips() {
    let e = export::parse(&text(MATH)).unwrap();
    let rows = vec![(&e.functions[0], vec![vec![0, 1, 0, 0, 1, 0]]), (&e.functions[1], vec![vec![0, 1, T, 0]])];
    let t = word_table_crate(&e, &rows);
    let main = &t.files.iter().find(|(p, _)| *p == "src/main.rt").unwrap().1;
    assert!(main.contains("balance_math::move_balance(0, 1, 0, 0, 1, 0)"), "{main}");
    assert!(main.contains("println!(\"covers 0 {}\", if r { 1u8 } else { 0u8 })"), "{main}");
    let out = format!("move_balance 0 {T} 0 1 0\ncovers 0 1\n");
    assert_eq!(parse_word_table(&out, &rows).unwrap(), [vec![vec![T, 0, 1, 0]], vec![vec![1]]]);
    for bad in [format!("move_balance 0 {T} 0 1\ncovers 0 1\n"), "covers 0 1\n".into(), format!("{out}covers 1 1\n")] {
        assert!(parse_word_table(&bad, &rows).is_err(), "{bad}");
    }
}

#[test]
fn the_plan_lowers_to_split_calls_and_packed_returns() {
    let e = export::parse(&text(MATH)).unwrap();
    let (abi, yul) = codegen::contract(&e, Some(&wrapper(&plan_text()))).unwrap();
    let got: Vec<(String, String)> = abi.functions.iter().map(|f| (f.signature(), f.selector_hex())).collect();
    assert_eq!(
        got,
        [
            ("moveBalance(uint256,uint256,uint256)".into(), "0xe30fc8d6".into()),
            ("covers(uint256,uint256)".into(), "0x33a2520c".into())
        ]
    );
    for needle in [
        "if iszero(eq(calldatasize(), 100)) { revert(0, 0) }",
        "let s0_0, s0_1, s0_2, s0_3 := fn_move_balance(and(a_0, 340282366920938463463374607431768211455), shr(128, a_0),",
        "mstore(0, or(s0_0, shl(128, s0_1)))",
        "mstore(32, or(s0_2, shl(128, s0_3)))",
        "return(0, 64)",
        "function fn_move_balance(p_0, p_1, p_2, p_3, p_4, p_5) -> r_0, r_1, r_2, r_3 {",
        "function fn_covers(p_0, p_1, p_2, p_3) -> r_0 {",
    ] {
        assert!(yul.contains(needle), "missing `{needle}` in\n{yul}");
    }
}

#[test]
fn plans_that_do_not_fit_the_export_are_rejected() {
    let e = export::parse(&text(MATH)).unwrap();
    let plan = plan_text();
    let cases = [
        (edit(&plan, "\"item\": \"covers\"", "\"item\": \"uncovered\""), "uncovered"),
        (
            edit(
                &plan,
                "\"params\": [\n        \"uint256\",\n        \"uint256\"\n      ]",
                "\"params\": [\n        \"uint256\"\n      ]",
            ),
            "limbs",
        ),
        (
            edit(&plan, "\"results\": [\n        \"bool\"\n      ]", "\"results\": [\n        \"uint256\"\n      ]"),
            "result 0 (uint256) does not match",
        ),
        (
            with_steps(
                &plan,
                1,
                json!([{ "call": "covers", "args": ["arg.0", "arg.1"] }, { "require": { "ne": ["caller", "const.address.0"] } }]),
            ),
            "a pure endpoint reads or changes state or the caller",
        ),
        // RFC 0006: steps must fit the declarations and see only bindings of their own arm.
        (
            with_steps(
                &plan,
                1,
                json!([{ "call": "covers", "args": ["arg.0", "arg.1"] }, { "read": "nowhere", "keys": [] }]),
            ),
            "field `nowhere` is not declared in `state`",
        ),
        (
            with_steps(
                &plan,
                1,
                json!([{ "branch": { "iszero": "arg.0" }, "then": [{ "call": "covers", "args": ["arg.0", "arg.1"] }], "else": [] }]),
            ),
            "`step.0.0`: no earlier step 0 with a result is visible here",
        ),
        (
            with_steps(
                &plan,
                1,
                json!([{ "call": "covers", "args": ["arg.0", "arg.1"] }, { "emit": "Moved", "args": [] }]),
            ),
            "event `Moved` is not declared in `events`",
        ),
        (
            with_steps(&plan, 1, json!([{ "call": "covers", "args": ["arg.0", "caller"] }])),
            "argument 1 is address, but `covers` takes uint256",
        ),
    ];
    for (config, needle) in cases {
        let err = match codegen::contract(&e, Some(&wrapper(&config))) {
            Ok(_) => panic!("accepted:\n{config}"),
            Err(err) => format!("{err:#}"),
        };
        assert!(err.contains(needle), "{needle}: {err}");
    }
}

/// Rattle's host run gets only calls the item admits, even where the oracle's model admits more, and an oracle
/// model of the wrong arity is an error, not a panic.
#[test]
fn host_rows_stay_inside_the_item_domain() {
    // A stricter item: the high credit limb subtracts, so it fails wherever `ah > dh`.
    let strict = edit(
        &text(MATH),
        "op 7.else.0 assign 12 binary add strict u128 copy 3 copy 5",
        "op 7.else.0 assign 12 binary sub strict u128 copy 3 copy 5",
    );
    let e = export::parse(&strict).unwrap();
    let Wrapper::Contract(plan) = wrapper(&plan_text()) else { panic!("a plan") };
    let vectors = Vectors::parse(&example("balance_math", "VECTORS")).unwrap();
    let oracle = Oracle::parse(&example("balance_math", "ORACLE")).unwrap();
    let rows = host_inputs(&e, &plan, &oracle, &vectors).unwrap();
    let (f, args) = rows.iter().find(|(f, _)| f.name() == "move_balance").unwrap();
    assert!(!args.is_empty());
    for a in args {
        assert!(interpret_all(f, &[], a).is_some(), "{a:?} is outside move_balance's domain");
    }
    let wrong = Oracle::parse("moveBalance covers\ncovers covers\n").unwrap();
    let err = host_inputs(&e, &plan, &wrong, &vectors).unwrap_err().to_string();
    assert!(
        err.contains(
            "endpoint `moveBalance` takes (uint256,uint256,uint256), but its oracle model takes (uint256,uint256)"
        ),
        "{err}"
    );
}

/// The VECTORS runner follows `require` and branches, numbering steps across both arms as the lowering does.
/// The host rows show which item calls the interpreter made; the expected calls come from the oracle's model.
#[test]
fn the_vector_runner_follows_require_and_branches() {
    let e = export::parse(&text(MATH)).unwrap();
    let vectors = Vectors::parse(&example("balance_math", "VECTORS")).unwrap();
    let oracle = Oracle::parse(&example("balance_math", "ORACLE")).unwrap();
    let covers = oracle.words("covers").unwrap();
    let inputs: Vec<_> =
        vectors.expand("covers", covers.inputs()).unwrap().into_iter().filter(|a| covers.eval(a).is_some()).collect();
    let row = |a: &num_bigint::BigUint, b: &num_bigint::BigUint| [limbs(a), limbs(b)].concat();
    // Only `covers`, with the given steps and returns, so every host row is one of its calls.
    let rows = |steps: serde_json::Value, returns: serde_json::Value| {
        let mut v: serde_json::Value = serde_json::from_str(&with_steps(&plan_text(), 1, steps)).unwrap();
        v["endpoints"][1]["returns"] = returns;
        let covers_endpoint = v["endpoints"][1].clone();
        v["endpoints"] = json!([covers_endpoint]);
        let Wrapper::Contract(plan) = wrapper(&v.to_string()) else { panic!("a plan") };
        codegen::contract(&e, Some(&Wrapper::Contract(plan.clone()))).expect("the plan lowers");
        let calls = host_inputs(&e, &plan, &oracle, &vectors).unwrap();
        assert_eq!(calls.len(), 1, "one item is called");
        calls[0].1.clone()
    };
    let dedup = |all: Vec<Vec<u128>>| {
        all.into_iter().fold(vec![], |mut out: Vec<Vec<u128>>, r| {
            if !out.contains(&r) {
                out.push(r);
            }
            out
        })
    };
    let call = |a: &str, b: &str| json!({ "call": "covers", "args": [a, b] });

    // A `require` before the call: the call is step 1, and only inputs that pass reach it.
    let got = rows(json!([{ "require": { "ne": ["arg.0", "arg.1"] } }, call("arg.0", "arg.1")]), json!(["step.1.0"]));
    let want = dedup(inputs.iter().filter(|a| a[0] != a[1]).map(|a| row(&a[0], &a[1])).collect());
    assert_eq!(got, want);
    assert!(want.len() < inputs.len(), "some vector is refused by the require");

    // A branch on the first result: the `then` arm calls again with the arguments swapped.
    let branch = json!({ "branch": { "iszero": "step.0.0" }, "then": [call("arg.1", "arg.0")], "else": [] });
    let got = rows(json!([call("arg.0", "arg.1"), branch]), json!(["step.0.0"]));
    let want = dedup(
        inputs
            .iter()
            .flat_map(|a| {
                let first = row(&a[0], &a[1]);
                let covered = covers.eval(a).unwrap()[0] == 1u8.into();
                if covered { vec![first] } else { vec![first, row(&a[1], &a[0])] }
            })
            .collect(),
    );
    assert_eq!(got, want);
}

/// The VECTORS runner refuses a stateless endpoint that reads `caller`, which no word model takes, and a plan
/// with state, which SCENARIOS test.
#[test]
fn the_vector_runner_refuses_what_it_cannot_test() {
    let e = export::parse(&text(MATH)).unwrap();
    let vectors = Vectors::parse(&example("balance_math", "VECTORS")).unwrap();
    let oracle = Oracle::parse(&example("balance_math", "ORACLE")).unwrap();
    let mut v: serde_json::Value = serde_json::from_str(&plan_text()).unwrap();
    v["endpoints"][1]["mutability"] = json!("view");
    v["endpoints"][1]["returns"] = json!(["step.0.0", "caller"]);
    let Wrapper::Contract(plan) = wrapper(&v.to_string()) else { panic!("a plan") };
    codegen::contract(&e, Some(&Wrapper::Contract(plan.clone()))).expect("the plan lowers");
    let err = host_inputs(&e, &plan, &oracle, &vectors).unwrap_err().to_string();
    assert!(err.contains("`covers` reads `caller`"), "{err}");

    let mut v: serde_json::Value = serde_json::from_str(&plan_text()).unwrap();
    v["state"] = json!([{ "name": "total", "root": 0, "keys": [], "type": "uint256" }]);
    let Wrapper::Contract(plan) = wrapper(&v.to_string()) else { panic!("a plan") };
    assert_eq!(plan.runner(), Runner::Scenarios);
    let err = host_inputs(&e, &plan, &oracle, &vectors).unwrap_err().to_string();
    assert!(err.contains("test it with SCENARIOS"), "{err}");
}

/// The example plan with endpoint `endpoint`'s steps replaced.
fn with_steps(plan: &str, endpoint: usize, steps: serde_json::Value) -> String {
    let mut v: serde_json::Value = serde_json::from_str(plan).unwrap();
    v["endpoints"][endpoint]["steps"] = steps;
    v.to_string()
}

/// A constant must fit its type when the plan is read, so an `address` result is always a canonical word.
#[test]
fn an_address_constant_must_fit() {
    let mut v: serde_json::Value = serde_json::from_str(&plan_text()).unwrap();
    v["endpoints"][1]["returns"] =
        json!(["step.0.0", "const.address.1461501637330902918203684832716283019655932542976"]);
    let err = format!("{:#}", Wrapper::parse(v.to_string().as_bytes()).unwrap_err());
    assert!(err.contains("does not fit in address"), "{err}");
    v["endpoints"][1]["returns"] =
        json!(["step.0.0", "const.address.1461501637330902918203684832716283019655932542975"]);
    let e = export::parse(&text(MATH)).unwrap();
    let (abi, yul) = codegen::contract(&e, Some(&wrapper(&v.to_string()))).unwrap();
    assert_eq!(abi.functions[1].outputs, [AbiType::Bool, AbiType::Address]);
    assert!(yul.contains("mstore(32, 1461501637330902918203684832716283019655932542975)"), "{yul}");
}

#[test]
fn the_example_vectors_cover_the_rfc_rows() {
    let v = Vectors::parse(&example("balance_math", "VECTORS")).unwrap();
    let inputs = v.expand("moveBalance", &[AbiType::Uint256; 3]).unwrap();
    let m = (num_bigint::BigUint::from(1u8) << 256u32) - 1u8;
    let w = |n: u128| num_bigint::BigUint::from(n);
    let t128 = num_bigint::BigUint::from(1u8) << 128u32;
    for row in [
        vec![w(7), w(3), w(2)],
        vec![t128.clone(), w(0), w(1)],
        vec![m.clone(), w(0), m.clone()],
        vec![w(0), w(1), w(1)],
        vec![w(1), m.clone(), w(1)],
    ] {
        assert!(inputs.contains(&row), "missing {row:?}");
    }
    // Fixed rows, 4⁶ limb boundaries and two generated sets of 1024.
    assert_eq!(inputs.len(), 11 + 4096 + 2048);
    let oracle = Oracle::parse(&example("balance_math", "ORACLE")).unwrap();
    let alt = Oracle::parse(&example("balance_math_alt", "ORACLE")).unwrap();
    let row = [w(7), w(3), w(2)];
    assert_eq!(oracle.words("moveBalance").unwrap().eval(&row), Some(vec![w(5), w(5)]));
    let row = [t128.clone(), w(0), w(1)];
    assert_eq!(oracle.words("moveBalance").unwrap().eval(&row), Some(vec![&t128 - 1u8, w(1)]));
    assert_eq!(alt.words("moveBalance").unwrap().eval(&row), Some(vec![w(1), &t128 - 1u8]));
}

// ---------------------------------------------------------------------------------------------------------
// On the pinned solc and Anvil.

fn run(dir: &Path, anvil: &Path, oracle: &str, host: Option<&[HostRows]>) -> evmtest::Report {
    let oracle = Oracle::parse(oracle).unwrap();
    let vectors = Vectors::parse(&example("balance_math", "VECTORS")).unwrap();
    evmtest::run_contract(dir, anvil, &oracle, &vectors, host).unwrap()
}

fn published(tmp: &Path, name: &str, fixture: &str, solc: &Path) -> PathBuf {
    publish(&tmp.join(name), solc, fixture, Some(&plan_text()))
}

/// End to end from the real exports. Not a proved run.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_examples_run_on_anvil() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    for (fixture, crate_name) in [(MATH, "balance_math"), (ALT, "balance_math_alt")] {
        let dir = published(tmp.path(), crate_name, fixture, &solc);
        let m = common::manifest(&dir);
        assert_eq!(m["schema"], artifacts::SCHEMA_4);
        assert_eq!(m["mir"]["schema"], json!(4));
        let report = run(&dir, &anvil, &example(crate_name, "ORACLE"), None);
        for p in &report.passed {
            println!("{fixture}: PASS {p}");
        }
        assert!(report.failed.is_empty(), "{fixture}: {:#?}", report.failed);
    }
}

/// The second fixture changes the expected result: `balance_math_alt` fails against `transfer`.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_alt_crate_fails_the_transfer_model() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let dir = published(tmp.path(), "alt", ALT, &solc);
    let report = run(&dir, &anvil, "moveBalance transfer\ncovers covers\n", None);
    assert!(
        report
            .failed
            .iter()
            .any(|f| f.contains("models agree on moveBalance(340282366920938463463374607431768211456, 0, 1)")),
        "{:#?}",
        report.failed
    );
}

/// Mutant runtimes: each differs from the published Yul in one place and the matrix must report it.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_matrix_catches_mutant_runtimes() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let max = "340282366920938463463374607431768211455";
    let mutants = [
        (
            "the credit drops its carry",
            "t_12 := add(t_22, 1)".to_owned(),
            "t_12 := t_22".to_owned(),
            "moveBalance(1, 340282366920938463463374607431768211455, 1)",
        ),
        (
            "the credit reverts at d = M − a",
            format!("if gt(p_2, sub({max}, p_4)) {{ revert(0, 0) }}"),
            format!("if gt(p_2, sub(sub({max}, 1), p_4)) {{ revert(0, 0) }}"),
            "moveBalance(5, 115792089237316195423570985008687907853269984665640564039457584007913129639930, 5)",
        ),
        (
            "the debited word swaps its limbs",
            "mstore(0, or(s0_0, shl(128, s0_1)))".to_owned(),
            "mstore(0, or(s0_1, shl(128, s0_0)))".to_owned(),
            "moveBalance(340282366920938463463374607431768211456, 0, 1)",
        ),
        (
            "covers is strict",
            "let t_8 := iszero(gt(p_2, p_0))".to_owned(),
            "let t_8 := lt(p_2, p_0)".to_owned(),
            "covers(0, 0)",
        ),
    ];
    for (i, (what, from, to, needle)) in mutants.iter().enumerate() {
        let dir = published(tmp.path(), &format!("m{i}"), MATH, &solc);
        let yul = std::fs::read_to_string(dir.join("balance_math.yul")).unwrap();
        swap_bytecode(&dir, &solc, &edit(&yul, from, to));
        let report = run(&dir, &anvil, &example("balance_math", "ORACLE"), None);
        assert!(report.failed.iter().any(|f| f.contains(needle)), "{what}: not caught; failures {:#?}", report.failed);
    }
}

/// A host table with one value changed is rejected, and the unchanged one passes.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn a_changed_host_row_is_rejected() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let dir = published(tmp.path(), "host", MATH, &solc);
    let e = export::parse(&text(MATH)).unwrap();
    let args = vec![0, 1, 0, 0, 1, 0];
    let good = interpret_all(&e.functions[0], &e.functions, &args).unwrap();
    let mut bad = good.clone();
    bad[0] -= 1;
    let oracle = example("balance_math", "ORACLE");
    let host = |r: Vec<u128>| vec![HostRows { item: "move_balance".into(), rows: vec![(args.clone(), r)] }];
    let report = run(&dir, &anvil, &oracle, Some(&host(good)));
    assert!(report.failed.is_empty(), "{:#?}", report.failed);
    let report = run(&dir, &anvil, &oracle, Some(&host(bad)));
    assert!(report.failed.iter().any(|f| f.contains("Rattle's host run of move_balance")), "{:#?}", report.failed);
}
