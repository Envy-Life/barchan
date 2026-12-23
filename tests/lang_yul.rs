//! RFC 0030: the Yul that programs lower to, and what it does on Anvil under both solc profiles.
//!
//! The ignored tests need the pinned solc and Anvil (`BARCHAN_SOLC`, `BARCHAN_ANVIL`). Their expected values
//! come from `docs/language.md` by hand, or from exact arithmetic written here. None comes from the interpreter.
//! `evm`, `create` and `immutables` compare with Solidity instead.

mod common;
#[path = "lang_yul/create.rs"]
mod create;
#[path = "lang_yul/data.rs"]
mod data;
#[path = "lang_yul/deep.rs"]
mod deep;
#[path = "lang_yul/evm.rs"]
mod evm;
#[path = "lang_yul/immutables.rs"]
mod immutables;
#[path = "common/lang.rs"]
mod lang_common;
#[path = "lang_yul/programs.rs"]
mod programs;
#[path = "lang_yul/stack.rs"]
mod stack;
#[path = "lang_yul/widths.rs"]
mod widths;

use num_bigint::BigUint;

use barchan::codegen::abi::{keccak256, selector};
use barchan::lang::yul;
use barchan::mir::export::Export;
use barchan::tools::anvil::{Mined, Node};
use barchan::tools::solc::{self, Compiled, Profile};
use barchan::word::to_word;
use common::{load as load_export, tools};
use lang_common::{Expect, parallel, program, show};

fn big(n: usize) -> BigUint {
    BigUint::from(n)
}

/// The two's complement word of `v`.
fn int(v: i64) -> BigUint {
    if v < 0 { (BigUint::from(1u8) << 256u32) - v.unsigned_abs() } else { BigUint::from(v.unsigned_abs()) }
}

fn words(values: &[BigUint]) -> Vec<u8> {
    values.iter().flat_map(to_word).collect()
}

fn returns(values: &[BigUint]) -> Expect {
    Expect::Returns(words(values))
}

fn numbers(values: &[usize]) -> Expect {
    returns(&values.iter().map(|v| big(*v)).collect::<Vec<_>>())
}

/// A call and how it must end.
struct Case {
    what: String,
    data: Vec<u8>,
    want: Expect,
}

impl Case {
    fn new(signature: &str, args: &[BigUint], want: Expect) -> Case {
        let args_text: Vec<String> = args.iter().map(|a| format!("{a:#x}")).collect();
        let data = [selector(signature).as_slice(), &words(args)].concat();
        Case { what: format!("{signature} {}", args_text.join(" ")), data, want }
    }
}

struct Suite {
    source: String,
    cases: Vec<Case>,
}

fn generate(source: &str, export: Option<&Export>) -> String {
    yul::generate(&program(source), export, Profile::Default).unwrap()
}

fn compile(source: &str, export: Option<&Export>, profile: Profile) -> Compiled {
    let program = program(source);
    let text = yul::generate(&program, export, profile).unwrap();
    solc::compile(&tools().0, "program.yul", &yul::object(&program), &text, profile)
        .unwrap_or_else(|e| panic!("{profile}: {e:#}"))
}

/// Calls the contract at `to` with every case and reports the first few that end otherwise.
fn check_cases(node: &Node, to: &str, cases: &[Case], profile: Profile) {
    let calls: Vec<(&[u8], u64)> = cases.iter().map(|c| (c.data.as_slice(), 0)).collect();
    let got = node.call_batch(to, &calls).unwrap();
    assert_eq!(got.len(), cases.len());
    let wrong: Vec<String> = cases
        .iter()
        .zip(&got)
        .filter(|(c, got)| c.want.outcome() != **got)
        .map(|(c, got)| format!("{}: {}, expected {}", c.what, show(got), show(&c.want.outcome())))
        .collect();
    assert!(
        wrong.is_empty(),
        "{profile}: {} of {} differ:\n{}",
        wrong.len(),
        cases.len(),
        wrong[..wrong.len().min(20)].join("\n")
    );
}

/// Runs every suite under both profiles on one node.
fn run(suites: &[Suite], export: Option<&Export>) {
    let node = Node::start_without_tracing(&tools().1).unwrap();
    let jobs = suites.len() * 2;
    let built = parallel(jobs, |i| compile(&suites[i / 2].source, export, Profile::ALL[i % 2]).creation);
    let deployed = node.deploy_batch(&built.iter().map(Vec::as_slice).collect::<Vec<_>>()).unwrap();
    for (i, (address, _)) in deployed.iter().enumerate() {
        check_cases(&node, address, &suites[i / 2].cases, Profile::ALL[i % 2]);
    }
    println!("{} calls per profile", suites.iter().map(|s| s.cases.len()).sum::<usize>());
}

fn case(signature: &str, args: &[usize], want: Expect) -> Case {
    Case::new(signature, &args.iter().map(|a| big(*a)).collect::<Vec<_>>(), want)
}

/// A signature over `uint256` parameters.
fn u(name: &str, params: usize) -> String {
    format!("{name}({})", vec!["uint256"; params].join(","))
}

// Structure, without tools.

#[test]
fn output_is_deterministic_and_minimal() {
    let source = programs::STATE;
    let text = generate(source, None);
    assert_eq!(text, generate(source, None));
    let (creation, runtime) = text.split_once("object \"Runtime\"").unwrap();
    assert!(creation.contains("fn$State$constructor") && !runtime.contains("constructor"), "{text}");
    for helper in ["checked_add_uint256", "canonical_address", "map_slot", "panic"] {
        assert_eq!(runtime.matches(&format!("function {helper}(")).count(), 1, "{helper}\n{text}");
    }
    // `add` and its helpers run only in the runtime.
    assert!(!creation.contains("checked_add_uint256"), "{creation}");
    assert!(runtime.contains("// State.add (contract.barchan:"), "{runtime}");
    assert!(!text.contains("checked_mul"), "{text}");
}

#[test]
fn a_word_function_uses_no_memory() {
    let text = generate("contract C { fn f(a: uint8, b: uint8) external pure -> uint8 { return a + b * 2; } }", None);
    let body = text.split_once("function fn$C$f").unwrap().1;
    let body = body.split_once('}').unwrap().0;
    assert!(!body.contains("mload") && !body.contains("mstore"), "{text}");
    assert!(body.contains("r_0 := checked_add_uint8(v_a_0, checked_mul_uint8(v_b_1, 2))"), "{text}");
}

/// An operand moves to a temporary only when someone could tell.
#[test]
fn only_conflicting_operands_are_bound() {
    let body = |expr: &str| {
        let text = generate(
            &format!(
                "contract C {{ storage s: uint256; fn g() internal -> uint256 {{ s += 1; return s; }} fn f(a: uint256, b: uint256) external -> uint256 {{ return {expr}; }} }}"
            ),
            None,
        );
        let start = text.find("function fn$C$f").unwrap();
        let end = text[start..].find("\n            }\n").unwrap();
        text[start..start + end].to_owned()
    };
    assert!(!body("a + b + a").contains("let"), "one kind of failure");
    assert!(!body("a + g()").contains("let"), "a local does not change");
    assert!(body("s + g()").contains("let t_1 := sload(0)"), "a read before a write");
    assert!(body("(a + b) + g()").contains("let t_1 := checked_add_uint256(v_a_0, v_b_1)"), "two kinds of failure");
    assert!(body("a / b + (a - b)").contains("let t_1 := checked_div_uint256(v_a_0, v_b_1)"));
}

#[test]
fn an_item_needs_a_matching_export() {
    let source = "item mul_words(uint256, uint64) -> (uint256);\ncontract C { fn f(a: uint256) external pure -> uint256 { return mul_words(a, 2); } }";
    let err = format!("{:#}", yul::generate(&program(source), None, Profile::Default).unwrap_err());
    assert_eq!(err, "contract.barchan:1: item `mul_words` needs a Rattle export");
    let export = load_export("word_math/real-word_math");
    let err = format!("{:#}", yul::generate(&program(source), Some(&export), Profile::Default).unwrap_err());
    assert!(err.contains("2 values are 3 limbs, but word_math::mul_words takes 4"), "{err}");
}

// Behavior on Anvil.

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn every_width_computes_exact_results() {
    run(&widths::suites(), None);
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn evaluation_runs_left_to_right() {
    let cases = vec![
        case("binary()", &[], numbers(&[7, 123])),
        case("left_group()", &[], numbers(&[4, 923])),
        case("arguments()", &[], numbers(&[123, 123])),
        case("fields()", &[], numbers(&[2, 1, 12])),
        case("elements()", &[], numbers(&[3, 123])),
        case("aggregate_argument()", &[], numbers(&[213, 123])),
        case("once()", &[], numbers(&[12, 4])),
        case("assign_index()", &[], numbers(&[212])),
        case("assign_keys()", &[], numbers(&[312, 3])),
        case("compound_keys()", &[], numbers(&[312, 8])),
        case("compound_loads_last()", &[], numbers(&[2])),
        case("read_before_call()", &[], numbers(&[8])),
        case("read_after_call()", &[], numbers(&[72])),
        case("argument_read_before_call()", &[], numbers(&[781])),
        case("tuple_targets()", &[], numbers(&[12345, 1, 2])),
        case("stores_left_to_right()", &[], numbers(&[2, 10, 99])),
        case("tuple_results()", &[], numbers(&[3, 4, 34])),
        case("and_or()", &[], numbers(&[13567])),
        case("conditional(bool)", &[1], numbers(&[2, 12])),
        case("conditional(bool)", &[0], numbers(&[3, 13])),
        case(&u("zero_then_index", 2), &[0, 9], Expect::Panics(0x12)),
        case(&u("zero_then_index", 2), &[1, 9], Expect::Panics(0x32)),
        case(&u("zero_then_index", 2), &[2, 1], numbers(&[5])),
        case(&u("index_then_zero", 2), &[0, 9], Expect::Panics(0x32)),
        case(&u("index_then_zero", 2), &[0, 0], Expect::Panics(0x12)),
        case("overflow_then_reject(uint8)", &[255], Expect::Panics(0x11)),
        case("overflow_then_reject(uint8)", &[1], Expect::Rejects),
        case("reject_then_overflow(uint8)", &[255], Expect::Rejects),
        case(&u("value_before_index", 2), &[0, 9], Expect::Panics(0x12)),
        case(&u("value_before_index", 2), &[1, 9], Expect::Panics(0x32)),
        case(&u("value_before_index", 2), &[1, 0], numbers(&[6])),
        case(&u("nested_index", 2), &[9, 0], Expect::Panics(0x32)),
        case(&u("nested_index", 2), &[0, 0], Expect::Panics(0x12)),
        case(&u("nested_index", 2), &[0, 3], Expect::Panics(0x32)),
        case(&u("nested_index", 2), &[1, 6], numbers(&[4])),
        case("dirty_then_zero(uint8)", &[0], Expect::Panics(0x12)),
    ];
    // Slot 2 holds a word that is no `uint8`.
    let dirty = [
        case("dirty_then_zero(uint8)", &[0], Expect::Rejects),
        case("dirty_then_overflow(uint8)", &[255], Expect::Rejects),
        case("overflow_then_dirty(uint8)", &[255], Expect::Panics(0x11)),
        case("overflow_then_dirty(uint8)", &[1], Expect::Rejects),
        case("dirty_compound(uint8)", &[0], Expect::Rejects),
    ];
    let node = Node::start_without_tracing(&tools().1).unwrap();
    for profile in Profile::ALL {
        let (at, _) = node.deploy(&compile(programs::ORDER, None, profile).creation).unwrap();
        check_cases(&node, &at, &cases, profile);
        node.set_storage_at(&at, 2, to_word(&big(256))).unwrap();
        check_cases(&node, &at, &dirty, profile);
        let mined = node.transact(&at, &selector("events()"), 0).unwrap();
        let topic = keccak256(b"Pair(uint256,uint256,uint256)");
        let logs: Vec<_> = mined.logs.iter().map(|l| (l.topics.clone(), l.data.clone())).collect();
        let log = |x, y, z| (vec![topic, to_word(&big(y))], words(&[big(x), big(z)]));
        assert_eq!(logs, [log(1, 2, 3), log(123, 0, 4)], "{profile}");
        assert_eq!(node.storage_at(&at, 0).unwrap(), to_word(&big(1234)), "{profile}");
    }
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn structs_and_arrays_are_values() {
    let nested = |ys: usize, sum: usize| returns(&[big(1), big(4), big(ys), int(-5), big(sum)]);
    let cases = vec![
        case("copies()", &[], numbers(&[1, 9])),
        case("swap()", &[], numbers(&[3, 4, 1, 2])),
        case(&u("swap_words", 2), &[5, 6], numbers(&[6, 5])),
        case("element_copy()", &[], numbers(&[3, 4, 7])),
        case(&u("swap_elements", 2), &[0, 2], numbers(&[563412])),
        case(&u("swap_elements", 2), &[1, 1], numbers(&[123456])),
        case(&u("swap_elements", 2), &[0, 3], Expect::Panics(0x32)),
        case("self_call()", &[], numbers(&[213])),
        case("mutable_parameter()", &[], numbers(&[16, 1, 2])),
        case("iterate_copy()", &[], numbers(&[123, 7])),
        case("iterate_rows()", &[], numbers(&[1234])),
        case("nested(uint8,uint8)", &[4, 0], nested(50, 11)),
        case("nested(uint8,uint8)", &[4, 1], nested(60, 12)),
        case("nested(uint8,uint8)", &[4, 2], Expect::Panics(0x32)),
        case("choose(bool)", &[1], numbers(&[11, 1])),
        case("choose(bool)", &[0], numbers(&[13, 1])),
        case("mixed_tuple()", &[], numbers(&[45, 9, 54])),
        case(&u("repeated", 2), &[6, 4], numbers(&[202])),
        case(&u("repeated", 2), &[7, 0], Expect::Panics(0x32)),
        case(&u("repeated", 2), &[0, 5], Expect::Panics(0x32)),
        case("zeroed()", &[], numbers(&[0])),
        case(&u("to_color", 1), &[2], numbers(&[2])),
        case(&u("to_color", 1), &[3], Expect::Panics(0x21)),
        case(&u("to_color", 1), &[256], Expect::Panics(0x21)),
        case("store_color(uint8)", &[2], numbers(&[2])),
        case("store_color(uint8)", &[3], Expect::Rejects),
        case("load_color()", &[], numbers(&[0])),
        case("index_small(uint8)", &[2], numbers(&[7])),
        case("index_small(uint8)", &[3], Expect::Panics(0x32)),
        case("asserts(bool)", &[1], numbers(&[])),
        case("asserts(bool)", &[0], Expect::Panics(0x01)),
        case("requires(bool)", &[1], numbers(&[])),
        case("requires(bool)", &[0], Expect::Rejects),
        case("requires(bool)", &[2], Expect::Rejects),
        case("reverts()", &[], Expect::Rejects),
    ];
    run(&[Suite { source: programs::VALUES.to_owned(), cases }], None);
}

/// `SHARING` with an entry point `wide`, which swaps two entries while 18 locals are alive, so its words are in memory.
fn sharing() -> String {
    let locals: String = (0..18).map(|i| format!("        let l{i} = j + {i};\n")).collect();
    let sum: Vec<String> = (0..18).map(|i| format!("l{i}")).collect();
    let wide = format!(
        "    fn wide(j: uint256, k: uint256) external -> (uint256, uint256) {{\n{locals}        m[j] = 3;\n        (m[j], m[k]) = (m[k], m[j]);\n        return (m[j] * 10 + m[k], {});\n    }}\n",
        sum.join(" + ")
    );
    programs::SHARING.replace("WIDE", &wide)
}

#[test]
fn an_assignment_hashes_each_entry_once() {
    let text = generate(&sharing(), None);
    let hashes = |name: &str| {
        let body = text.split_once(&format!("function fn$Sharing${name}(")).unwrap().1;
        body[..body.find("function").unwrap()].matches("map_slot(").count()
    };
    // Two stores before the assignment and two loads after it.
    assert_eq!(hashes("swap"), 2 + 2 + 2, "{text}");
    // The first target changes the second's key, so nothing is shared.
    assert_eq!(hashes("moving_key"), 1 + 2 + 2, "{text}");
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn sharing_a_slot_is_unobservable() {
    let cases = vec![
        case(&u("take", 2), &[5, 9], numbers(&[8])),
        case(&u("take", 2), &[5, 0], Expect::Panics(0x11)),
        case(&u("swap", 2), &[1, 2], numbers(&[4, 3])),
        case(&u("swap", 2), &[1, 1], numbers(&[4, 4])),
        case(&u("moving_key", 1), &[7], numbers(&[8, 5, 6])),
        case(&u("read_then_call", 1), &[7], numbers(&[3])),
        case(&u("call_then_read", 1), &[7], numbers(&[13])),
        case(&u("nested", 1), &[3], numbers(&[12])),
        case(&u("nested", 1), &[0], numbers(&[1])),
        case(&u("mark", 1), &[4], numbers(&[1])),
        case(&u("wide", 2), &[1, 2], numbers(&[3, 18 + 153])),
    ];
    let node = Node::start_without_tracing(&tools().1).unwrap();
    for profile in Profile::ALL {
        let (at, _) = node.deploy(&compile(&sharing(), None, profile).creation).unwrap();
        check_cases(&node, &at, &cases, profile);
        node.set_storage_word(&at, &mapping(2, &[big(4)]), to_word(&big(256))).unwrap();
        check_cases(&node, &at, &[case(&u("mark", 1), &[4], Expect::Rejects)], profile);
    }
}

/// Missing calldata reads as zeros, so three bytes can match a selector that ends in one: `f477()` is 0x8c6a0b00.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn a_call_too_short_for_a_selector_reverts() {
    let source =
        "contract C { fn f477() external pure -> uint256 { return 1; } fn g() external pure -> uint256 { return 2; } }";
    assert_eq!(selector("f477()"), [0x8c, 0x6a, 0x0b, 0]);
    let node = Node::start_without_tracing(&tools().1).unwrap();
    for profile in Profile::ALL {
        let (at, _) = node.deploy(&compile(source, None, profile).creation).unwrap();
        for (signature, value) in [("f477()", 1), ("g()", 2)] {
            let whole = case(signature, &[], numbers(&[value]));
            let short = (0..4).map(|len| Case {
                what: format!("{len} bytes of {signature}"),
                data: whole.data[..len].to_vec(),
                want: Expect::Rejects,
            });
            check_cases(&node, &at, &short.collect::<Vec<_>>(), profile);
            check_cases(&node, &at, &[whole], profile);
        }
    }
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn loops_and_recursion() {
    let cases = vec![
        case("range8(uint8,uint8)", &[253, 255], numbers(&[2, 254])),
        case("range8(uint8,uint8)", &[0, 255], numbers(&[255, 254])),
        case("range8(uint8,uint8)", &[5, 5], numbers(&[0, 0])),
        case("range8(uint8,uint8)", &[9, 3], numbers(&[0, 0])),
        case("near_max()", &[], numbers(&[6])),
        case(&u("skips", 1), &[20], numbers(&[1357])),
        case(&u("skips", 1), &[4], numbers(&[13])),
        case("skips_array()", &[], numbers(&[134])),
        case("bounds_once()", &[], numbers(&[6])),
        case(&u("collatz", 1), &[6], numbers(&[8])),
        case(&u("collatz", 1), &[27], numbers(&[111])),
        case(&u("returns_early", 1), &[6], numbers(&[3])),
        case(&u("returns_early", 1), &[7], numbers(&[99])),
        case(&u("parity", 1), &[10], numbers(&[1])),
        case(&u("parity", 1), &[7], numbers(&[0])),
        case(&u("recurse", 1), &[10], numbers(&[36, 20, 10])),
        case(&u("fibonacci", 1), &[15], numbers(&[610])),
        case(&u("churn", 1), &[1000], numbers(&[1_001_000])),
        case(&u("count", 1), &[1000], numbers(&[499_500])),
        case(&u("sum_array", 1), &[1000], numbers(&[4500])),
    ];
    let node = Node::start_without_tracing(&tools().1).unwrap();
    for profile in Profile::ALL {
        let (at, _) = node.deploy(&compile(programs::FLOW, None, profile).creation).unwrap();
        check_cases(&node, &at, &cases, profile);
        for name in ["count", "wrapping_count", "sum_array", "churn"] {
            let gas = |n: usize| {
                let data = [selector(&u(name, 1)).as_slice(), &words(&[big(n)])].concat();
                let mined: Mined = node.transact(&at, &data, 0).unwrap();
                assert!(mined.success, "{name}({n})");
                mined.gas_used
            };
            let (none, half, full) = (gas(0), gas(200), gas(400));
            println!("{profile} {name}: {none} gas for 0 iterations, {} per iteration", (full - none) / 400);
            // Memory that grew with the count would make the second half dearer than the first.
            let (first, second) = (half - none, full - half);
            assert!(second * 100 <= first * 102, "{profile} {name}: {first} then {second} gas");
        }
    }
}

/// The least a program can hold, and names that Yul or lowering also use.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn empty_contracts_and_clashing_names_compile() {
    let clashing = "
fn panic_(add: uint256) pure -> uint256 { return add; }
library element { fn repeat(frame: uint256, out: uint256) pure -> uint256 { return frame / out; } }
contract my_Contract {
    fn mload(args: uint256, r_0: uint256) external pure -> uint256 {
        let t_1 = panic_(args);
        let mut mstore: uint256 = 0;
        for p in [t_1, r_0] { mstore += p; }
        return element.repeat(mstore, r_0);
    }
}";
    let unknown = || vec![case("mstore()", &[], Expect::Rejects)];
    run(
        &[
            Suite { source: "contract Empty { }".to_owned(), cases: unknown() },
            Suite {
                source: "contract Stored { storage x: uint256; constructor() { x = 1; } }".to_owned(),
                cases: unknown(),
            },
            // The object of the deployed code is called `Runtime` too.
            Suite {
                source: "contract Runtime { constructor() { } fn one() external pure -> uint256 { return 1; } }"
                    .to_owned(),
                cases: vec![case("one()", &[], numbers(&[1]))],
            },
            Suite { source: clashing.to_owned(), cases: vec![case(&u("mload", 2), &[6, 2], numbers(&[4]))] },
        ],
        None,
    );
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn large_functions_compile_and_run() {
    let suite = stack::suite();
    let source = suite.source.clone();
    let mut suites = vec![suite];
    suites.extend((0..=10).map(stack::boundary));
    run(&suites, None);
    let node = Node::start_without_tracing(&tools().1).unwrap();
    for profile in Profile::ALL {
        let (at, _) = node.deploy(&compile(&source, None, profile).creation).unwrap();
        let data = [selector("emits(uint256)").as_slice(), &words(&[big(10)])].concat();
        let mined = node.transact(&at, &data, 0).unwrap();
        let want: Vec<BigUint> = [11, 11, 12, 13, 14, 15, 16, 18].map(big).to_vec();
        assert_eq!(mined.logs.len(), 1);
        assert_eq!(mined.logs[0].data, words(&want), "{profile}");
    }
}

/// Lowering decides which functions fit the stack before solc runs. Both answers must occur around the limit.
#[test]
fn functions_past_the_stack_limit_use_memory() {
    let text = generate(&stack::boundary(4).source, None);
    let spilled = |locals: usize| {
        let body = text.split_once(&format!("function fn$Edge$f{locals}(")).unwrap().1;
        body[..body.find("function").unwrap()].contains("let frame := mload(64)")
    };
    assert!(!spilled(0) && spilled(16), "{text}");
}

/// solc moves no variable to memory if a function on a cycle does not fit the stack, so such a function holds none.
#[test]
fn a_function_on_a_cycle_keeps_its_control_flow_and_cyclic_calls() {
    let source = "contract C {
    fn odd(n: uint256, xs: [uint256; 3]) internal pure -> bool { if n == 0 { return false; } return even(n - 1, xs); }
    fn even(n: uint256, xs: [uint256; 3]) internal pure -> bool {
        let mut sum = xs[n % 3];
        while sum > 9 { sum /= 2; if sum == 11 { return odd(sum % 2, [sum; 3]); } }
        return n == 0 || odd(n - 1, xs);
    }
    fn go(n: uint256) external pure -> bool { return even(n, [n, 7, 40]); }
}";
    let text = generate(source, None);
    for name in ["odd", "even"] {
        let body =
            text.split_once(&format!("function fn$C${name}(args, out) {{")).unwrap().1.split_once("// ").unwrap().0;
        let own = [format!("fn$C${name}$"), "fn$C$odd(".to_owned(), "fn$C$even(".to_owned()];
        let calls = body.lines().filter(|l| l.contains("fn$") || l.contains("checked_") || l.contains("element("));
        let foreign: Vec<&str> = calls.filter(|l| !own.iter().any(|name| l.contains(name.as_str()))).collect();
        assert!(foreign.is_empty() && body.contains(&own[0]), "{name}: {foreign:?}\n{text}");
    }
    // A part may leave, so solc inlines none of them.
    let parts = text.matches("$1(").count() + text.matches("$2(").count();
    assert!(parts >= 8 && text.contains("if callvalue() { leave }"), "{text}");
}

#[test]
#[ignore = "needs the pinned solc"]
fn programs_that_solc_once_rejected_compile() {
    parallel(2 * deep::PROGRAMS.len(), |i| {
        let ((what, source), profile) = (deep::PROGRAMS[i / 2], Profile::ALL[i % 2]);
        println!("{what}, {profile}: {} bytes", compile(source, None, profile).runtime.len());
    });
}

#[test]
fn reread_cases_cover_both_layouts() {
    let text = generate(&stack::rereads().source, None);
    assert!(text.contains("let v_r_"), "no function keeps its words on the stack");
    // The extra locals are in the frame, so no function that has them declares one as a variable.
    assert!(!text.contains("let v_k"), "{text}");
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn a_value_read_once_ignores_later_changes() {
    run(&[stack::rereads()], None);
}

/// The most parameters that the checker admits, all of them alive at once.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn items_take_up_to_eight_words() {
    for words in [3, 8] {
        let (suite, export) = deep::wide_items(words);
        run(&[suite], Some(&export));
    }
}

/// The Solidity slot of a mapping entry, keys outermost first.
fn mapping(slot: usize, keys: &[BigUint]) -> [u8; 32] {
    keys.iter().fold(to_word(&big(slot)), |slot, key| keccak256(&[to_word(key), slot].concat()))
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn construction_storage_and_the_abi_boundary() {
    let node = Node::start_without_tracing(&tools().1).unwrap();
    let alice = BigUint::from_bytes_be(&[0xaa; 20]);
    let tag = big(0xabcdef) << 232u32;
    let args = [alice.clone(), big(1000), int(-7), tag.clone(), big(1)];
    for profile in Profile::ALL {
        let creation = compile(programs::STATE, None, profile).creation;
        let with = |tail: &[u8]| [creation.as_slice(), tail].concat();
        let (at, _) = node.deploy(&with(&words(&args))).unwrap();
        let (trailing, _) = node.deploy(&with(&[words(&args), vec![7; 40]].concat())).unwrap();
        let state = returns(&[alice.clone(), big(1000), int(-2), big(1), tag.clone(), big(1000)]);
        for to in [&at, &trailing] {
            check_cases(
                &node,
                to,
                &[case("state()", &[], Expect::Returns(words(&[])))].map(|c| Case { want: state.clone(), ..c }),
                profile,
            );
        }
        // Slots follow the declaration order.
        let slots = [alice.clone(), big(1000), int(-2), big(1), tag.clone(), big(0)];
        for (slot, want) in slots.iter().enumerate() {
            assert_eq!(node.storage_at(&at, slot as u64).unwrap(), to_word(want), "{profile}: slot {slot}");
        }
        assert_eq!(node.storage_word(&at, &mapping(5, std::slice::from_ref(&alice))).unwrap(), to_word(&big(1000)));

        let refused = |i: usize, v: BigUint| {
            let mut bad = args.to_vec();
            bad[i] = v;
            words(&bad)
        };
        let short = words(&args);
        for (what, tail) in [
            ("no arguments", vec![]),
            ("a missing byte", short[..short.len() - 1].to_vec()),
            ("a dirty address", refused(0, big(1) << 160u32)),
            ("a rejected start", refused(1, big(13))),
            ("a dirty int16", refused(2, big(40000))),
            ("dirty bytes3", refused(3, &tag + 1u8)),
            ("a dirty bool", refused(4, big(2))),
        ] {
            assert!(node.deploy(&with(&tail)).is_err(), "{profile}: {what} deployed");
        }

        let send = |signature: &str, args: &[BigUint]| {
            node.transact(&at, &[selector(signature).as_slice(), &words(args)].concat(), 0).unwrap()
        };
        let keys = [big(0xbeef) << 240u32, big(1), int(-3)];
        assert!(send("put(bytes2,bool,int8,uint64)", &[&keys[..], &[big(77)]].concat()).success);
        assert_eq!(node.storage_word(&at, &mapping(6, &keys)).unwrap(), to_word(&big(77)), "{profile}");
        assert!(send("add(address,uint256)", &[alice.clone(), big(5)]).success);
        check_cases(
            &node,
            &at,
            &[
                Case::new("get(bytes2,bool,int8)", &keys, numbers(&[77])),
                Case::new("get(bytes2,bool,int8)", &[keys[0].clone(), big(0), int(-3)], numbers(&[0])),
                Case::new("get(bytes2,bool,int8)", &[keys[0].clone(), big(1), big(253)], Expect::Rejects),
                Case::new("get(bytes2,bool,int8)", &[big(1), big(1), int(-3)], Expect::Rejects),
                Case::new("balance(address)", std::slice::from_ref(&alice), numbers(&[1005])),
                Case::new("balance(address)", &[&alice + (big(1) << 160u32)], Expect::Rejects),
                Case::new("add(address,uint256)", &[alice.clone(), int(-1)], Expect::Panics(0x11)),
            ],
            profile,
        );

        let this = BigUint::parse_bytes(&at.as_bytes()[2..], 16).unwrap();
        let mined = send("many(uint8,uint256)", &[big(1), big(8)]);
        let logs: Vec<_> = mined.logs.iter().map(|l| (l.topics.clone(), l.data.clone())).collect();
        let topic = keccak256(b"Many(uint8,uint256,uint256,bool,address)");
        let many = (vec![topic, to_word(&big(9))], words(&[big(1), big(8), big(1), this]));
        assert_eq!(logs, [many, (vec![keccak256(b"Bare()")], vec![])], "{profile}");
        let undone = send("undone()", &[]);
        assert!(!undone.success && undone.logs.is_empty());
        assert_eq!(node.storage_at(&at, 1).unwrap(), to_word(&big(1000)));

        // Calldata: short or unknown calls and sent value revert, and extra bytes are ignored.
        let balance = [selector("balance(address)").as_slice(), &words(std::slice::from_ref(&alice))].concat();
        let state_call = selector("state()").to_vec();
        let calls: Vec<(Vec<u8>, u64, Expect)> = vec![
            (balance.clone(), 1, Expect::Rejects),
            (balance[..35].to_vec(), 0, Expect::Rejects),
            ([balance, vec![0xff; 33]].concat(), 0, numbers(&[1005])),
            (state_call[..3].to_vec(), 0, Expect::Rejects),
            (vec![], 0, Expect::Rejects),
            (vec![1, 2, 3, 4], 0, Expect::Rejects),
        ];
        for (data, value, want) in calls {
            assert_eq!(
                node.call(&at, &data, value).unwrap(),
                want.outcome(),
                "{profile}: 0x{} with {value} wei",
                hex::encode(&data)
            );
        }
    }
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn items_take_whole_words() {
    let export = load_export("word_math/real-word_math");
    let source = "
item mul_words(uint256, uint256) -> (uint256);
item div_words(uint256, uint64) -> (uint256);
contract Items {
    fn mul(a: uint256, b: uint256) external pure -> uint256 { return mul_words(a, b); }
    fn div(a: uint256, d: uint64) external pure -> uint256 { return div_words(a, d); }
    fn both(a: uint256, b: uint256, d: uint64) external pure -> uint256 { return div_words(mul_words(a, b), d) + 1; }
    fn order(a: uint256, d: uint64) external pure -> uint256 { return a / (a - a) + div_words(a, d); }
}";
    let max = int(-1);
    let wide = (big(1) << 200u32) + 5u8;
    let (m2, d2, b3) = ("mul(uint256,uint256)", "div(uint256,uint64)", "both(uint256,uint256,uint64)");
    let cases = vec![
        Case::new(m2, &[wide.clone(), big(3)], returns(&[&wide * 3u8])),
        Case::new(m2, &[max.clone(), big(1)], returns(std::slice::from_ref(&max))),
        Case::new(m2, &[max.clone(), big(2)], Expect::Rejects),
        Case::new(d2, &[max.clone(), big(10)], returns(&[&max / 10u8])),
        Case::new(d2, &[max.clone(), big(0)], Expect::Rejects),
        Case::new(d2, &[big(9), big(1) << 64u32], Expect::Rejects),
        Case::new(b3, &[wide.clone(), big(14), big(7)], returns(&[&wide * 2u8 + 1u8])),
        Case::new("order(uint256,uint64)", &[big(5), big(0)], Expect::Panics(0x12)),
    ];
    run(&[Suite { source: source.to_owned(), cases }], Some(&export));

    let export = load_export("lang/real-batch_lib");
    let source = "
item move_balance(uint256, uint256, uint256) -> (uint256, uint256);
contract Move {
    storage from: uint256;
    storage to: uint256;
    fn go(a: uint256, b: uint256, v: uint256) external -> (uint256, uint256, uint256) {
        (from, to) = (a, b);
        (from, to) = move_balance(from, to, v);
        let (x, _) = move_balance(from, to, 0);
        return (from, to, x);
    }
}";
    let go = u("go", 3);
    let high = big(1) << 130u32;
    let cases = vec![
        Case::new(&go, &[&high + 1u8, big(4), big(2)], returns(&[&high - 1u8, big(6), &high - 1u8])),
        Case::new(&go, &[big(1), big(4), big(2)], Expect::Rejects),
    ];
    run(&[Suite { source: source.to_owned(), cases }], Some(&export));
}

/// `fn$help$2` is the second `help`, and would be the second part of the first one.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn a_part_of_a_function_takes_no_other_functions_name() {
    let first = "import { other } from \"./b.barchan\";
fn help(n: uint256) pure -> uint256 {
    let mut a = n + 1;
    if n > 5 { a += 2; }
    if n > 0 { a += help(n - 1); }
    if n > 7 { a += 3; }
    return a;
}
contract C { fn run(n: uint256) external pure -> uint256 { return help(n) * 1000 + other(n); } }";
    let second = "fn help(n: uint256) pure -> uint256 { return n / 2; }
fn other(n: uint256) pure -> uint256 { return help(n); }";
    let program = lang_common::check_files(&[("a.barchan", first), ("b.barchan", second)]).unwrap();
    let yul = yul::generate(&program, None, Profile::Default).unwrap();
    let names: Vec<&str> = yul.lines().filter_map(|l| l.trim().strip_prefix("function ")?.split('(').next()).collect();
    assert!(names.contains(&"fn$help$2") && names.contains(&"fn$help$3"), "{names:?}");
    let distinct: std::collections::BTreeSet<&&str> = names.iter().collect();
    assert_eq!(names.len(), distinct.len(), "{names:?}");
    // For 8, the sum of n + 1 over 8, 7, …, 0 is 45. Each of 8, 7 and 6 adds 2, and 8 adds 3.
    let cases = [case(&u("run", 1), &[8], numbers(&[54_004])), case(&u("run", 1), &[0], numbers(&[1000]))];
    for profile in Profile::ALL {
        let node = Node::start(&tools().1).unwrap();
        let built = solc::compile(&tools().0, "program.yul", &yul::object(&program), &yul, profile).unwrap();
        check_cases(&node, &node.deploy(&built.creation).unwrap().0, &cases, profile);
    }
}
