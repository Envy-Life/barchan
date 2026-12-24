//! RFC 0030: the program checker, on source text. Tables say what each rule refuses and where. The other tests say
//! what a checked program contains and which function runs.
//!
//! The ignored tests compare the checker with the pinned solc (`BARCHAN_SOLC`).

#[path = "lang_check/cases.rs"]
mod cases;
#[path = "lang_check/data.rs"]
mod data;
#[path = "lang_check/evm.rs"]
mod evm;
#[path = "lang_check/getters.rs"]
mod getters;
#[path = "lang_check/immutables.rs"]
mod immutables;
#[path = "common/lang.rs"]
mod lang_common;
#[path = "lang_check/limits.rs"]
mod limits;
#[path = "lang_check/overloads.rs"]
mod overloads;
#[path = "lang_check/solc.rs"]
mod solc;
#[path = "lang_check/solc_evm.rs"]
mod solc_evm;

use num_bigint::BigUint;

use barchan::address::Address;
use barchan::lang::interp::{Machine, Outcome};
use barchan::lang::ir::{ExprKind, Program, StmtKind, Ty};

use lang_common::check_files;

const ROOT: &str = "contract.barchan";

/// Compiles a source in which a line `--- path` starts another file.
fn compile_all(source: &str) -> Result<Program, String> {
    let mut parts = source.split("\n--- ");
    let root = (ROOT, parts.next().unwrap());
    check_files(&[root].into_iter().chain(parts.map(|p| p.split_once('\n').unwrap())).collect::<Vec<_>>())
}

fn compile_ok(source: &str) -> Program {
    compile_all(source).unwrap_or_else(|e| panic!("{e}\n{source}"))
}

fn in_contract(source: &str) -> String {
    format!("contract C {{\n{source}\n}}")
}

fn in_function(source: &str) -> String {
    let params = "u: uint8, i: int8, b: bytes2, a: address, e: E, w: uint256, t: bool";
    let types = "enum E { A, B }\nstruct S { a: uint8, b: uint256 }";
    let storage = "storage s: uint256;\nstorage m: address => uint8 => uint256;";
    format!("{types}\ncontract C {{\n{storage}\nfn f({params}) internal {{\n{source}\n}}\n}}")
}

fn refuses(cases: &[(&str, &str)], wrap: impl Fn(&str) -> String) {
    let mut wrong = vec![];
    for (source, expected) in cases {
        let found = compile_all(&wrap(source)).map_or_else(|e| e, |_| "accepted".to_owned());
        if found != *expected {
            wrong.push(format!("{source}\n  expected {expected}\n  found    {found}"));
        }
    }
    assert!(wrong.is_empty(), "{} of {}:\n{}", wrong.len(), cases.len(), wrong.join("\n"));
}

#[test]
fn refuses_expressions() {
    refuses(cases::EXPRESSIONS, in_function);
}

#[test]
fn refuses_statements() {
    refuses(cases::STATEMENTS, in_function);
}

#[test]
fn refuses_members() {
    refuses(cases::MEMBERS, in_contract);
}

#[test]
fn refuses_files() {
    refuses(cases::FILES, str::to_owned);
}

#[test]
fn accepts() {
    cases::ACCEPTED_STATEMENTS.iter().for_each(|s| drop(compile_ok(&in_function(s))));
    cases::ACCEPTED_MEMBERS.iter().for_each(|s| drop(compile_ok(&in_contract(s))));
    cases::ACCEPTED_FILES.iter().for_each(|s| drop(compile_ok(s)));
}

/// `docs/language.md`: an enum has at most 256 variants, as in Solidity. `solc::enum_sizes_match_solc` asks solc.
#[test]
fn an_enum_has_at_most_256_variants() {
    let compile_enum = |count: usize| {
        let variants: Vec<String> = (0..count).map(|i| format!("V{i}")).collect();
        let last = variants.last().unwrap();
        check_files(&[
            (ROOT, "import { Big } from \"big.barchan\";\ncontract C { fn last() external pure -> Big { return Big.LAST; } }"
                .replace("LAST", last).as_str()),
            ("big.barchan", &format!("const FIRST: uint8 = 1;\nenum Big {{ {} }}", variants.join(", "))),
        ])
    };
    let program = compile_enum(256).unwrap();
    assert_eq!(program.enums[0].variants.len(), 256);
    let mut machine = machine(&program);
    assert_eq!(run(&mut machine, Some("C.last"), &[]), BigUint::from(255u8));
    let expected = "big.barchan:2:6: enum `Big` has 257 variants, and the most is 256";
    assert_eq!(compile_enum(257).unwrap_err(), expected);
}

/// The deepest input that the parser admits, and one that nests constants as far as the checker admits.
#[test]
fn limits_nesting_without_exhausting_the_stack() {
    let nested = |n: usize| {
        let open = "a[".repeat(n);
        let source = format!("fn f(a: [uint8; 4]) internal pure -> uint8 {{ return {open}0{}; }}", "]".repeat(n));
        check_files(&[(ROOT, &in_contract(&source))])
    };
    nested(100).unwrap();
    assert!(nested(1000).unwrap_err().contains("deep"));

    let structs = |n: usize, reverse: bool| {
        let mut lines: Vec<String> = (1..n).map(|i| format!("struct S{i} {{ a: S{} }}", i - 1)).collect();
        lines.push("struct S0 { a: uint8 }".to_owned());
        if reverse {
            lines.reverse();
        }
        check_files(&[(ROOT, &format!("{} contract C {{ }}", lines.join("\n")))])
    };
    let sums = "+ 0".repeat(100);
    let constants = |n: usize, reverse: bool| {
        let mut lines: Vec<String> = (1..n)
            .map(|i| format!("const C{i}: uint8 = C{} {sums};", i - 1))
            .chain(["const C0: uint8 = 1;".into()])
            .collect();
        if reverse {
            lines.reverse();
        }
        check_files(&[(ROOT, &format!("{} contract C {{ }}", lines.join("\n")))])
    };
    for reverse in [false, true] {
        structs(60, reverse).unwrap();
        assert!(structs(500, reverse).unwrap_err().contains("types nest more than 64 deep"));
        constants(60, reverse).unwrap();
        assert!(constants(500, reverse).unwrap_err().contains("more than 64 deep"));
    }

    let contracts = |n: usize| {
        let lines: Vec<String> = (1..n).map(|i| format!("abstract contract A{i} is A{} {{ }}", i - 1)).collect();
        check_files(&[(
            ROOT,
            &format!("abstract contract A0 {{ }}\n{}\ncontract C is A{} {{ }}", lines.join("\n"), n - 1),
        )])
    };
    assert_eq!(contracts(100).unwrap().linearization.len(), 101);
}

fn entry<'p>(program: &'p Program, name: &str) -> &'p str {
    let entry = program.entries.iter().find(|e| e.name == name).unwrap_or_else(|| panic!("no entry `{name}`"));
    &program.functions[entry.function].name
}

const DIAMOND: &str = r#"
import { Left } from "left.barchan";
import { Right } from "right.barchan";
contract Leaf is Left, Right layout whole {
    storage leaf: uint8;
    fn trace(x: uint256) internal override(Left, Right) -> uint256 { return super.trace(x * 10 + 4); }
    fn run() external -> uint256 { return trace(0); }
    fn left() external -> uint256 { return Left.trace(0); }
    fn name() public pure override -> uint8 { return 4; }
    fn unused() internal { }
}
--- left.barchan
import { Root } from "root.barchan";
abstract contract Left is Root {
    storage left_: uint16;
    fn trace(x: uint256) internal virtual override -> uint256 { return super.trace(x * 10 + 2); }
}
--- root.barchan
abstract contract Root {
    storage root: address => uint256;
    storage private count: bool;
    fn trace(x: uint256) internal virtual -> uint256 { root[this] = x; return x * 10 + 1; }
    fn name() external pure virtual -> uint8 { return 1; }
    fn who() external view -> uint256 { return root[this]; }
    fn never() internal { }
}
--- right.barchan
import { Root } from "root.barchan";
abstract contract Right is Root {
    storage right: bytes4;
    fn trace(x: uint256) internal virtual override -> uint256 { return super.trace(x * 10 + 3); }
}
"#;

fn machine(program: &Program) -> Machine<'_> {
    Machine::new(program, None, Address([1; 20])).unwrap()
}

/// Runs an entry point or the constructor, and returns the result as a number.
fn run(machine: &mut Machine, name: Option<&str>, args: &[u32]) -> BigUint {
    let caller = Address([0xca; 20]);
    let args: Vec<BigUint> = args.iter().map(|a| BigUint::from(*a)).collect();
    let outcome = match name {
        Some(name) => machine.call_function(caller, name, &args),
        None => machine.construct(caller, &args),
    };
    match outcome.unwrap() {
        Outcome::Returned { data, .. } => BigUint::from_bytes_be(&data),
        reverted @ Outcome::Reverted { .. } => panic!("{name:?}: {reverted:?}"),
    }
}

#[test]
fn a_diamond_runs_each_override_once() {
    let program = compile_ok(DIAMOND);
    assert_eq!(program.name, "Leaf");
    assert_eq!(program.linearization, ["Leaf", "Right", "Left", "Root"]);
    let names: Vec<&str> = program.entries.iter().map(|e| e.name.as_str()).collect();
    assert_eq!(names, ["left", "name", "run", "who"]);
    assert_eq!(entry(&program, "name"), "Leaf.name");
    assert_eq!(entry(&program, "who"), "Root.who");
    let slots: Vec<(&str, &str, String)> =
        program.storage.iter().map(|f| (f.contract.as_str(), f.name.as_str(), f.slot.to_string())).collect();
    let expected =
        [("Root", "root", 0), ("Root", "count", 1), ("Left", "left_", 2), ("Right", "right", 3), ("Leaf", "leaf", 4)]
            .map(|(contract, name, slot)| (contract, name, slot.to_string()));
    assert_eq!(slots, expected);
    // Nothing calls `unused` or `never`.
    let mut functions: Vec<&str> = program.functions.iter().map(|f| f.name.as_str()).collect();
    functions.sort_unstable();
    let reached =
        ["Leaf.left", "Leaf.name", "Leaf.run", "Leaf.trace", "Left.trace", "Right.trace", "Root.trace", "Root.who"];
    assert_eq!(functions, reached);
    assert!(program.constructor.is_none());

    let mut machine = machine(&program);
    // `super` in `Right` runs `Left`, which `Right` does not know.
    assert_eq!(run(&mut machine, Some("Leaf.run"), &[]), BigUint::from(4321u32));
    assert_eq!(run(&mut machine, Some("Leaf.left"), &[]), BigUint::from(21u32));
    assert_eq!(run(&mut machine, Some("Root.who"), &[]), BigUint::from(2u32));
}

#[test]
fn base_arguments_are_evaluated_before_any_constructor_body() {
    let source = "
abstract contract Log {
    storage log: uint256;
    fn note(x: uint256) internal -> uint256 { log = log * 10 + x; return x; }
    fn read() external view -> uint256 { return log; }
}
abstract contract A is Log { constructor(x: uint256) { note(x); } }
abstract contract B is A { constructor(mut x: uint256) A(note(x + 1)) { x = 9; note(5); } }
abstract contract D is Log { constructor() { note(6); } }
contract C is B, D { constructor(y: uint256) B(note(y)) { note(7); if y == 1 { return; } note(8); } }";
    let program = compile_ok(source);
    assert_eq!(program.linearization, ["C", "D", "B", "A", "Log"]);
    let constructor = &program.functions[program.constructor.unwrap()];
    assert_eq!(constructor.name, "C.constructor");
    assert_eq!(constructor.params.len(), 1);
    let mut machine = machine(&program);
    run(&mut machine, None, &[1]);
    // B's argument, A's argument, then the bodies of A, B, D and C.
    assert_eq!(run(&mut machine, Some("Log.read"), &[]), BigUint::from(122_567_u32));
}

/// Each argument uses the parameters of the constructor that gives it.
#[test]
fn base_arguments_use_their_own_constructors_parameters() {
    let source = "
abstract contract A { storage a: uint256; constructor(x: uint256) { a = x; } }
abstract contract B is A { storage b: uint256; constructor(p: uint256) A(p + 1) { b = p; } }
contract C is B {
    constructor(y: uint256) B(y * 10) { }
    fn first() external view -> uint256 { return a; }
    fn second() external view -> uint256 { return b; }
}";
    let program = compile_ok(source);
    let mut machine = machine(&program);
    run(&mut machine, None, &[7]);
    assert_eq!(run(&mut machine, Some("C.first"), &[]), BigUint::from(71u8));
    assert_eq!(run(&mut machine, Some("C.second"), &[]), BigUint::from(70u8));
}

#[test]
fn a_constant_condition_picks_its_arm() {
    let source = "
const YES: uint8 = true ? 1 : 2;
const NO: uint8 = false ? 1 : 2;
contract C { fn f() external pure -> uint256 { return uint256(YES) * 10 + NO; } }";
    let program = compile_ok(source);
    assert_eq!(run(&mut machine(&program), Some("C.f"), &[]), BigUint::from(12u8));
}

#[test]
fn a_contract_without_a_constructor_still_runs_its_bases() {
    let source = "abstract contract A { storage x: uint8; constructor() { x = 7; } fn get() external view -> uint8 { return x; } } contract C is A { }";
    let program = compile_ok(source);
    assert_eq!(program.functions[program.constructor.unwrap()].name, "C.constructor");
    let mut machine = machine(&program);
    run(&mut machine, None, &[]);
    assert_eq!(run(&mut machine, Some("A.get"), &[]), BigUint::from(7u8));
}

#[test]
fn conversions_are_explicit_in_the_checked_program() {
    let source = "
const FEE: uint16 = 30;
contract C {
    fn wide(a: uint8) external pure -> uint256 { return a + FEE; }
    fn pair() internal pure -> (uint8, bytes2) { return (0x80, 0x1234); }
    fn widened() external pure -> (uint256, bytes4) { return pair(); }
}";
    let program = compile_ok(source);
    let body = |name: &str| &program.functions.iter().find(|f| f.name == name).unwrap().body;
    let StmtKind::Return(Some(sum)) = &body("C.wide")[0].kind else { panic!() };
    // The sum is a uint16, and widens after the addition.
    let ExprKind::Convert(sum) = &sum.kind else { panic!("{sum:?}") };
    let ExprKind::Binary(_, a, fee) = &sum.kind else { panic!("{sum:?}") };
    assert_eq!((&sum.ty, &a.ty, &fee.ty), (&Ty::Uint(16), &Ty::Uint(16), &Ty::Uint(16)));
    assert!(matches!(&a.kind, ExprKind::Convert(_)));
    assert!(matches!(&fee.kind, ExprKind::Const(v) if *v == BigUint::from(30u8)));

    let StmtKind::Return(Some(pair)) = &body("C.pair")[0].kind else { panic!() };
    let ExprKind::Tuple(values) = &pair.kind else { panic!("{pair:?}") };
    assert!(matches!(&values[1].kind, ExprKind::Const(v) if *v == BigUint::from(0x1234u32) << 240));
    // A call's results widen through locals.
    let widened = body("C.widened");
    assert!(matches!(widened[0].kind, StmtKind::LetTuple { .. }));
    assert!(
        matches!(&widened[1].kind, StmtKind::Return(Some(e)) if e.ty == Ty::Tuple(vec![Ty::Uint(256), Ty::Bytes(4)]))
    );
}

#[test]
fn equal_names_in_several_files_stay_apart() {
    let source = r#"import { A, help } from "a.barchan";
import { A as B, help as help2 } from "b.barchan";
contract C is A, B { fn f() external pure -> uint8 { return help() + help2() * 10 + a() * 100; } }
--- a.barchan
fn help() pure -> uint8 { return 1; }
abstract contract A { fn a() internal pure -> uint8 { return help(); } }
--- b.barchan
fn help() pure -> uint8 { return 2; }
abstract contract A { storage x: uint8; }"#;
    let program = compile_ok(source);
    assert_eq!(program.linearization, ["C", "A$2", "A"]);
    let mut machine = machine(&program);
    assert_eq!(run(&mut machine, Some("C.f"), &[]), BigUint::from(121u8));
    assert!(program.functions.iter().any(|f| f.name == "help$2"));
}

/// `super` was checked against `X.f`. In `C` it runs `B.f`, which `A`'s author never saw. solc accepts all of these.
#[test]
fn super_may_not_reach_more_than_its_caller_may_do() {
    let source = |first: &str, second: &str, body: &str, caller: &str| {
        format!(
            "abstract contract X {{ fn f() {first} virtual -> uint256 {{ return 1; }} }}
abstract contract B {{ storage n: uint256; fn f() {second} virtual -> uint256 {{ {body} return n; }} }}
abstract contract A is X {{ fn f() {caller} virtual override -> uint256 {{ return super.f(); }} }}
contract C is X, B, A {{ fn f() {caller} override(X, B, A) -> uint256 {{ return super.f(); }}
fn go() external {} -> uint256 {{ return f(); }} }}",
            caller.trim_start_matches("internal").trim_start_matches("public")
        )
    };
    let refused = |source: String| compile_all(&source).unwrap_err();
    assert_eq!(
        refused(source("internal view", "internal", "n += 1;", "internal view")),
        "contract.barchan:3:86: in `C`, this `super` call runs `B.f`, which is neither `view` nor `pure`, from a `view` \
         function\n  contract.barchan:2:46: declared here"
    );
    assert_eq!(
        refused(source("internal pure", "internal view", "", "internal pure")),
        "contract.barchan:3:86: in `C`, this `super` call runs `B.f`, which is `view`, from a `pure` function\n  \
         contract.barchan:2:46: declared here"
    );
    let external = refused(source("public view", "external view", "", "public view"));
    assert!(external.contains("this `super` call runs `B.f`, which is `external`"), "{external}");
    compile_ok(&source("internal view", "internal view", "", "internal view"));
    compile_ok(&source("internal", "internal", "n += 1;", "internal"));
}

/// The length is a constant, so an operand that could panic or have an effect must not disappear.
#[test]
fn length_takes_only_an_operand_that_cannot_fail() {
    let length = |of: &str| {
        compile_all(&in_contract(&format!(
            "fn f(i: uint256) internal pure -> uint256 {{ let g = [[w(), 2], [3, 4]]; return {of}.length; }}
fn w() internal pure -> uint256 {{ return 1; }}"
        )))
    };
    for of in ["g", "g[1]", "g[2 - 1]"] {
        length(of).unwrap_or_else(|e| panic!("{of}: {e}"));
    }
    for of in ["g[i]", "g[1 / i]", "g[w()]", "[1 / i, 2]", "(i == 0 ? g : g)"] {
        let error = length(of).err().unwrap_or_else(|| panic!("{of} is accepted"));
        assert!(error.contains("bind the array with `let` before taking its length"), "{of}: {error}");
    }
}
