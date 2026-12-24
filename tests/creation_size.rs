//! RFC 0029: the creation code's size check when solc's optimizer moves a constant after the runtime.
//!
//! A constructor that uses one long constant twice makes the optimizer store it once, as data at the end of the
//! object. The arguments then follow that data rather than the runtime. Expected logs and words are written here by
//! hand. The ignored tests need the pinned solc and Anvil (`BARCHAN_SOLC`, `BARCHAN_ANVIL`).

mod common;
#[path = "common/lang.rs"]
mod lang_common;

use std::path::Path;

use barchan::address::Address;
use barchan::codegen::{self, abi::keccak256, yul::object_name};
use barchan::lang::yul;
use barchan::tools::anvil::Node;
use barchan::tools::solc::{self, Compiled, Profile};
use barchan::wrapper::WrapperFile;

use common::{load, tools};
use lang_common::program;

/// The export of the item that one plan here calls.
const EXPORT: &str = "contract/real-balance_math";
const HOLDER: Address = Address([0xa1; 20]);

const DECLARATIONS: &str = "\
item covers(uint256, uint256) -> (bool)
extern ping(id: uint256) -> (bool)
storage a: uint256 @ 0
storage b: uint256 @ 1
storage m: address => uint256 @ 2
event Built(who: address indexed, id: uint256)
view first() -> (uint256) {
    let x = a
    return x
}
";

/// The Yul of the plan with this constructor.
fn lower(constructor: &str) -> String {
    let source = format!("{DECLARATIONS}{constructor}\n");
    let file = WrapperFile::from_declared(source.into_bytes(), Path::new("CONTRACT")).unwrap();
    codegen::contract(&load(EXPORT), Some(&file.wrapper), Profile::Default).unwrap().1
}

fn compile(yul: &str, object: &str, profile: Profile) -> Compiled {
    solc::compile(&tools().0, "c.yul", object, yul, profile).unwrap()
}

/// `v` as one ABI word.
fn word(v: u8) -> Vec<u8> {
    [vec![0; 31], vec![v]].concat()
}

/// Constructors that keep the sum of the runtime's offset and size, as the proved creation codes do.
fn sums() -> Vec<String> {
    // More copies of the largest small constant than any real constructor has.
    let writes = format!("    a = {}\n", u64::MAX).repeat(40);
    vec![
        "constructor(who: address, id: uint256) {\n    emit Built(who, id)\n}".to_owned(),
        "constructor(who: address, id: uint256) {\n    require who != 0\n    a = id\n    b = id\n    m[who] = id\n    \
         emit Built(who, 7)\n}"
            .to_owned(),
        "constructor(who: address) {\n    m[who] = 1\n    m[caller] = 2\n    m[this] = 3\n}".to_owned(),
        format!("constructor() {{\n{writes}}}"),
    ]
}

/// Constructors whose optimized code uses one long constant twice.
fn repeats() -> Vec<String> {
    let wide = "109069715167705338516238663137124325084679373552396303355680586950418882158327";
    let args = "who: address, id: uint256";
    vec![
        format!("constructor({args}) {{\n    emit Built(who, id)\n    emit Built(who, 7)\n}}"),
        "constructor() {\n    emit Built(1, 5)\n    emit Built(2, 7)\n}".to_owned(),
        format!("constructor({args}) {{\n    a = {wide}\n    b = {wide}\n}}"),
        format!(
            "constructor({args}) {{\n    if who == 0 {{\n        emit Built(who, id)\n    }} else {{\n        \
             emit Built(who, 7)\n    }}\n}}"
        ),
    ]
}

#[test]
fn only_a_constructor_without_repeats_measures_through_the_runtime() {
    let sum = "add(dataoffset(\"Runtime\"), datasize(\"Runtime\"))";
    let whole = "if iszero(eq(codesize(), add(datasize(\"BalanceMath\"), ";
    for c in sums() {
        let yul = lower(&c);
        assert!(yul.contains(sum) && !yul.contains(whole), "{yul}");
    }
    let folded = [
        // solc computes both slots' hash, a constant that the source does not show.
        "constructor() {\n    m[1] = 2\n    m[1] = 3\n}",
        // A literal of 20 bytes is not small, even used once.
        "constructor() {\n    require caller != 0x1111111111111111111111111111111111111111\n}",
        // A loaded value may be one that solc knows.
        "constructor() {\n    a = 5\n    let x = a\n    b = x\n}",
        // Nor are the values and code of an item, an external call or a division ruled out, even unused.
        "constructor(id: uint256) {\n    let ok = covers(id, id)\n}",
        "constructor(who: address, id: uint256) {\n    let ok = who.ping(id)\n}",
        "constructor(id: uint256) {\n    let (q, r) = divmod(id, id)\n}",
    ];
    for c in repeats().into_iter().chain(folded.map(str::to_owned)) {
        let yul = lower(&c);
        assert!(yul.contains(whole) && !yul.contains(sum), "{yul}");
    }
}

/// The sum holds exactly where the plan keeps it: there the optimizer adds nothing after the runtime.
#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn solc_moves_constants_only_where_the_whole_object_is_measured() {
    let ends_with_runtime = |c: &str, profile| {
        let code = compile(&lower(c), "BalanceMath", profile);
        code.creation.ends_with(&code.runtime)
    };
    for c in sums() {
        assert!(Profile::ALL.iter().all(|p| ends_with_runtime(&c, *p)), "{c}");
    }
    for c in repeats() {
        assert!(ends_with_runtime(&c, Profile::Default), "{c}");
        assert!(!ends_with_runtime(&c, Profile::Optimized), "this case no longer moves a constant: {c}");
    }
}

/// `CONTRACT` constructors under both profiles: exact arguments deploy, and anything else reverts.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn constructors_deploy_with_exactly_their_arguments() {
    let node = Node::start(&tools().1).unwrap();
    let sender = node.default_sender();
    for c in sums().into_iter().chain(repeats()) {
        let params = c.split('{').next().unwrap().matches(": ").count();
        let args = [HOLDER.word().to_vec(), word(9)].concat()[..32 * params].to_vec();
        for profile in Profile::ALL {
            let code = compile(&lower(&c), "BalanceMath", profile);
            let create = |args: &[u8], value| {
                node.create_from(&sender, &[code.creation.as_slice(), args].concat(), value).unwrap()
            };
            let made = create(&args, 0);
            assert!(made.mined.success, "{profile}: {c}");
            assert_eq!(made.code, code.runtime, "{profile}: {c}");
            for wrong in [[args.as_slice(), &[0]].concat(), [args.as_slice(), &word(0)].concat()] {
                assert!(!create(&wrong, 0).mined.success, "{profile}: {} bytes: {c}", wrong.len());
            }
            assert!(!create(&args, 1).mined.success, "{profile}: value: {c}");
            if let Some(short) = args.len().checked_sub(1) {
                assert!(!create(&args[..short], 0).mined.success, "{profile}: short: {c}");
                assert!(!create(&[], 0).mined.success, "{profile}: no arguments: {c}");
                let dirty = [&[1], &args[1..]].concat();
                assert!(!create(&dirty, 0).mined.success, "{profile}: a dirty address: {c}");
            }
        }
    }
}

/// The arguments and both logs of a repeated event, from a plan and from a program, under both profiles.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_repeated_event_logs_its_arguments() {
    let plan = &repeats()[0];
    let source = "contract Twice {
        event Built(who: address indexed, id: uint256);
        storage a: uint256;
        constructor(who: address, id: uint256) { a = id; emit Built(who, id); emit Built(who, 7); }
        fn first() external view -> uint256 { return a; }
    }";
    let program = program(source);
    let counter = object_name(&load(EXPORT).crate_name);
    let node = Node::start(&tools().1).unwrap();
    let sender = node.default_sender();
    let args = [HOLDER.word().to_vec(), word(9)].concat();
    for what in ["CONTRACT", "program"] {
        for profile in Profile::ALL {
            let code = match what {
                "CONTRACT" => compile(&lower(plan), &counter, profile),
                _ => compile(&yul::generate(&program, None, profile).unwrap(), &yul::object(&program), profile),
            };
            let moved = !code.creation.ends_with(&code.runtime);
            assert_eq!(moved, profile == Profile::Optimized, "{what}: {profile}: solc's data after the runtime");
            let create =
                |args: &[u8]| node.create_from(&sender, &[code.creation.as_slice(), args].concat(), 0).unwrap().mined;
            let receipt = create(&args);
            assert!(receipt.success, "{what}: {profile}");
            let logs: Vec<_> = receipt.logs.iter().map(|l| (l.topics.clone(), l.data.clone())).collect();
            let built = |id| (vec![keccak256(b"Built(address,uint256)"), HOLDER.word()], word(id));
            assert_eq!(logs, [built(9), built(7)], "{what}: {profile}");
            assert!(!create(&args[..63]).success, "{what}: {profile}: a short argument");
            // docs/language.md: a program ignores what follows its arguments, like calldata; a plan refuses it.
            let trailing = create(&[args.as_slice(), &[1; 40]].concat());
            assert_eq!(trailing.success, what == "program", "{what}: {profile}: trailing bytes");
            assert!(what != "program" || trailing.logs[0].data == word(9), "{profile}: shifted arguments");
        }
    }
}
