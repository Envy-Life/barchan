//! Compares what the checker accepts with solc 0.8.30, for value, calls, creation, dynamic values and errors.
//!
//! A case that the languages judge differently names the rule of `docs/language.md` that says so.

use super::compile_all;
use super::solc::accepted;

/// One program in both languages.
struct Case {
    solidity: String,
    barchan: String,
    /// Why only one of them accepts it, as `docs/language.md` says it.
    differs: Option<&'static str>,
}

fn compare(cases: &[Case], least_accepted: usize) {
    let theirs = accepted(&cases.iter().map(|c| c.solidity.clone()).collect::<Vec<_>>());
    let mut count = 0;
    let mut wrong = vec![];
    for (i, case) in cases.iter().enumerate() {
        let ours = compile_all(&case.barchan);
        count += usize::from(ours.is_ok());
        if (ours.is_ok() != theirs.contains_key(&i)) != case.differs.is_some() {
            let ours = ours.map_or_else(|e| e, |_| "accepted".to_owned());
            wrong.push(format!("{}\n  {ours}\n  expected difference: {:?}", case.solidity, case.differs));
        }
    }
    assert!(wrong.is_empty(), "{} of {}:\n{}", wrong.len(), cases.len(), wrong.join("\n"));
    assert!(count >= least_accepted && count < cases.len(), "{count} of {} accepted", cases.len());
    println!("{} cases, {count} accepted", cases.len());
}

const SOLIDITY: &str = "interface I { function p() external pure; function v() external view; function n() external; \
                        function m() external payable; function r() external view returns (uint256); } contract D { } \
                        contract Paid { constructor() payable { } }";
const BARCHAN: &str = "import { D, Paid } from \"d.barchan\"; interface I { fn p() external pure; fn v() external view; fn n() \
                       external; fn m() external payable; fn r() external view -> uint256; }";
const CHILDREN: &str = "\n--- d.barchan\ncontract D { } contract Paid { constructor() payable { } }";

/// A statement in both languages. `a`, `i`, `d`, `h` and `w` are an address, an `I`, bytes, a hash and an integer.
const EFFECTS: &[(&str, &str)] = &[
    ("msg.value;", "let x = msg.value;"),
    ("msg.data;", "let x = msg.data;"),
    ("msg.sig;", "let x = msg.sig;"),
    ("msg.sender;", "let x = caller;"),
    ("tx.origin;", "let x = tx.origin;"),
    ("tx.gasprice;", "let x = tx.gasprice;"),
    ("block.number;", "let x = block.number;"),
    ("block.timestamp;", "let x = block.timestamp;"),
    ("block.chainid;", "let x = block.chainid;"),
    ("block.basefee;", "let x = block.basefee;"),
    ("block.blobbasefee;", "let x = block.blobbasefee;"),
    ("block.prevrandao;", "let x = block.prevrandao;"),
    ("block.gaslimit;", "let x = block.gaslimit;"),
    ("block.coinbase;", "let x = block.coinbase;"),
    ("gasleft();", "let x = gasleft();"),
    ("blockhash(w);", "let x = blockhash(w);"),
    ("blobhash(w);", "let x = blobhash(w);"),
    ("keccak256(d);", "let x = keccak256(d);"),
    ("sha256(d);", "let x = sha256(d);"),
    ("ripemd160(d);", "let x = ripemd160(d);"),
    ("ecrecover(h, 27, h, h);", "let x = ecrecover(h, 27, h, h);"),
    ("abi.encode(a, d);", "let x = abi.encode(a, d);"),
    ("abi.encodePacked(a, d);", "let x = abi.encodePacked(a, d);"),
    ("abi.encodeCall(I.p, ());", "let x = abi.encodeCall(I.p);"),
    ("abi.encodeWithSelector(I.n.selector, a);", "let x = abi.encodeWithSelector(I.n.selector, a);"),
    ("abi.decode(d, (uint256));", "let x = abi.decode(d, uint256);"),
    ("type(D).creationCode;", "let x = D.creationCode;"),
    ("a.balance;", "let x = a.balance;"),
    ("a.code;", "let x = a.code;"),
    ("a.code.length;", "let x = a.code.length;"),
    ("a.codehash;", "let x = a.codehash;"),
    ("a.call(d);", "a.call(d);"),
    ("a.call{value: 1}(d);", "a.call{value: 1}(d);"),
    ("a.staticcall(d);", "a.staticcall(d);"),
    ("a.delegatecall(d);", "a.delegatecall(d);"),
    ("i.p();", "i.p();"),
    ("i.v();", "i.v();"),
    ("i.n();", "i.n();"),
    ("i.m();", "i.m();"),
    ("i.m{value: 1}();", "i.m{value: 1}();"),
    ("new D();", "new D();"),
    ("new D{salt: h}();", "new D{salt: h}();"),
    ("new Paid{value: 1}();", "new Paid{value: 1}();"),
    ("try i.p() { } catch { }", "try i.p() { } catch { }"),
    ("try i.v() { } catch { }", "try i.v() { } catch { }"),
    ("try i.n() { } catch { }", "try i.n() { } catch { }"),
    ("try new D() { } catch { }", "try new D() { } catch { }"),
    ("revert(\"no\");", "revert(\"no\");"),
    ("revert E(w);", "revert E(w);"),
    ("require(w == 1, \"no\");", "require(w == 1, \"no\");"),
    ("require(w == 1, E(w));", "require(w == 1, E(w));"),
];

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn mutability_matches_solc() {
    let theirs = "address a, I i, bytes memory d, bytes32 h, uint256 w";
    let ours = "a: address, i: I, d: bytes, h: bytes32, w: uint256";
    let mut cases = vec![];
    for (sol, bar) in EFFECTS {
        let mut case = |solidity: String, barchan: String, pure: bool| {
            // Solidity trusts another contract's `pure`, but what a call runs depends on the state.
            let differs =
                if pure && sol.contains("i.p()") { Some("a `pure` function calls no other contract") } else { None };
            cases.push(Case {
                solidity: format!("error E(uint256 x); {SOLIDITY} {solidity}"),
                barchan: format!("error E(x: uint256); {BARCHAN} {barchan}{CHILDREN}"),
                differs,
            });
        };
        for visibility in ["external", "public", "internal", "private"] {
            for mutability in ["pure", "view", "", "payable"] {
                if mutability == "payable" && matches!(visibility, "internal" | "private") {
                    continue;
                }
                case(
                    format!("contract C {{ function f({theirs}) {visibility} {mutability} {{ {sol} }} }}"),
                    format!(
                        "contract C {{ fn f({ours}) {visibility} {mutability} {{ {bar} }} fn g({ours}) external payable {{ \
                         {} }} }}",
                        if visibility == "external" { "" } else { "f(a, i, d, h, w);" }
                    ),
                    mutability == "pure",
                );
            }
        }
        for mutability in ["pure", "view", ""] {
            case(
                format!("library L {{ function f({theirs}) internal {mutability} {{ {sol} }} }}"),
                format!("library L {{ fn f({ours}) {mutability} {{ {bar} }} }} contract C {{ }}"),
                mutability == "pure",
            );
        }
        for payable in ["", "payable"] {
            case(
                format!("contract C {{ constructor({theirs}) {payable} {{ {sol} }} }}"),
                format!("contract C {{ constructor({ours}) {payable} {{ {bar} }} }}"),
                false,
            );
        }
        // The special functions have no parameters, so the values come from locals.
        let theirs = "address a; I i; bytes memory d; bytes32 h; uint256 w;";
        let ours = "let a = address(0); let i = I(a); let d: bytes = \"\"; let h = bytes32(0); let w: uint256 = 0;";
        for special in ["receive() external payable", "fallback() external", "fallback() external payable"] {
            let program = |locals, body| format!("contract C {{ {special} {{ {locals} {body} }} }}");
            case(program(theirs, sol), program(ours, bar), false);
        }
    }
    compare(&cases, 500);
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn overriding_mutability_matches_solc() {
    let all = ["pure", "view", "", "payable"];
    let mut cases = vec![];
    for (base, derived) in all.iter().flat_map(|a| all.iter().map(move |b| (a, b))) {
        for interface in [true, false] {
            let kind = if interface { "interface" } else { "abstract contract" };
            let (modifier, body) = if interface { ("", ";") } else { ("virtual", "{ }") };
            cases.push(Case {
                solidity: format!(
                    "{kind} A {{ function f() external {base} {modifier} {body} }} contract C is A {{ function f() external \
                     {derived} override {{ }} }}"
                ),
                barchan: format!(
                    "{kind} A {{ fn f() external {base} {modifier} {body} }} contract C is A {{ fn f() external {derived} \
                     override {{ }} }}"
                ),
                differs: None,
            });
        }
    }
    for (base, derived) in [("", ""), ("", "payable"), ("payable", ""), ("payable", "payable")] {
        let source = format!(
            "abstract contract A {{ fallback() external {base} virtual {{ }} }} contract C is A {{ fallback() external \
             {derived} override {{ }} }}"
        );
        cases.push(Case { solidity: source.clone(), barchan: source, differs: None });
    }
    compare(&cases, 10);
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn call_options_match_solc() {
    let options = ["value: 1", "gas: 1", "salt: h", "value: 1, gas: 1", "gas: 1, value: 1", "salt: h, value: 1"];
    let more =
        ["value: 1, value: 2", "gas: 1, gas: 1", "wei: 1", "value: h", "gas: h", "salt: 1", "salt: w", "value: a"];
    let calls = [
        ("i.p", "()"),
        ("i.v", "()"),
        ("i.n", "()"),
        ("i.m", "()"),
        ("a.call", "(d)"),
        ("a.staticcall", "(d)"),
        ("a.delegatecall", "(d)"),
        ("new D", "()"),
        ("new Paid", "()"),
        ("g", "()"),
        ("keccak256", "(d)"),
        ("this.o", "()"),
    ];
    let mut cases = vec![];
    for (callee, args) in calls {
        for option in options.iter().chain(&more) {
            let statement = format!("{callee}{{{option}}}{args};");
            let sol = "address a, I i, bytes memory d, bytes32 h, uint256 w";
            let bar = "a: address, i: I, d: bytes, h: bytes32, w: uint256";
            cases.push(Case {
                solidity: format!(
                    "{SOLIDITY} contract C {{ function g() internal {{ }} function o() external payable {{ }} function \
                     f({sol}) external {{ {statement} }} }}"
                ),
                barchan: format!(
                    "{BARCHAN} contract C {{ fn g() internal {{ }} fn o() external payable {{ }} fn f({bar}) external {{ \
                     {statement} }} }}{CHILDREN}"
                ),
                differs: None,
            });
        }
    }
    compare(&cases, 20);
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn conversions_of_contracts_and_dynamic_values_match_solc() {
    const TYPES: [&str; 12] =
        ["I", "J", "B", "D", "address", "uint160", "uint256", "bytes20", "bytes32", "bytes", "string", "bool"];
    let dynamic = |t: &str| matches!(t, "bytes" | "string");
    let contract = |t: &str| matches!(t, "I" | "J" | "B" | "D");
    let theirs = |t: &str| if dynamic(t) { format!("{t} memory") } else { t.to_owned() };
    let mut cases = vec![];
    for (from, to) in TYPES.iter().flat_map(|a| TYPES.iter().map(move |b| (*a, *b))) {
        let upcast = from == "D" && to == "B";
        let solidity = |statement: &str| {
            format!(
                "interface I {{ }} interface J {{ }} abstract contract B {{ }} contract D is B {{ }} library L {{ function \
                 f({} x, {} y) internal pure {{ {statement} }} }}",
                theirs(from),
                theirs(to)
            )
        };
        let barchan = |statement: &str| {
            format!(
                "import {{ B, D }} from \"d.barchan\"; interface I {{ }} interface J {{ }} library L {{ fn f(x: {from}, y: {to}) \
                 pure {{ {statement} }} }} contract C {{ }}\n--- d.barchan\nabstract contract B {{ }} contract D is B {{ }}"
            )
        };
        let mut case = |sol: &str, bar: &str, differs| {
            cases.push(Case { solidity: solidity(sol), barchan: barchan(bar), differs });
        };
        let base = "a contract converts to its base only through `address`";
        let explicit = if upcast {
            Some(base)
        } else if from == "bytes" && matches!(to, "bytes20" | "bytes32") {
            Some("`bytes` converts only to `string`")
        } else {
            None
        };
        case(&format!("{to}(x);"), &format!("let z = {to}(x);"), explicit);
        case(&format!("{} z = x;", theirs(to)), &format!("let z: {to} = x;"), upcast.then_some(base));
        let related = (matches!((from, to), ("D", "B") | ("B", "D"))).then_some(base);
        case("x == y;", "let z = x == y;", related);
        let ordered = ((contract(from) && from == to) || related.is_some()).then_some("contracts have no order");
        case("x < y;", "let z = x < y;", ordered);
    }
    compare(&cases, 60);
}

/// Declarations that are the same text in both languages, except for `function`, which Barchan writes `fn`, and the
/// type of the raw input and output.
#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn receive_and_fallback_match_solc() {
    let mut cases = vec![];
    let mut case = |solidity: String, barchan: String, differs| cases.push(Case { solidity, barchan, differs });
    for name in ["receive", "fallback"] {
        for visibility in ["external", "public", "internal", "private", ""] {
            for mutability in ["", "payable", "view", "pure"] {
                let forms = [
                    ("()", "", "()", "", "{ }"),
                    ("(bytes calldata d)", "returns (bytes memory)", "(d: bytes)", "-> bytes", "{ return d; }"),
                    ("(bytes calldata d)", "", "(d: bytes)", "", "{ }"),
                    ("()", "returns (bytes memory)", "()", "-> bytes", "{ return \"\"; }"),
                    ("(uint256 d)", "", "(d: uint256)", "", "{ }"),
                ];
                for (params, results, our_params, our_results, body) in forms {
                    case(
                        format!("contract C {{ {name}{params} {visibility} {mutability} {results} {body} }}"),
                        format!("contract C {{ {name}{our_params} {visibility} {mutability} {our_results} {body} }}"),
                        None,
                    );
                }
            }
        }
        let twice = format!("contract C {{ {} }}", format!("{name}() external payable {{ }} ").repeat(2));
        case(twice.clone(), twice, None);
        let library = format!("library L {{ {name}() external payable {{ }} }}");
        case(library.clone(), format!("{library} contract C {{ }}"), None);
        let interface = format!("interface I {{ {name}() external payable; }}");
        case(interface.clone(), format!("{interface} contract C {{ }}"), Some("an interface has neither"));
        case(
            format!("contract C {{ {name}() external payable {{ }} function f() external {{ {name}(); }} }}"),
            format!("contract C {{ {name}() external payable {{ }} fn f() external {{ {name}(); }} }}"),
            None,
        );
    }
    compare(&cases, 4);
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn try_statements_match_solc() {
    let mut cases = vec![];
    let clauses = [
        ("catch { }", "catch { }"),
        ("catch (bytes memory e) { }", "catch (e) { }"),
        ("catch Error(string memory e) { }", "catch Error(e) { }"),
        ("catch Panic(uint256 e) { }", "catch Panic(e) { }"),
        ("catch Other(bytes memory e) { }", "catch Other(e) { }"),
    ];
    let mut lists: Vec<(String, String)> = vec![(String::new(), String::new())];
    for a in clauses {
        lists.push((a.0.into(), a.1.into()));
        lists.extend(clauses.iter().map(|b| (format!("{} {}", a.0, b.0), format!("{} {}", a.1, b.1))));
    }
    let calls = [
        ("i.n()", "i.n()"),
        ("i.r() returns (uint256 x)", "i.r() -> (x)"),
        ("new D() returns (D x)", "new D() -> (x)"),
        ("g()", "g()"),
        ("a.call(d)", "a.call(d)"),
        ("i", "i"),
        ("this.g()", "this.g()"),
        ("i.n() returns (uint256 x)", "i.n() -> (x)"),
    ];
    for (sol, bar) in calls {
        for (theirs, ours) in &lists {
            cases.push(Case {
                solidity: format!(
                    "{SOLIDITY} contract C {{ function g() public {{ }} function f(address a, I i, bytes memory d) external {{ \
                     try {sol} {{ }} {theirs} }} }}"
                ),
                barchan: format!(
                    "{BARCHAN} contract C {{ fn g() public {{ }} fn f(a: address, i: I, d: bytes) external {{ try {bar} {{ \
                     }} {ours} }} }}{CHILDREN}"
                ),
                differs: None,
            });
        }
    }
    compare(&cases, 50);
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn errors_match_solc() {
    let declared = [
        ("E", "()"),
        ("E", "(uint256 x)"),
        ("Error", "()"),
        ("Error", "(string x)"),
        ("Panic", "(uint256 x)"),
        ("Panic", "()"),
        ("E", "(uint256 x, uint256 x)"),
    ];
    let ours = |params: &str| {
        let fields = params.trim_matches(['(', ')']).split(", ").filter(|f| !f.is_empty());
        let fields = fields.map(|f| f.split_once(' ').unwrap()).map(|(ty, name)| format!("{name}: {ty}"));
        format!("({})", fields.collect::<Vec<_>>().join(", "))
    };
    let mut cases = vec![];
    for (name, params) in declared {
        for place in ["", "library L", "abstract contract A", "interface I"] {
            let wrap = |text: String| if place.is_empty() { text } else { format!("{place} {{ {text} }}") };
            cases.push(Case {
                solidity: wrap(format!("error {name}{params};")),
                barchan: format!("{} contract C {{ }}", wrap(format!("error {name}{};", ours(params)))),
                differs: None,
            });
        }
    }
    let uses = [
        "revert E(1);",
        "revert E();",
        "revert E(1, 2);",
        "revert E;",
        "revert(E(1));",
        "E(1);",
        "revert L.G(1);",
        "revert L.F(1);",
        "revert g();",
        "require(true, E(1));",
        "require(true, g());",
        "require(true, 1);",
        "require(true, \"no\");",
        "require(E(1));",
        "assert(true);",
        "revert();",
        "revert(\"no\");",
        "revert(1);",
        "revert g;",
        "revert \"no\";",
        "require();",
        "require(1);",
    ];
    for text in uses {
        cases.push(Case {
            solidity: format!(
                "error E(uint256 x); library L {{ error G(bool x); error F(uint256 x); }} contract C {{ function g() internal \
                 {{ }} function f() external {{ {text} }} }}"
            ),
            barchan: format!(
                "error E(x: uint256); library L {{ error G(x: bool); error F(x: uint256); }} contract C {{ fn g() internal {{ \
                 }} fn f() external {{ {text} }} }}"
            ),
            differs: None,
        });
    }
    compare(&cases, 10);
}
