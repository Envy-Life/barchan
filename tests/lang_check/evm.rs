//! What the checker says about value, calls, creation, dynamic values and errors: `docs/language.md`, from Types to
//! Contracts. Each table holds (source, exact error).

use barchan::lang::ir::{Builtin, ExprKind, StmtKind};

#[path = "evm_cases.rs"]
mod cases;

use super::{compile_all, compile_ok, in_contract, refuses};

/// A function with values of many types in scope, in a contract with peers to call and contracts to create.
fn in_calls(source: &str) -> String {
    let params = "a: address, p: IPeer, o: IOther, d: bytes, s: string, w: uint256, i: int8, h: bytes32, b: bytes1, \
                  v: string, t: bool";
    format!(
        "import {{ Child, Poor }} from \"child.barchan\";
interface IPeer {{
    error Peer(a: address);
    fn get(a: address) external view -> uint256; fn pay(b: bytes) external payable -> (bool, string); fn ping() external;
}}
interface IOther {{ }} abstract contract Base {{ }} library Lib {{ fn f() {{ }} }} struct Pair {{ a: uint8, b: uint8 }}
contract C {{
    error Own(x: uint256);
    receive() external payable {{ }}
    fallback(input: bytes) external -> bytes {{ return input; }}
    fn helper() internal {{ }}
    fn f({params}) external {{
{source}
}} }}
--- child.barchan
contract Child {{ constructor(a: address, s: string) payable {{ }} }} contract Poor {{ }}"
    )
}

#[test]
fn refuses_statements() {
    refuses(cases::STATEMENTS, in_calls);
}

/// Compound and dynamic types go wherever a word can.
#[test]
fn compound_and_dynamic_types_have_no_special_places() {
    let statements = [
        "let x = d[0];",
        r#"let x: bytes32 = "abc";"#,
        "let x = bytes32(d);",
        "let x = [s, s];",
        "let x: [bytes; 2] = [d, d];",
        "let x = [s; 2];",
        "let x = abi.encode([w, w]);",
        "let x = abi.encode(Pair { a: 1, b: 2 });",
        "let x = abi.decode(d, Pair);",
        "let x = IPeer.Peer.selector;",
        "let x = Own.selector;",
    ];
    for statement in statements {
        compile_ok(&in_calls(statement));
    }
    let members = [
        "storage s: bytes;",
        "storage s: string;",
        "storage s: bytes => bool;",
        "event E(a: bytes);",
        "event E(a: string indexed);",
        "struct S { a: uint8, b: bytes }",
        "struct S { a: [string; 2] }",
        "error E(a: [uint8; 2]);",
        "fn f(a: [bytes; 1]) external { }",
        "fn f() external -> [uint8; 2] { return [1, 2]; }",
    ];
    for member in members {
        compile_ok(&in_contract(member));
    }
}

#[test]
fn refuses_members() {
    refuses(cases::MEMBERS, in_contract);
}

#[test]
fn refuses_files() {
    refuses(cases::FILES, str::to_owned);
}

/// The selector of `f(uint8)`, from solc's `--hashes`.
#[test]
fn a_constant_can_be_a_selector() {
    let program = compile_ok(
        "interface I { fn f(a: uint8) external; }
const S: bytes4 = I.f.selector;
contract C {
    const T: bytes4 = this.g.selector;
    storage a: bool at uint256(uint32(I.f.selector));
    fn g(k: Kind, i: I) external pure -> bool { return S == T; }
    enum Kind { A }
}",
    );
    assert_eq!(program.storage[0].slot, 0x3120_d434_u32.into());
}

/// Constants are computed before the fields of errors and events are known. The expected values are from `cast`.
#[test]
fn a_constant_can_be_the_selector_of_an_error_or_event() {
    let program = compile_ok(
        "struct S { a: [uint8; N], k: Kind }
enum Kind { A }
error R(s: S);
const N: uint256 = 3;
const K: bytes4 = R.selector;
contract C {
    event E(a: uint256);
    const TOPIC: bytes32 = E.selector;
    storage a: bool at uint256(uint32(K));
    storage b: bool at uint256(TOPIC);
}",
    );
    let slot = |hex: &str| num_bigint::BigUint::parse_bytes(hex.as_bytes(), 16).unwrap();
    assert_eq!(program.storage[0].slot, slot("6d1e26b9"));
    assert_eq!(program.storage[1].slot, slot("002ff0672f372fbe844b353429d4510ea5e43683af134c54f75f789ff57bc0c0"));
    let cycle = "error R(a: [uint8; N]);
const N: uint256 = uint256(uint32(R.selector));
contract C { }";
    let error = compile_all(cycle).unwrap_err();
    assert!(error.contains("depends on itself"), "{error}");
}

/// A name that the program declares keeps its meaning, wherever the language would give it another.
#[test]
fn declared_members_come_before_those_of_the_language() {
    compile_ok(
        "abstract contract A { enum Mode { other, selector } const creationCode: uint8 = 1; }
contract C is A {
    fn f() external pure -> uint8 { return uint8(A.Mode.selector) + A.creationCode + creationCode; }
}",
    );
}

/// `receive()` has no selector, so it cannot stand in for `fn receive()`, which has one. solc agrees.
#[test]
fn receive_and_fallback_override_only_their_own_kind() {
    let source = "interface I { fn receive() external payable; } contract C is I { receive() external payable { } }";
    let expected = "contract.barchan:1:66: `receive` and the function that it overrides must both have `fn`, or neither
  contract.barchan:1:18: `I` defines it here";
    let reversed = "abstract contract A { fallback() external virtual { } }
contract C is A { fn fallback() external override { } }";
    let reversed_error =
        "contract.barchan:2:22: `fallback` and the function that it overrides must both have `fn`, or neither
  contract.barchan:1:23: `A` defines it here";
    refuses(&[(source, expected), (reversed, reversed_error)], str::to_owned);
}

#[test]
fn only_an_entry_point_can_be_payable() {
    let cases = [
        (
            "fn f() payable { } contract C { }",
            "contract.barchan:1:4: `f` is not an entry point, so it cannot be `payable`",
        ),
        (
            "library L { fn f() private payable { } } contract C { }",
            "contract.barchan:1:16: `f` is not an entry point, so it cannot be `payable`",
        ),
        (
            "contract C { fn f() internal payable { } }",
            "contract.barchan:1:17: `f` is not an entry point, so it cannot be `payable`",
        ),
        (
            "contract C { fn f() private payable { } }",
            "contract.barchan:1:17: `f` is not an entry point, so it cannot be `payable`",
        ),
    ];
    refuses(&cases, str::to_owned);
}

/// solc refuses the same declarations. The last two names are from its own tests.
#[test]
fn some_errors_are_reserved() {
    let cases = [
        ("error Error(x: uint8);", "contract.barchan:2:7: `Error` is built in, so a program cannot declare it"),
        ("error Panic(code: uint256);", "contract.barchan:2:7: `Panic` is built in, so a program cannot declare it"),
        (
            "error buyAndFree22457070633(a: uint256);",
            "contract.barchan:2:7: the selector of `buyAndFree22457070633(uint256)` is reserved; rename it",
        ),
        ("error test266151307();", "contract.barchan:2:7: the selector of `test266151307()` is reserved; rename it"),
    ];
    refuses(&cases, |s| format!("contract C {{ }}\n{s}"));
    refuses(&cases, in_contract);
}

#[test]
fn options_need_arguments_after_them() {
    let wrong = "this names no struct, and a call's options need its arguments after them: `{…}(…)`";
    let cases =
        [("let x = a.call{value: 1};", "9"), ("let x = p.get{gas: 1};", "9"), ("let x = a.balance{gas: 1};", "9")];
    for (source, column) in cases {
        refuses(&[(source, &format!("contract.barchan:13:{column}: {wrong}"))], in_calls);
    }
}

#[test]
fn a_call_of_this_has_one_meaning() {
    let source = |call: &str| format!("fn call(b: bytes) external {{ }}\nfn f() external {{ {call}(\"\"); }}");
    let expected = "contract.barchan:3:24: `this.call` could be the function `call` or a low-level call; write \
                    `C(this).call` or `address(this).call`
  contract.barchan:2:4: declared here";
    refuses(&[(&source("this.call"), expected)], in_contract);
    for (call, has_method) in [("C(this).call", true), ("address(this).call", false)] {
        let program = compile_ok(&in_contract(&source(call)));
        let entry = program.entries.iter().find(|e| e.name == "f").unwrap();
        let StmtKind::Expr(call) = &program.functions[entry.function].body[0].kind else { panic!("a call") };
        let ExprKind::Builtin { op: Builtin::Call(call), .. } = &call.kind else { panic!("{call:?}") };
        assert_eq!(call.method.is_some(), has_method);
    }
}

#[test]
fn no_contract_holds_its_own_creation_code() {
    let cases = [
        (
            "import { D } from \"d.barchan\";
contract C { fn f() external { new D(); } }
--- d.barchan
contract D { fn f() external { new D(); } }",
            "d.barchan:1:32: `D` would hold its own creation code
  d.barchan:1:10: the cycle is D -> D",
        ),
        (
            "contract C { fn f() external pure -> bytes { return C.creationCode; } }",
            "contract.barchan:1:53: `C` would hold its own creation code
  contract.barchan:1:10: the cycle is C -> C",
        ),
        (
            "import { D } from \"d.barchan\";
contract C { constructor() { new D(); } }
--- d.barchan
abstract contract Maker { fn make() external virtual { new E(); } }
contract D is Maker { }
contract E { fn f() internal pure -> bytes { return D.creationCode; } fn g() external pure -> bytes { return f(); } }",
            "d.barchan:3:53: `D` would hold its own creation code
  d.barchan:2:10: the cycle is D -> E -> D",
        ),
    ];
    refuses(&cases, str::to_owned);
    // Code that nothing reaches is no part of a contract.
    compile_ok("abstract contract A { fn f() internal { new C(); } } contract C is A { }");
}

/// Statements that pass in `in_calls`.
const ACCEPTED_STATEMENTS: &[&str] = &[
    "let x = bytes(s); let y = string(d); let z: bytes = \"text\"; let q = \"\"; let r = bytes(\"text\").length + s.length;",
    "let mut x = d; x = \"abc\"; x = abi.encodePacked(x, d); let (y, z) = (x, s);",
    "let x: bytes = t ? \"a\" : d; let y = t ? s : \"b\";",
    "let x = IPeer(a); let y = address(x) == a; let z = x == p; let q = x != IPeer(address(1)); let r = address(o);",
    "let x = IPeer(0x00000000000000000000000000000000000000aA); let y = IPeer(address(this));",
    "let x = [p, p]; for q in x { q.ping(); }",
    "let x = p.get(a) + IPeer(a).get(a) + p.get{gas: 1}(a); p.get(a); p.ping(); p.ping{gas: w}();",
    "let (x, y) = p.pay{value: w, gas: 5000}(d); let (_, z) = p.pay{gas: 1, value: 2}(\"\"); p.pay(d);",
    "let (x, y) = a.call(d); let (z, _) = a.call{value: 1, gas: 2}(\"\"); a.staticcall{gas: 1}(y); a.delegatecall(y);",
    "let (x, y) = this.call(\"\"); let z = this.balance + this.code.length; let q = C(this); q.f(a, p, o, d, s, w, i, h, b, v, t);",
    "this.f(a, p, o, d, s, w, i, h, b, v, t); let x = this.f.selector == C.f.selector;",
    "let x = a.balance + a.code.length; let y = a.code; let z = a.codehash; let q = address(p).balance;",
    "let x = new Child(a, s); let y: Child = new Child{value: 1, salt: h}(a, \"\"); let z = new Child{salt: h, value: 1}(a, s); new Poor();",
    "let x = keccak256(abi.encodePacked(Child.creationCode, abi.encode(a, s))); let y = IPeer(address(new Poor()));",
    "let x = msg.data; let y = msg.sig; let z = tx.origin; let q = tx.gasprice + block.number + block.timestamp + block.chainid;",
    "let x = block.basefee + block.blobbasefee + block.prevrandao + block.gaslimit; let y = block.coinbase; let z = gasleft();",
    "let x = blockhash(block.number - 1); let y = blobhash(0); let z = keccak256(d) == sha256(d); let q = ripemd160(d);",
    "let x = ecrecover(h, 27, h, h) == a; let y = keccak256(\"text\"); let z = keccak256(bytes(\"text\"));",
    "let x = abi.encode(); let y = abi.encode(a, p, d, s, w, i, h, b, t); let z = abi.encodePacked(a, p, d, \"x\", w, i, h, b, t);",
    "let x = abi.encodeCall(IPeer.get, a); let y = abi.encodeCall(IPeer.ping); let z = abi.encodeWithSelector(0x12345678, a, w);",
    "let x = abi.encodeWithSelector(IPeer.get.selector, a); let y = bytes4(keccak256(\"f()\"));",
    "let x = abi.decode(d, uint256); let (y, z, _) = abi.decode(d, IPeer, bytes, string); let q: IPeer = abi.decode(d, IPeer);",
    "if t { revert Own(1); } if t { revert IPeer.Peer(a); } if t { revert(\"no\"); } if t { revert(d); } if t { revert(s); } revert();",
    "require(t, \"no\"); require(t, s); require(t, d); require(t, Own(w)); require(t, IPeer.Peer(a)); require(t, string(d));",
    "try p.get(a) -> (x) { let y = w == x; } catch { }",
    "try p.ping() { } catch { } try p.pay{value: 1}(\"\") -> (_, x) { } catch (e) { revert(e); }",
    "try p.ping() { } catch (e) { } catch Panic(c) { } catch Error(r) { } try p.ping() { } catch Error(_) { } try p.ping() { } catch (_) { }",
    "try new Child{value: 1}(a, s) -> (c) { let y = c == c; } catch Error(r) { require(false, r); } try new Poor() { } catch { }",
    "try this.f(a, p, o, d, s, w, i, h, b, v, t) { let x = w; } catch { let x = w; } let x = w;",
    "while t { try p.ping() { break; } catch { continue; } }",
    "if t { } (t ? p : p).ping();",
];

#[test]
fn accepts_statements() {
    let refused: Vec<String> = ACCEPTED_STATEMENTS
        .iter()
        .filter_map(|s| compile_all(&in_calls(s)).err().map(|e| format!("{s}\n  {e}")))
        .collect();
    assert!(refused.is_empty(), "{}", refused.join("\n"));
}

/// Members that pass in a contract.
const ACCEPTED_MEMBERS: &[&str] = &[
    // The words of the language that are no keywords still name anything.
    "storage error: uint256; storage receive: uint256; storage fallback: uint256; storage at: uint256;",
    "storage msg: uint256; storage block: uint256; storage abi: uint256; storage value: uint256; storage salt: uint256; \
     fn f() external view -> uint256 { return msg + block + abi + value + salt; }",
    "fn error() public { } fn at() public { } fn msg() external { } fn block() external { error(); at(); } \
     fn error2() external { }",
    "fn f(error: uint256, receive: uint256, fallback: uint256, at: uint256, gas: uint256) external pure -> uint256 { \
     return error + receive + fallback + at + gas; }",
    "fn f(msg: uint256, block: uint256, abi: uint256, value: uint256, salt: uint256, tx: uint256) external pure -> \
     uint256 { return msg + block + abi + value + salt + tx; }",
    "fn f() external pure { let mut error = 1 == 1; error = false; let Error = error; let Panic = Error; }",
    "struct msg { sender: uint256, value: uint256 } fn f(x: uint256) external pure -> uint256 { let y = msg { sender: x, \
     value: x }; return y.value; }",
    "const at: uint256 = 7; storage x: uint256 at at; fn f() external view -> uint256 { return x; }",
    "error error(error: uint256); fn f() external pure { revert error(1); }",
    // A declared name hides the language's own.
    "fn keccak256(b: bytes) internal pure -> uint256 { return b.length; } fn f(b: bytes) external pure -> uint256 { \
     return keccak256(b); }",
    "fn gasleft() internal pure -> bool { return true; } fn f() external pure -> bool { return gasleft(); }",
    "storage tx: address; fn f() external view -> address { return tx; }",
    // Entry points.
    "constructor() payable { require(msg.value > 1); } fn f() external payable -> uint256 { return msg.value; }",
    "fn f() public payable { } fn g() external { f(); } fn h() internal view -> uint256 { return msg.value; } \
     fn i() external payable { require(h() == 0); }",
    "receive() external payable { } fallback() external { }",
    "fallback() external payable { }",
    "fallback(input: bytes) external -> bytes { return input; }",
    "fallback(mut input: bytes) external payable -> bytes { input = \"\"; return input; }",
    "receive() external payable { if msg.value == 0 { revert(); } }",
    "fn f(b: bytes, s: string) external pure -> (bytes, string) { return (b, s); }",
    "constructor(name: string, data: bytes) { require(bytes(name).length == data.length); }",
    // Mutability.
    "fn f() external pure -> (bytes, bytes4) { return (msg.data, msg.sig); }",
    "fn f(a: address) external view -> uint256 { let (ok, reply) = a.staticcall(\"\"); return reply.length; }",
    "fn f() external view -> uint256 { return this.g(); } fn g() external view -> uint256 { return gasleft(); }",
    "fn f(b: bytes) external view -> bytes32 { return sha256(b); } fn g(h: bytes32) external view -> address { return \
     ecrecover(h, 27, h, h); }",
    // Every path of a `try` ends.
    "fn f() external -> uint256 { try this.f() -> (x) { return x; } catch { return 0; } }",
    "fn f() external -> uint256 { try this.f() -> (x) { return x; } catch Error(r) { revert(r); } }",
    "fn f() external -> uint256 { try this.f() { revert(); } catch Panic(c) { return c; } catch (e) { revert(e); } }",
    // Chosen slots.
    "storage a: uint256; storage b: address at 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc; \
     storage c: uint256;",
    "const S: bytes32 = 0x00000000000000000000000000000000000000000000000000000000000000ff; storage m: address => \
     uint256 at S;",
];

#[test]
fn accepts_members() {
    let refused: Vec<String> = ACCEPTED_MEMBERS
        .iter()
        .filter_map(|s| compile_all(&in_contract(s)).err().map(|e| format!("{s}\n  {e}")))
        .collect();
    assert!(refused.is_empty(), "{}", refused.join("\n"));
}

/// The value of the first `return` of the entry `f`.
fn returned(program: &barchan::lang::ir::Program) -> &barchan::lang::ir::Expr {
    let f = program.entries.iter().find(|e| e.name == "f").unwrap().function;
    let found = program.functions[f].body.iter().find_map(|s| match &s.kind {
        StmtKind::Return(value) => value.as_ref(),
        _ => None,
    });
    found.unwrap()
}

#[test]
fn a_call_is_static_exactly_when_its_callee_writes_nothing() {
    use barchan::lang::ir::{Call, CallKind, CallOption};
    for (mutability, kind) in
        [("pure", CallKind::Static), ("view", CallKind::Static), ("", CallKind::Call), ("payable", CallKind::Call)]
    {
        let program = compile_ok(&format!(
            "interface I {{ fn g(b: bytes) external {mutability} -> uint256; }}
contract C {{ fn f(i: I) external -> uint256 {{ return i.g{{gas: 5}}(\"\"); }} }}"
        ));
        let ExprKind::Builtin { op: Builtin::Call(call), args } = &returned(&program).kind else { panic!("a call") };
        assert_eq!((call.kind, &call.options[..]), (kind, &[CallOption::Gas][..]), "{mutability}");
        assert_eq!(call.method.as_ref().unwrap().signature, "g(bytes)");
        assert_eq!(args.len(), 3, "the callee, the gas and the argument");
    }
    for (source, kind, options) in [
        ("a.call{gas: 1, value: 2}(\"\")", CallKind::Call, vec![CallOption::Gas, CallOption::Value]),
        ("a.call{value: 2, gas: 1}(\"\")", CallKind::Call, vec![CallOption::Value, CallOption::Gas]),
        ("a.staticcall(\"\")", CallKind::Static, vec![]),
        ("a.delegatecall{gas: 1}(\"\")", CallKind::Delegate, vec![CallOption::Gas]),
    ] {
        let program =
            compile_ok(&in_contract(&format!("fn f(a: address) external -> (bool, bytes) {{ return {source}; }}")));
        let ExprKind::Builtin { op: Builtin::Call(call), args } = &returned(&program).kind else { panic!("a call") };
        assert_eq!(*call, Call { kind, options, method: None }, "{source}");
        assert_eq!(args.len(), 2 + call.options.len());
    }
}

#[test]
fn the_length_of_code_does_not_copy_it() {
    let program = compile_ok(&in_contract("fn f(a: address) external view -> uint256 { return a.code.length; }"));
    assert!(matches!(returned(&program).kind, ExprKind::Builtin { op: Builtin::CodeSize, .. }));
}

/// A failure is built only once the condition is false.
#[test]
fn require_builds_its_failure_only_when_it_fails() {
    for failure in ["\"no\"", "E(1 / x)", "s", "bytes(s)"] {
        let source =
            format!("error E(x: uint256); fn f(x: uint256, s: string) external {{ require(x > 0, {failure}); }}");
        let program = compile_ok(&in_contract(&source));
        let [statement] = &program.functions[program.entries[0].function].body[..] else { panic!("one statement") };
        let StmtKind::If { then_body, else_body, .. } = &statement.kind else { panic!("{failure}: an `if`") };
        let bodies = [then_body, else_body].map(|b| b.iter().any(|s| matches!(s.kind, StmtKind::RevertWith(_))));
        assert_eq!(bodies.iter().filter(|b| **b).count(), 1, "{failure}");
    }
}

#[test]
fn catch_clauses_are_placed_by_kind() {
    let source = "fn f() external { try this.f() { } catch (e) { } catch Panic(c) { } catch Error(_) { } }";
    let program = compile_ok(&in_contract(source));
    let f = &program.functions[program.entries[0].function];
    let StmtKind::Try(attempt) = &f.body[0].kind else { panic!("a `try`") };
    let name = |c: &Option<barchan::lang::ir::Catch>| c.as_ref().unwrap().local.map(|l| f.locals[l].name.clone());
    assert_eq!(name(&attempt.any), Some("e".to_owned()));
    assert_eq!(name(&attempt.panic), Some("c".to_owned()));
    assert_eq!(name(&attempt.error), None);
}

/// Each contract that is created stands once in `children`, and what it creates stands in its own.
#[test]
fn children_are_complete_programs() {
    let program = compile_ok(
        "import { D, E } from \"d.barchan\";
contract C { fn f() external -> bytes { new D(1); new E(); new D(2); return E.creationCode; } }
--- d.barchan
contract E { constructor() payable { } } contract D { constructor(x: uint256) { new E(); } }",
    );
    let names = |p: &barchan::lang::ir::Program| p.children.iter().map(|c| c.name.clone()).collect::<Vec<_>>();
    assert_eq!(names(&program), ["D", "E"]);
    assert_eq!(names(&program.children[0]), ["E"]);
    assert!(program.children[1].payable_constructor && !program.children[0].payable_constructor);
    let ExprKind::Builtin { op: Builtin::CreationCode(child), .. } = returned(&program).kind else { panic!("code") };
    assert_eq!(program.children[child].name, "E");
}

#[test]
fn the_most_derived_receive_and_fallback_run() {
    let program = compile_ok(
        "abstract contract A { receive() external payable virtual { } fallback() external payable virtual { } }
contract C is A { receive() external payable override { revert(); } fallback() external payable override { } }",
    );
    let name = |f: usize| program.functions[f].name.as_str();
    assert_eq!(program.receive.map(name), Some("C.receive"));
    let (fallback, mutability) = program.fallback.unwrap();
    assert_eq!((name(fallback), mutability), ("C.fallback", barchan::lang::ir::Mutability::Payable));
    assert!(program.entries.is_empty());
}

/// Of several errors with one signature, the ABI names the contract's own, else the first that a revert names.
#[test]
fn the_abi_names_each_error_once() {
    let errors = |source: &str| -> Vec<String> {
        let program = compile_ok(source);
        let fields =
            |e: &barchan::lang::ir::ErrorDef| e.fields.iter().map(|f| f.0.clone()).collect::<Vec<_>>().join(",");
        program.errors.iter().map(|e| format!("{}({})", e.name, fields(e))).collect()
    };
    let files = "\n--- a.barchan\nerror E(first: uint256); error Unused();\n--- l.barchan\nlibrary L { error E(second: \
                 uint256); fn f() pure { revert E(1); } fn g() pure { require(false, E(2)); } }";
    for (body, expected) in [
        ("error Own(); fn f() external pure { L.f(); }", vec!["Own()", "E(second)"]),
        ("fn f() external pure { L.g(); }", vec!["E(second)"]),
        ("fn f() external pure { L.f(); L.g(); revert E(3); }", vec!["E(first)"]),
        ("fn f() external pure { revert E(3); }", vec!["E(first)"]),
        ("error E(own: uint256); fn f() external pure { L.f(); }", vec!["E(own)"]),
        ("fn E2(a: uint256) external { revert(abi.encodeCall(this.E2, 1)); }", vec![]),
    ] {
        let import = if body.contains("error E(") {
            "import { Unused } from \"a.barchan\";"
        } else {
            "import { E } from \"a.barchan\";"
        };
        let source = format!("import {{ L }} from \"l.barchan\"; {import}\ncontract C {{ {body} }}{files}");
        assert_eq!(errors(&source), expected, "{body}");
    }
}
