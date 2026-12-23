//! RFC 0034: compound and dynamic values in calldata, results, events, errors, `abi.*`, creations and calls.
//!
//! The worked examples of the ABI specification come from the frozen COMPAT cases. Other expected bytes are written by
//! hand.

use barchan::lang::interp::{Log, World};

use super::lang_common::check_files;
use super::*;

/// The specification's contract, whose functions return their arguments.
const FOO: &str = "contract Foo {
    fn bar(x: [bytes3; 2]) external pure -> [bytes3; 2] { return x; }
    fn sam(a: bytes, b: bool, c: [uint256]) external pure -> (bytes, bool, [uint256]) { return (a, b, c); }
    fn f(a: uint256, b: [uint32], c: bytes10, d: bytes) external pure -> (uint256, [uint32], bytes10, bytes) {
        return (a, b, c, d);
    }
    fn g(a: [[uint256]], b: [string]) external pure -> ([[uint256]], [string]) { return (a, b); }
}";

/// Replays every call of a frozen case that has literal calldata.
fn replay(id: &str, source: &str, calls: usize) {
    let p = program(source);
    let mut m = machine(&p);
    let steps = compat_steps(id);
    let steps: Vec<_> = steps.iter().filter(|s| !s["calldata"].is_null()).collect();
    assert_eq!(steps.len(), calls, "{id}");
    for (i, step) in steps.iter().enumerate() {
        let expect = &step["expect"];
        match m.call(ALICE, &bytes_of(&step["calldata"])).unwrap() {
            Outcome::Returned { data, .. } => {
                assert_eq!(expect["status"], "success", "{id} call {i}");
                assert_eq!(dump(&data), dump(&bytes_of(&expect["output"])), "{id} call {i}");
            }
            Outcome::Reverted { data } => {
                assert_eq!((&expect["status"], data), (&"revert".into(), vec![]), "{id} call {i}");
            }
        }
    }
}

#[test]
fn the_specification_s_examples() {
    replay("tooling/abi-example-fixed-array", FOO, 2);
    replay("tooling/abi-example-dynamic", FOO, 2);
    replay("tooling/abi-example-nested-dynamic", FOO, 1);
}

#[test]
fn offsets_may_leave_gaps_and_share_or_exchange_tails() {
    let source = "contract C { fn echo(a: bytes, b: bytes) external pure -> (bytes, bytes) { return (a, b); } }";
    replay("tooling/abi-nonstrict-offsets", source, 6);
}

/// Offsets and lengths that only a wrapping or unbounded addition would accept.
#[test]
fn a_length_or_offset_that_no_data_holds_reverts() {
    let p = program(FOO);
    let mut m = machine(&p);
    let max = pow2(256) - 1u8;
    let g = "g(uint256[][],string[])";
    let cases: Vec<Vec<BigUint>> = vec![
        vec![],
        vec![max.clone(), n(0x40), n(0)],
        vec![n(0x40), pow2(64), n(0)],
        // The second offset leads back past the start.
        vec![n(0x40), max.clone() - 31u8, n(0)],
        vec![n(0x40), n(0x40), max.clone()],
        vec![n(0x40), n(0x40), pow2(59)],
        vec![n(0x40), n(0x40), pow2(251)],
        // One element whose offset is one word too far.
        vec![n(0x60), n(0x40), n(0), n(1), n(0x40), n(0)],
    ];
    for args in cases {
        assert_eq!(answer(m.call(ALICE, &encoded_call(g, &args)).unwrap()), Err(vec![]), "{args:?}");
    }
    // An empty list needs its length and no more.
    let empty = [n(0x40), n(0x40), n(0)];
    assert_eq!(answer(m.call(ALICE, &encoded_call(g, &empty)).unwrap()), Ok(vec![n(0x40), n(0x60), n(0), n(0)]));
    // A `uint32` with a dirty byte inside a list.
    let dirty = [n(1), n(0x80), n(0), n(0xa0), n(1), pow2(32), n(0)];
    assert_eq!(answer(m.call(ALICE, &encoded_call("f(uint256,uint32[],bytes10,bytes)", &dirty)).unwrap()), Err(vec![]));
}

/// Four levels of shared tails describe 1024^4 elements in 131 KiB.
#[test]
fn shared_tails_cannot_exhaust_the_host() {
    let p = program("contract C { fn f(x: [[[[uint256]]]]) external pure -> uint256 { return x.length; } }");
    let mut args = vec![n(0x20)];
    for _ in 0..3 {
        args.push(n(1024));
        args.extend(vec![n(1024 * 32); 1024]);
    }
    args.push(n(1024));
    args.extend(vec![n(0); 1024]);
    let result = machine(&p).call(ALICE, &encoded_call("f(uint256[][][][])", &args));
    assert!(matches!(result, Err(RunError::TooLong { .. })), "{result:?}");
}

const PEER: &str = "struct In { a: uint8, b: [bytes2; 2] }
struct Out { xs: [In], s: string, k: int16 }
contract Peer {
    storage note: string;
    error Bad(who: uint256, why: string, xs: [uint8]);
    constructor(first: string, o: In) { note = first; require(o.a == 7); }
    fn echo(o: Out) external pure -> Out { return o; }
    fn read() external view -> string { return note; }
    fn fail() external pure { revert Bad(5, \"no\", [1, 2]); }
}";
const SHAPES: &str = "import { Peer, In, Out } from \"peer.barchan\";
contract C {
    fn pass(p: Peer, o: Out) external view -> (string, int16, uint256) {
        let r = p.echo(o);
        return (r.s, r.k, r.xs.length);
    }
    fn make() external -> string { return (new Peer(\"hello\", In { a: 7, b: [bytes2(0x0102), 0x0304] })).read(); }
    fn relay(p: Peer) external view { p.fail(); }
    fn enc(o: Out) external pure -> bytes { return abi.encode(uint8(9), o); }
    fn dec(d: bytes) external pure -> (uint8, Out) { let (n, o) = abi.decode(d, uint8, Out); return (n, o); }
    fn packed(xs: [uint8], ys: [bytes2; 2], s: string) external pure -> bytes {
        return abi.encodePacked(xs, uint8(3), ys, s);
    }
}";

fn shapes() -> Program {
    check_files(&[("contract.barchan", SHAPES), ("peer.barchan", PEER)]).unwrap()
}

/// The words of `Out { xs: [In { 1, [0x0102, 0x0304] }], s: "hi", k: -2 }` as one argument, by hand.
fn out() -> Vec<BigUint> {
    vec![
        n(0x20), // the struct
        n(0x60), // xs
        n(0xe0), // s
        int(-2),
        n(1), // xs.length: its element is static
        n(1),
        left("0102"),
        left("0304"),
        n(2), // s.length
        left("6869"),
    ]
}

const OUT: &str = "((uint8,bytes2[2])[],string,int16)";

#[test]
fn structs_cross_calls_creations_and_errors() {
    let p = shapes();
    let peer = &p.children[0];
    let (caller, callee) = (Address([1; 20]), Address([2; 20]));
    let mut world = World::new();
    world.install(caller, &p, None).unwrap();
    world.install(callee, peer, None).unwrap();
    let mut send = |to: Address, data: &[u8]| world.transact(ALICE, to, &BigUint::ZERO, data).unwrap().result;

    let echo = encoded_call(&format!("echo({OUT})"), &out());
    assert_eq!(send(callee, &echo), Ok(words(&out())));

    let mut args = vec![who(callee), n(0x40)];
    args.extend(out().split_off(1));
    let pass = encoded_call(&format!("pass(address,{OUT})"), &args);
    assert_eq!(send(caller, &pass), Ok(words(&[n(0x60), int(-2), n(1), n(2), left("6869")])));

    let hello = words(&[n(0x20), n(5), left("68656c6c6f")]);
    assert_eq!(send(caller, &encoded_call("make()", &[])), Ok(hello));

    let error =
        encoded_call("Bad(uint256,string,uint8[])", &[n(5), n(0x60), n(0xa0), n(2), left("6e6f"), n(2), n(1), n(2)]);
    assert_eq!(send(callee, &encoded_call("fail()", &[])), Err(error.clone()));
    assert_eq!(send(caller, &encoded_call("relay(address)", &[who(callee)])), Err(error));
}

#[test]
fn encode_decode_and_pack_hold_every_type() {
    let p = shapes();
    let mut m = machine(&p);
    // `abi.encode(9, o)`: the word, the offset of `o`, then `o`.
    let mut inner = vec![n(9), n(0x40)];
    inner.extend(out().split_off(1));
    let length = n(32 * inner.len() as u128);
    let wrapped = [vec![n(0x20), length], inner.clone()].concat();
    let encoded = m.call(ALICE, &encoded_call(&format!("enc({OUT})"), &out())).unwrap();
    assert_eq!(answer(encoded), Ok(wrapped.clone()));
    assert_eq!(answer(m.call(ALICE, &encoded_call("dec(bytes)", &wrapped)).unwrap()), Ok(inner));

    // The elements of an array are whole words. Everything else has its own width.
    let args = [n(0x80), left("0102"), left("0304"), n(0xc0), n(1), n(5), n(2), left("6869")];
    let packed = [words(&[n(5)]), vec![3], words(&[left("0102"), left("0304")]), b"hi".to_vec()].concat();
    let mut padded = packed.clone();
    padded.resize(128, 0);
    let expected = [words(&[n(0x20), n(packed.len() as u128)]), padded].concat();
    match m.call(ALICE, &encoded_call("packed(uint8[],bytes2[2],string)", &args)).unwrap() {
        Outcome::Returned { data, .. } => assert_eq!(dump(&data), dump(&expected)),
        reverted => panic!("{reverted:?}"),
    }
}

/// The topics are the frozen ones of `tooling/abi-indexed-compound`, which `cast keccak` gave.
#[test]
fn indexed_compounds_are_hashed_and_anonymous_events_have_no_signature() {
    let p = program(
        "struct Pair { number: int16, text: string }
         contract Compounds {
             event Compound(list: [uint256] indexed, pair: Pair indexed, raw: bytes indexed);
             event Quiet(a: uint8 indexed, b: bytes indexed, c: bool indexed, d: address indexed, e: string) anonymous;
             fn fire(list: [uint256], pair: Pair, raw: bytes) external { emit Compound(list, pair, raw); }
             fn quiet(raw: bytes) external { emit Quiet(1, raw, true, caller, \"hi\"); }
         }",
    );
    let mut m = machine(&p);
    let logs = |outcome| match outcome {
        Outcome::Returned { logs, .. } => logs,
        reverted => panic!("{reverted:?}"),
    };
    // [1, 2], (-2, "hi"), 0x6869
    let args = [
        vec![n(0x60), n(0xc0), n(0x140), n(2), n(1), n(2)],
        vec![int(-2), n(0x40), n(2), left("6869"), n(2), left("6869")],
    ]
    .concat();
    let fired = logs(m.call(ALICE, &encoded_call("fire(uint256[],(int16,string),bytes)", &args)).unwrap());
    let steps = compat_steps("tooling/abi-indexed-compound");
    let topics: Vec<[u8; 32]> = steps[1]["expect"]["logs"][0]["topics"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| bytes_of(t).try_into().unwrap())
        .collect();
    assert_eq!(fired, [Log { topics, data: vec![] }]);

    let quiet = logs(m.call(ALICE, &encoded_call("quiet(bytes)", &[n(0x20), n(2), left("6869")])).unwrap());
    // The hash of the two bytes `hi`, the last topic of the case above.
    let raw = word(&hex("7624778dedc75f8b322b9fa1632a610d40b85e106c7d9bf0e743a9ce291b9c6f"));
    let topics = vec![word(&n(1)), raw, word(&n(1)), word(&who(ALICE))];
    assert_eq!(quiet, [Log { topics, data: words(&[n(0x20), n(2), left("6869")]) }]);
}

#[test]
fn lists_and_bytes_as_values() {
    let p = contract(
        "fn fill(v: uint8, k: uint256) external pure -> uint256 { let x = [v; k]; return x.length; }
         fn at(i: uint256) external pure -> uint8 { let x: [uint8] = [5, 6, 7]; return x[i]; }
         fn copy() external pure -> (uint8, uint8) {
             let mut x: [uint8] = [1, 2];
             let y = x;
             x[1] = 9;
             return (x[1], y[1]);
         }
         fn each() external pure -> uint256 {
             let mut x: [[uint256]] = [[1, 2], [3]];
             let mut sum: uint256 = 0;
             for row in x { x[0][0] = 50; for v in row { sum = sum * 10 + v; } }
             return sum;
         }
         fn drop_local(i: uint256) external pure -> (uint256, uint256) {
             let mut x: [[uint256]] = [[1, 2], [3]];
             delete x[i];
             return (x[0].length, x[1].length);
         }
         fn byte(i: uint256) external pure -> bytes1 { let b: bytes = hex\"0a0b0c\"; return b[i]; }
         fn cut(i: uint256, j: uint256) external pure -> bytes32 { let b: bytes = hex\"0a0b0c\"; return bytes32(b[i..j]); }
         fn tail(i: uint256) external pure -> (uint256, bytes2) {
             let b: bytes = hex\"0a0b0c\";
             return (b[i..].length, bytes2(b[i..]));
         }
         fn join() external pure -> bytes32 {
             let b: bytes = hex\"0a0b\";
             return bytes32(bytes.concat(b, bytes2(0x0c00), b[..1], b));
         }
         fn text() external pure -> string { return string.concat(\"a\", \"\", \"bc\"); }",
    );
    let huge = pow2(256) - 1u8;
    const MEMORY: u8 = 0x41;
    check_rows(
        &p,
        &[
            ("fill", vec![n(7), n(0)], Ok(vec![n(0)])),
            ("fill", vec![n(7), n(1000)], Ok(vec![n(1000)])),
            ("fill", vec![n(7), pow2(64)], Err(panics(MEMORY))),
            ("fill", vec![n(7), huge.clone()], Err(panics(MEMORY))),
            ("at", vec![n(2)], Ok(vec![n(7)])),
            ("at", vec![n(3)], Err(panics(INDEX))),
            ("at", vec![huge.clone()], Err(panics(INDEX))),
            ("copy", vec![], Ok(vec![n(9), n(2)])),
            ("each", vec![], Ok(vec![n(123)])),
            ("drop_local", vec![n(0)], Ok(vec![n(0), n(1)])),
            ("drop_local", vec![n(2)], Err(panics(INDEX))),
            ("byte", vec![n(2)], Ok(vec![left("0c")])),
            ("byte", vec![n(3)], Err(panics(INDEX))),
            ("byte", vec![huge.clone()], Err(panics(INDEX))),
            ("cut", vec![n(1), n(3)], Ok(vec![left("0b0c")])),
            ("cut", vec![n(3), n(3)], Ok(vec![n(0)])),
            ("cut", vec![n(2), n(1)], Err(vec![])),
            ("cut", vec![n(1), n(4)], Err(vec![])),
            ("cut", vec![huge.clone(), huge], Err(vec![])),
            ("tail", vec![n(0)], Ok(vec![n(3), left("0a0b")])),
            ("tail", vec![n(2)], Ok(vec![n(1), left("0c")])),
            ("tail", vec![n(3)], Ok(vec![n(0), n(0)])),
            ("tail", vec![n(4)], Err(vec![])),
            ("join", vec![], Ok(vec![left("0a0b0c000a0a0b")])),
            ("text", vec![], Ok(vec![n(0x20), n(3), left("616263")])),
        ],
    );
    let mut m = machine(&p);
    let big = m.call_function(ALICE, "T.fill", &[n(7), pow2(63)]);
    assert!(matches!(big, Err(RunError::TooLong { .. })), "a node would run out of gas: {big:?}");
}
