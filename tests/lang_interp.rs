//! RFC 0030: the host interpreter of Barchan programs.
//!
//! Every expected value comes from `docs/language.md` and a hand calculation. The exhaustive 8-bit check compares
//! each operator with plain `i32` arithmetic. The last tests here run declared items on the real `word_math` export.
//! `lang_interp/world.rs` holds the tests with several accounts.

#[path = "lang_interp/abi.rs"]
mod abi;
mod common;
#[path = "common/lang.rs"]
mod lang_common;
#[path = "lang_interp/precompiles.rs"]
mod precompiles;
#[path = "lang_interp/storage.rs"]
mod storage;
#[path = "lang_interp/twin.rs"]
mod twin;
#[path = "lang_interp/world.rs"]
mod world;

use num_bigint::BigUint;

use barchan::address::Address;
use barchan::codegen::abi::keccak256;
use barchan::lang::interp::{FUEL, Machine, Outcome, RunError};
use barchan::lang::ir::{BinOp, Expr, ExprKind, Function, Local, Place, Program, Stmt, StmtKind, Ty, UnOp};
use barchan::lang::source::{Sources, Span};

use lang_common::{panic_data as panics, parallel, program};

const THIS: Address = Address([0xcc; 20]);
const ALICE: Address = Address([0xaa; 20]);
const BOB: Address = Address([0xbb; 20]);

const ASSERT: u8 = 0x01;
const OVERFLOW: u8 = 0x11;
const DIVISION: u8 = 0x12;
const ENUM: u8 = 0x21;
const INDEX: u8 = 0x32;

/// A contract whose body is `members`.
fn contract(members: &str) -> Program {
    program(&format!("contract T {{ {members} }}"))
}

fn machine(p: &Program) -> Machine<'_> {
    Machine::new(p, None, THIS).unwrap()
}

fn n(v: u128) -> BigUint {
    BigUint::from(v)
}

/// The two's complement word of `v`.
fn int(v: i128) -> BigUint {
    if v < 0 { pow2(256) - v.unsigned_abs() } else { n(v.unsigned_abs()) }
}

fn pow2(bits: u32) -> BigUint {
    BigUint::from(1u8) << bits
}

fn hex(digits: &str) -> BigUint {
    BigUint::parse_bytes(digits.as_bytes(), 16).unwrap()
}

/// A `bytesN` word: the digits on the left.
fn left(digits: &str) -> BigUint {
    hex(&format!("{digits:0<64}"))
}

fn who(a: Address) -> BigUint {
    BigUint::from_bytes_be(&a.0)
}

fn word(v: &BigUint) -> [u8; 32] {
    let bytes = v.to_bytes_be();
    let mut out = [0; 32];
    out[32 - bytes.len()..].copy_from_slice(&bytes);
    out
}

fn words(vs: &[BigUint]) -> Vec<u8> {
    vs.iter().flat_map(word).collect()
}

/// `data` as the words of a hexadecimal dump, for messages and comparison.
fn dump(data: &[u8]) -> String {
    data.chunks(32).map(hex::encode).collect::<Vec<_>>().join("\n")
}

/// A frozen COMPAT case. Its bytes come from the Solidity documentation, and pinned solc confirms them.
fn compat_steps(id: &str) -> Vec<serde_json::Value> {
    let path = format!("{}/compat/cases/{id}.json", env!("CARGO_MANIFEST_DIR"));
    let case: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    case["steps"].as_array().unwrap().clone()
}

/// The bytes of a `0x…` string.
fn bytes_of(v: &serde_json::Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap().strip_prefix("0x").unwrap()).unwrap()
}

/// `name(types)` called with the words of its arguments' encoding.
fn encoded_call(signature: &str, args: &[BigUint]) -> Vec<u8> {
    [&keccak256(signature.as_bytes())[..4], &words(args)].concat()
}

/// A call's result: its returned words, or its revert data.
type Answer = Result<Vec<BigUint>, Vec<u8>>;

fn answer(outcome: Outcome) -> Answer {
    match outcome {
        Outcome::Returned { data, .. } => Ok(data.chunks(32).map(BigUint::from_bytes_be).collect()),
        Outcome::Reverted { data } => Err(data),
    }
}

fn run(m: &mut Machine, name: &str, args: &[BigUint]) -> Answer {
    answer(m.call_function(ALICE, name, args).unwrap())
}

/// Checks a table of `(function, arguments, answer)` on one contract, and names each wrong row.
fn check_rows(p: &Program, rows: &[(&str, Vec<BigUint>, Answer)]) {
    let mut m = machine(p);
    let mut wrong = vec![];
    for (name, args, expected) in rows {
        let got = run(&mut m, &format!("T.{name}"), args);
        if got != *expected {
            wrong.push(format!("{name}({args:?}) gave {got:?}, not {expected:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn arithmetic_follows_the_language_page() {
    let p = contract(
        "fn inc(x: uint8) external pure -> uint8 { return x + 1; }
         fn inc_wrap(x: uint8) external pure -> uint8 { return x +% 1; }
         fn div(a: uint8, b: uint8) external pure -> uint8 { return a / b; }
         fn div_wrap(a: uint8, b: uint8) external pure -> uint8 { return a /% b; }
         fn rem(a: int8, b: int8) external pure -> int8 { return a % b; }
         fn sdiv(a: int8, b: int8) external pure -> int8 { return a / b; }
         fn sdiv_wrap(a: int8, b: int8) external pure -> int8 { return a /% b; }
         fn shr(a: int8, k: uint256) external pure -> int8 { return a >> k; }
         fn neg(a: int8) external pure -> int8 { return -a; }
         fn neg_wrap(a: int8) external pure -> int8 { return -%a; }
         fn big_mul(a: uint256, b: uint256) external pure -> uint256 { return a * b; }
         fn big_mul_wrap(a: uint256, b: uint256) external pure -> uint256 { return a *% b; }
         fn big_sdiv(a: int256, b: int256) external pure -> int256 { return a / b; }
         fn mixed(a: uint8, b: uint16) external pure -> uint16 { return a + b; }",
    );
    let half = pow2(128);
    let min256 = pow2(255);
    check_rows(
        &p,
        &[
            ("inc", vec![n(254)], Ok(vec![n(255)])),
            ("inc", vec![n(255)], Err(panics(OVERFLOW))),
            ("inc_wrap", vec![n(255)], Ok(vec![n(0)])),
            ("div", vec![n(7), n(0)], Err(panics(DIVISION))),
            ("div_wrap", vec![n(7), n(0)], Err(panics(DIVISION))),
            ("rem", vec![int(7), int(0)], Err(panics(DIVISION))),
            ("sdiv", vec![int(-3), int(2)], Ok(vec![int(-1)])),
            ("shr", vec![int(-3), n(1)], Ok(vec![int(-2)])),
            ("rem", vec![int(-3), int(2)], Ok(vec![int(-1)])),
            ("rem", vec![int(3), int(-2)], Ok(vec![int(1)])),
            ("sdiv", vec![int(-128), int(-1)], Err(panics(OVERFLOW))),
            ("sdiv_wrap", vec![int(-128), int(-1)], Ok(vec![int(-128)])),
            ("rem", vec![int(-128), int(-1)], Ok(vec![n(0)])),
            ("neg", vec![int(-128)], Err(panics(OVERFLOW))),
            ("neg", vec![int(-127)], Ok(vec![n(127)])),
            ("neg_wrap", vec![int(-128)], Ok(vec![int(-128)])),
            ("big_mul", vec![half.clone(), half.clone() - 1u8], Ok(vec![(half.clone() << 128) - &half])),
            ("big_mul", vec![half.clone(), half.clone()], Err(panics(OVERFLOW))),
            ("big_mul_wrap", vec![half.clone() + 1u8, half.clone()], Ok(vec![half])),
            ("big_sdiv", vec![min256.clone(), int(-1)], Err(panics(OVERFLOW))),
            ("big_sdiv", vec![min256, n(2)], Ok(vec![hex(&format!("c{}", "0".repeat(63)))])),
            ("mixed", vec![n(255), n(1)], Ok(vec![n(256)])),
        ],
    );
}

#[test]
fn shifts_at_and_past_the_width() {
    let p = contract(
        "fn shl(a: uint8, k: uint256) external pure -> uint8 { return a << k; }
         fn shr(a: uint8, k: uint256) external pure -> uint8 { return a >> k; }
         fn sshl(a: int16, k: uint16) external pure -> int16 { return a << k; }
         fn sshr(a: int16, k: uint256) external pure -> int16 { return a >> k; }
         fn bshl(a: bytes3, k: uint256) external pure -> bytes3 { return a << k; }
         fn bshr(a: bytes3, k: uint256) external pure -> bytes3 { return a >> k; }",
    );
    let huge = pow2(256) - 1u8;
    check_rows(
        &p,
        &[
            ("shl", vec![n(0xff), n(0)], Ok(vec![n(0xff)])),
            ("shl", vec![n(0xff), n(7)], Ok(vec![n(0x80)])),
            ("shl", vec![n(0xff), n(8)], Ok(vec![n(0)])),
            ("shl", vec![n(0xff), huge.clone()], Ok(vec![n(0)])),
            ("shr", vec![n(0xff), n(7)], Ok(vec![n(1)])),
            ("shr", vec![n(0xff), n(8)], Ok(vec![n(0)])),
            ("shr", vec![n(0xff), n(256)], Ok(vec![n(0)])),
            ("sshl", vec![n(0x4001), n(1)], Ok(vec![int(-0x7ffe)])),
            ("sshl", vec![int(-1), n(15)], Ok(vec![int(-0x8000)])),
            ("sshl", vec![int(-1), n(16)], Ok(vec![n(0)])),
            ("sshr", vec![int(-0x8000), n(15)], Ok(vec![int(-1)])),
            ("sshr", vec![int(-0x8000), n(16)], Ok(vec![int(-1)])),
            ("sshr", vec![int(-1), huge.clone()], Ok(vec![int(-1)])),
            ("sshr", vec![n(0x7fff), huge.clone()], Ok(vec![n(0)])),
            ("bshl", vec![left("123456"), n(4)], Ok(vec![left("234560")])),
            ("bshr", vec![left("123456"), n(4)], Ok(vec![left("012345")])),
            ("bshl", vec![left("123456"), n(24)], Ok(vec![n(0)])),
            ("bshr", vec![left("123456"), n(23)], Ok(vec![n(0)])),
            ("bshr", vec![left("923456"), n(23)], Ok(vec![left("000001")])),
            ("bshr", vec![left("923456"), huge], Ok(vec![n(0)])),
        ],
    );
}

#[test]
fn conversions_keep_the_documented_bits() {
    let p = program(
        "enum Mode { Off, On, Auto }
         contract T {
             fn low(x: uint16) external pure -> uint8 { return uint8(x); }
             fn first(x: bytes2) external pure -> bytes1 { return bytes1(x); }
             fn longer(x: bytes2) external pure -> bytes4 { return x; }
             fn slow(x: int16) external pure -> int8 { return int8(x); }
             fn sign(x: uint8) external pure -> int8 { return int8(x); }
             fn unsign(x: int8) external pure -> uint8 { return uint8(x); }
             fn widen(x: int8) external pure -> int256 { return x; }
             fn number(x: bytes2) external pure -> uint16 { return uint16(x); }
             fn pack(x: uint16) external pure -> bytes2 { return bytes2(x); }
             fn addr(x: uint160) external pure -> address { return address(x); }
             fn addr_bytes(x: address) external pure -> bytes20 { return bytes20(x); }
             fn mode(x: uint256) external pure -> Mode { return Mode(x); }
             fn index(x: Mode) external pure -> uint8 { return uint8(x); }
             fn flip(x: bytes2) external pure -> bytes2 { return ~x; }
             fn mask(x: int8, y: int8) external pure -> int8 { return x & y; }
             fn before(x: bytes2, y: bytes2) external pure -> bool { return x < y; }
         }",
    );
    check_rows(
        &p,
        &[
            ("low", vec![n(0x1234)], Ok(vec![n(0x34)])),
            ("first", vec![left("1234")], Ok(vec![left("12")])),
            ("longer", vec![left("1234")], Ok(vec![left("12340000")])),
            ("slow", vec![n(0x01ff)], Ok(vec![int(-1)])),
            ("slow", vec![int(-0x7f81)], Ok(vec![n(0x7f)])),
            ("sign", vec![n(255)], Ok(vec![int(-1)])),
            ("unsign", vec![int(-1)], Ok(vec![n(255)])),
            ("widen", vec![int(-128)], Ok(vec![int(-128)])),
            ("number", vec![left("1234")], Ok(vec![n(0x1234)])),
            ("pack", vec![n(0x12)], Ok(vec![left("0012")])),
            ("addr", vec![n(5)], Ok(vec![n(5)])),
            ("addr_bytes", vec![who(BOB)], Ok(vec![left(&"bb".repeat(20))])),
            ("mode", vec![n(2)], Ok(vec![n(2)])),
            ("mode", vec![n(3)], Err(panics(ENUM))),
            ("mode", vec![pow2(255)], Err(panics(ENUM))),
            ("index", vec![n(1)], Ok(vec![n(1)])),
            ("flip", vec![left("1234")], Ok(vec![left("edcb")])),
            ("mask", vec![int(-2), n(7)], Ok(vec![n(6)])),
            ("before", vec![left("01ff"), left("0200")], Ok(vec![n(1)])),
        ],
    );
}

#[test]
fn an_index_past_the_end_panics() {
    let p = program(
        "struct Row { cells: [uint8; 3] }
         fn make() pure -> [uint8; 3] { return [1, 2, 3]; }
         contract T {
             fn get(i: uint256) external pure -> uint8 { let a: [uint8; 3] = [10, 20, 30]; return a[i]; }
             fn put(i: uint8) external pure -> uint8 {
                 let mut r = Row { cells: [10, 20, 30] };
                 r.cells[i] += 1;
                 return r.cells[0] + r.cells[1] + r.cells[2];
             }
             fn temp(i: uint256) external pure -> uint8 { return make()[i]; }
             fn two(i: uint256, j: uint256) external pure -> uint8 {
                 let a: [[uint8; 2]; 3] = [[1, 2], [3, 4], [5, 6]];
                 return a[i][1 / j];
             }
         }",
    );
    check_rows(
        &p,
        &[
            ("get", vec![n(2)], Ok(vec![n(30)])),
            ("get", vec![n(3)], Err(panics(INDEX))),
            ("get", vec![pow2(64)], Err(panics(INDEX))),
            ("put", vec![n(2)], Ok(vec![n(61)])),
            ("put", vec![n(3)], Err(panics(INDEX))),
            ("temp", vec![n(0)], Ok(vec![n(1)])),
            ("temp", vec![n(3)], Err(panics(INDEX))),
            ("two", vec![n(2), n(1)], Ok(vec![n(6)])),
            ("two", vec![n(2), n(0)], Err(panics(DIVISION))),
        ],
    );
}

/// Each copy would change with its source if two names shared memory.
#[test]
fn compound_values_are_copied() {
    let p = program(
        "struct Inner { v: uint256 }
         struct Outer { a: Inner, list: [Inner; 2] }
         fn bump(mut o: Outer) pure -> Outer { o.a.v += 100; o.list[1].v += 100; return o; }
         contract T {
             fn bind() external pure -> (uint256, uint256) {
                 let mut x = Outer { a: Inner { v: 1 }, list: [Inner { v: 2 }, Inner { v: 3 }] };
                 let y = x;
                 x.a.v = 9;
                 x.list[0].v = 9;
                 return (y.a.v, y.list[0].v);
             }
             fn nest() external pure -> (uint256, uint256) {
                 let mut i = Inner { v: 5 };
                 let mut x = Outer { a: i, list: [i; 2] };
                 i.v = 6;
                 x.list[0].v = 7;
                 return (x.a.v, x.list[1].v);
             }
             fn argument() external pure -> (uint256, uint256, uint256) {
                 let x = Outer { a: Inner { v: 1 }, list: [Inner { v: 2 }; 2] };
                 let y = bump(x);
                 return (x.a.v, x.list[1].v, y.list[1].v);
             }
             fn element() external pure -> uint256 {
                 let mut list = [Inner { v: 1 }, Inner { v: 2 }];
                 let first = list[0];
                 list[0] = list[1];
                 list[1] = first;
                 list[0].v += 10;
                 return list[0].v * 100 + list[1].v;
             }
             fn iterate() external pure -> uint256 {
                 let mut list: [uint256; 3] = [1, 2, 3];
                 let mut sum: uint256 = 0;
                 for x in list { list[2] = 50; sum += x; }
                 return sum;
             }
             fn swap(a: uint256, b: uint256) external pure -> (uint256, uint256) {
                 let mut x = a;
                 let mut y = b;
                 (x, y) = (y, x);
                 return (x, y);
             }
         }",
    );
    check_rows(
        &p,
        &[
            ("bind", vec![], Ok(vec![n(1), n(2)])),
            ("nest", vec![], Ok(vec![n(5), n(5)])),
            ("argument", vec![], Ok(vec![n(1), n(2), n(102)])),
            ("element", vec![], Ok(vec![n(1201)])),
            ("iterate", vec![], Ok(vec![n(6)])),
            ("swap", vec![n(1), n(2)], Ok(vec![n(2), n(1)])),
        ],
    );
}

/// `at(k)` logs `k`, so the logs are the evaluation order.
#[test]
fn operands_run_in_the_documented_order() {
    let p = program(
        "struct Pair { a: uint256, b: uint256 }
         contract T {
             storage m: uint256 => uint256 => uint256;
             event At(k: uint256);
             fn at(k: uint256) internal -> uint256 { emit At(k); return k; }
             fn yes(k: uint256) internal -> bool { emit At(k); return true; }
             fn three(a: uint256, b: uint256, c: uint256) internal -> uint256 { return a + b + c; }
             fn binary() external { let x = at(1) - at(0) * at(1); }
             fn arguments() external { let x = three(at(3), at(1), at(2)); }
             fn fields() external { let x = Pair { b: at(1), a: at(2) }; require(x.a == 2 && x.b == 1); }
             fn elements() external { let x = [at(3), at(2), at(1)]; }
             fn repeat() external { let x = [at(4); 3]; }
             fn assign() external { m[at(2)][at(3)] = at(1); }
             fn compound() external { m[at(2)][at(3)] += at(1); }
             fn tuple() external { let mut a = [0, 0, 0, uint256(0)]; (a[at(3)], a[at(1)]) = (at(0), at(2)); }
             fn short() external { let x = yes(1) || yes(2); let y = !yes(3) && yes(4); }
             fn choose() external { let x = yes(1) ? at(2) : at(3); }
             fn range() external { for i in at(0)..at(2) { at(5); } }
             fn condition() external { let mut i: uint256 = 0; while at(i) < 2 { i += 1; } }
         }",
    );
    let rows: &[(&str, &[u128])] = &[
        ("binary", &[1, 0, 1]),
        ("arguments", &[3, 1, 2]),
        ("fields", &[1, 2]),
        ("elements", &[3, 2, 1]),
        ("repeat", &[4]),
        ("assign", &[1, 2, 3]),
        ("compound", &[1, 2, 3]),
        ("tuple", &[0, 2, 3, 1]),
        ("short", &[1, 3]),
        ("choose", &[1, 2]),
        ("range", &[0, 2, 5, 5]),
        ("condition", &[0, 1, 2]),
    ];
    for (name, expected) in rows {
        let outcome = machine(&p).call_function(ALICE, &format!("T.{name}"), &[]).unwrap();
        let Outcome::Returned { logs, .. } = outcome else { panic!("{name}: {outcome:?}") };
        let got: Vec<BigUint> = logs.iter().map(|l| BigUint::from_bytes_be(&l.data)).collect();
        assert_eq!(got, expected.iter().map(|k| n(*k)).collect::<Vec<_>>(), "{name}");
    }
}

#[test]
fn loops_run_exactly_their_range() {
    let p = contract(
        "fn count(a: uint8, b: uint8) external pure -> uint256 {
             let mut c: uint256 = 0;
             for i in a..b { c += 1; }
             return c;
         }
         fn last(a: uint256) external pure -> uint256 {
             let mut l: uint256 = 0;
             for i in a..uint256.max { l = i; }
             return l;
         }
         fn odd(b: uint8) external pure -> uint256 {
             let mut s: uint256 = 0;
             for i in 0..b { if i % 2 == 0 { continue; } if i > 6 { break; } s += i; }
             return s;
         }
         fn find(b: uint8) external pure -> uint8 {
             for i in 0..b { for j in 0..b { if i * j == 6 { return i; } } }
             return 99;
         }
         fn checks(k: uint8) external pure { if k == 0 { revert(); } else if k == 1 { assert(k == 2); } require(k > 2); }",
    );
    let max = pow2(256) - 1u8;
    check_rows(
        &p,
        &[
            ("count", vec![n(250), n(255)], Ok(vec![n(5)])),
            ("count", vec![n(0), n(255)], Ok(vec![n(255)])),
            ("count", vec![n(255), n(255)], Ok(vec![n(0)])),
            ("count", vec![n(9), n(3)], Ok(vec![n(0)])),
            ("last", vec![max.clone() - 3u8], Ok(vec![max.clone() - 1u8])),
            ("last", vec![max], Ok(vec![n(0)])),
            ("odd", vec![n(100)], Ok(vec![n(9)])),
            ("find", vec![n(5)], Ok(vec![n(2)])),
            ("find", vec![n(2)], Ok(vec![n(99)])),
            ("checks", vec![n(0)], Err(vec![])),
            ("checks", vec![n(1)], Err(panics(ASSERT))),
            ("checks", vec![n(2)], Err(vec![])),
            ("checks", vec![n(3)], Ok(vec![])),
        ],
    );
}

const TOKEN: &str = "enum Mode { Open, Shut }
contract T {
    storage mode: Mode;
    storage balances: address => uint256;
    event Transfer(from: address indexed, to: address indexed, value: uint256);
    constructor(owner: address, supply: uint256) { balances[owner] = supply; }
    fn transfer(to: address, value: uint256) public {
        balances[caller] -= value;
        balances[to] += value;
        emit Transfer(caller, to, value);
    }
    fn pay(a: address, x: uint256, b: address, y: uint256) external { transfer(a, x); transfer(b, y); }
    fn balanceOf(who: address) external view -> uint256 { return balances[who]; }
    fn set(m: Mode) external { mode = m; }
    fn get() external view -> Mode { return mode; }
    fn me() external view -> address { return this; }
}";

/// `keccak256("Transfer(address,address,uint256)")`.
const TRANSFER: &str = "ddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef";

fn calldata(selector: &str, args: &[BigUint]) -> Vec<u8> {
    let mut data = hex::decode(selector).unwrap();
    data.extend(words(args));
    data
}

#[test]
fn a_late_failure_discards_every_write_and_log() {
    let p = program(TOKEN);
    let mut m = machine(&p);
    m.construct(BOB, &[who(ALICE), n(10)]).unwrap();
    let carol = n(0xca);
    let before = m.storage().clone();
    assert_eq!(before.len(), 1);
    let failed = m.call_function(ALICE, "T.pay", &[who(BOB), n(4), carol.clone(), n(7)]).unwrap();
    assert_eq!(failed, Outcome::Reverted { data: panics(OVERFLOW) });
    assert_eq!(*m.storage(), before);

    let paid = m.call_function(ALICE, "T.pay", &[who(BOB), n(4), carol.clone(), n(6)]).unwrap();
    let Outcome::Returned { data, logs, writes } = paid else { panic!("{paid:?}") };
    assert!(data.is_empty());
    assert_eq!(writes.len(), 4);
    let topics = |to: &BigUint| vec![word(&hex(TRANSFER)), word(&who(ALICE)), word(to)];
    assert_eq!((&logs[0].topics, &logs[0].data), (&topics(&who(BOB)), &words(&[n(4)])));
    assert_eq!((&logs[1].topics, &logs[1].data), (&topics(&carol), &words(&[n(6)])));
    // The sender's balance is now zero, so its slot is absent.
    assert_eq!(m.storage().len(), 2);
    for (owner, balance) in [(who(ALICE), 0), (who(BOB), 4), (carol, 6)] {
        assert_eq!(run(&mut m, "T.balanceOf", &[owner]), Ok(vec![n(balance)]));
    }
}

#[test]
fn calldata_is_decoded_as_the_abi_does() {
    let p = program(TOKEN);
    let mut m = machine(&p);
    m.construct(BOB, &[who(ALICE), n(10)]).unwrap();
    let mut call = |data: &[u8]| answer(m.call(ALICE, data).unwrap());
    let balance = calldata("70a08231", &[who(ALICE)]);
    assert_eq!(call(&balance), Ok(vec![n(10)]));
    assert_eq!(call(&[balance.clone(), vec![1, 2, 3]].concat()), Ok(vec![n(10)]), "extra data is ignored");
    assert_eq!(call(&balance[..35]), Err(vec![]), "one byte short");
    assert_eq!(call(&calldata("70a08231", &[who(ALICE) + pow2(160)])), Err(vec![]), "a dirty address");
    assert_eq!(call(&calldata("deadbeef", &[])), Err(vec![]), "an unknown selector");
    assert_eq!(call(&[0x70, 0xa0, 0x82]), Err(vec![]), "a short selector");
    assert_eq!(call(&[]), Err(vec![]));
    assert_eq!(call(&calldata("a9059cbb", &[who(BOB), n(3)])), Ok(vec![]));
    assert_eq!(call(&calldata("70a08231", &[who(BOB)])), Ok(vec![n(3)]));
    assert_eq!(run(&mut m, "T.me", &[]), Ok(vec![who(THIS)]));
}

#[test]
fn constructor_arguments_follow_the_same_rules() {
    let p = program(TOKEN);
    let reverted = Outcome::Reverted { data: vec![] };
    let mut m = machine(&p);
    assert_eq!(m.construct(BOB, &[who(ALICE)]).unwrap(), reverted, "one argument short");
    assert_eq!(m.construct(BOB, &[pow2(160), n(1)]).unwrap(), reverted, "a dirty address");
    assert!(m.storage().is_empty());
    assert!(
        matches!(m.construct(BOB, &[n(1), n(2), n(3)]).unwrap(), Outcome::Returned { .. }),
        "extra data is ignored"
    );
    assert!(matches!(m.construct(BOB, &[pow2(256), n(1)]), Err(RunError::Arguments(_))));
}

/// The two hashes are published values: `keccak256` of two zero words, and of the word 1 then the word 0.
#[test]
fn storage_uses_the_documented_slots_and_canonical_words() {
    let p = program(
        "contract T layout whole {
         storage by: uint256 => uint256;
         storage small: uint8;
         storage flag: bool;
         storage tag: bytes2;
         storage signed: int8;
         fn put(k: uint256, v: uint256) external { by[k] = v; }
         fn pack() external { small = 7; flag = true; tag = 0x1234; signed = -2; }
         fn number() external view -> uint8 { return small; }
         fn bump() external { small += 1; }
         fn sign() external view -> int8 { return signed; }
         fn first() external view -> bytes2 { return tag; } }",
    );
    let mut m = machine(&p);
    run(&mut m, "T.put", &[n(0), n(5)]).unwrap();
    run(&mut m, "T.put", &[n(1), n(6)]).unwrap();
    run(&mut m, "T.pack", &[]).unwrap();
    let slots: Vec<(String, BigUint)> =
        m.storage().iter().map(|(k, v)| (hex::encode(k), BigUint::from_bytes_be(v))).collect();
    let at = |k: u8| format!("{k:064x}");
    assert_eq!(
        slots,
        [
            (at(1), n(7)),
            (at(2), n(1)),
            (at(3), left("1234")),
            (at(4), int(-2)),
            ("ad3228b676f7d3cd4284a5443f17f1962b36e491b30a40b2405849e597ba5fb5".to_owned(), n(5)),
            ("ada5013122d395ba3c54772283fb069b10426056ef8ca54750cb9bb552a59e7d".to_owned(), n(6)),
        ]
    );
    m.set_storage(word(&n(1)), word(&n(256)));
    m.set_storage(word(&n(3)), word(&(left("1234") + 1u8)));
    m.set_storage(word(&n(4)), word(&n(128)));
    for name in ["T.number", "T.bump", "T.first", "T.sign"] {
        assert_eq!(run(&mut m, name, &[]), Err(vec![]), "{name} reads a noncanonical word");
    }
}

#[test]
fn the_step_limit_is_an_error_at_its_exact_boundary() {
    let p = contract(
        "storage done: uint256;
         fn spin(k: uint256) external { for i in 0..k { } done = 1; }
         fn forever() external pure { while true { } }",
    );
    let mut m = machine(&p);
    // The `for` statement, ten iterations and the assignment.
    m.fuel = 12;
    let spin = |m: &mut Machine, k| m.call_function(ALICE, "T.spin", &[n(k)]);
    assert!(matches!(spin(&mut m, 10), Ok(Outcome::Returned { .. })));
    assert_eq!(m.storage().len(), 1);
    m.set_storage([0; 32], [0; 32]);
    assert_eq!(spin(&mut m, 11), Err(RunError::OutOfSteps { limit: 12 }));
    assert!(m.storage().is_empty(), "a cut-short run changes nothing");
    m.fuel = 13;
    assert!(matches!(spin(&mut m, 11), Ok(Outcome::Returned { .. })));
    m.fuel = 1000;
    assert_eq!(m.call_function(ALICE, "T.forever", &[]), Err(RunError::OutOfSteps { limit: 1000 }));
}

/// Work on a long value counts by its words, or a few statements could take minutes. A generated program that copied a
/// growing list of lists once ran for more than eight.
#[test]
fn a_step_covers_one_word_of_a_value() {
    let p = contract(
        "storage rows: [[uint256]];
         storage text: bytes;
         fn grow(k: uint256) external { for i in 0..k { rows.push([i]); let copy = rows; } }
         fn note(k: uint256) external { text = abi.encode([k; 10]); }
         fn drop() external { delete rows; }
         fn hush() external { delete text; }
         fn local(k: uint256) external pure { let mut a = [k; 100]; delete a; }",
    );
    let mut m = machine(&p);
    // A list or array counts for one word more than its elements, and each value's first word is free.
    let cases: [(&str, &[u64], u64); 5] = [
        // The loop; ten iterations of two statements that push a list of one; and 1 to 10 such lists copied.
        ("T.grow", &[10], 1 + 10 * (1 + 2 + 1) + 2 * (1..=10).sum::<u64>()),
        // The statement, the array, its encoding and the ten slots.
        ("T.note", &[7], 1 + 10 + 10 + 10),
        // The statement, the ten rows and the element of each.
        ("T.drop", &[], 1 + 10 + 10),
        ("T.hush", &[], 1 + 10),
        // Two statements that each make the array.
        ("T.local", &[7], 2 + 100 + 100),
    ];
    for (name, args, steps) in cases {
        let args: Vec<BigUint> = args.iter().map(|k| BigUint::from(*k)).collect();
        m.fuel = steps - 1;
        assert_eq!(m.call_function(ALICE, name, &args), Err(RunError::OutOfSteps { limit: steps - 1 }), "{name}");
        m.fuel = steps;
        assert!(matches!(m.call_function(ALICE, name, &args), Ok(Outcome::Returned { .. })), "{name}");
    }
    assert!(m.storage().is_empty());
    // About 40,000 statements, which would copy 50 million lists.
    m.fuel = FUEL;
    assert_eq!(m.call_function(ALICE, "T.grow", &[n(10_000)]), Err(RunError::OutOfSteps { limit: FUEL }));
}

#[test]
fn the_call_depth_limit_is_an_error_at_its_exact_boundary() {
    let p = contract(
        "fn sum(k: uint256) public pure -> uint256 { if k == 0 { return 0; } else { return (0 + (k + sum(k - 1))); } }",
    );
    let mut m = machine(&p);
    m.call_depth = 5;
    let sum = |m: &mut Machine, k| m.call_function(ALICE, "T.sum", &[n(k)]).map(answer);
    assert_eq!(sum(&mut m, 4), Ok(Ok(vec![n(10)])));
    assert_eq!(sum(&mut m, 5), Err(RunError::CallDepth { limit: 5 }));
    m.call_depth = 1024;
    assert_eq!(sum(&mut m, 1023), Ok(Ok(vec![n(523_776)])));
    assert_eq!(sum(&mut m, 1024), Err(RunError::CallDepth { limit: 1024 }));
    // The nesting limit still protects the host's stack when the caller lifts the call limit.
    m.call_depth = usize::MAX;
    assert!(matches!(sum(&mut m, 1 << 20), Err(RunError::Nesting { .. })));
}

#[test]
fn a_direct_call_checks_its_words() {
    let p = program(
        "struct Pair { a: uint8, b: [bool; 2] }
         fn flip(p: Pair) pure -> Pair { return Pair { a: p.a + 1, b: [p.b[1], p.b[0]] }; }
         contract T { fn go() external pure -> uint8 { return flip(Pair { a: 1, b: [true, false] }).a; } }",
    );
    let mut m = machine(&p);
    assert_eq!(run(&mut m, "flip", &[n(4), n(1), n(0)]), Ok(vec![n(5), n(0), n(1)]));
    assert!(matches!(m.call_function(ALICE, "flip", &[n(4), n(1)]), Err(RunError::Arguments(_))));
    assert!(matches!(m.call_function(ALICE, "flip", &[n(4), n(1), n(2)]), Err(RunError::Arguments(_))));
    assert_eq!(m.call_function(ALICE, "flop", &[]), Err(RunError::UnknownFunction("flop".to_owned())));
}

#[test]
fn items_run_the_export_on_limbs() {
    let export = common::load("word_math/real-word_math");
    let p = program(
        "item mul_words(uint256, uint256) -> (uint256);
         item div_words(uint256, uint64) -> (uint256);
         contract T {
             storage seen: uint256;
             fn mul(a: uint256, b: uint256) external { seen = 1; seen = mul_words(a, b); }
             fn div(a: uint256, d: uint64) external pure -> uint256 { return div_words(a, d); }
         }",
    );
    let mut m = Machine::new(&p, Some(&export), THIS).unwrap();
    let half = pow2(128);
    let a = half.clone() * 3u8 + 5u8;
    assert_eq!(run(&mut m, "T.mul", &[a.clone(), n(7)]), Ok(vec![]));
    assert_eq!(m.storage()[&[0; 32]], word(&(half.clone() * 21u8 + 35u8)));
    assert_eq!(run(&mut m, "T.mul", &[half.clone(), half.clone()]), Err(vec![]), "outside the domain");
    assert_eq!(m.storage()[&[0; 32]], word(&(half.clone() * 21u8 + 35u8)));
    assert_eq!(run(&mut m, "T.div", &[half.clone() * 3u8 + 5u8, n(2)]), Ok(vec![half.clone() + (half >> 1) + 2u8]));
    assert_eq!(run(&mut m, "T.div", &[a, n(0)]), Err(vec![]));

    assert!(Machine::new(&p, None, THIS).is_err(), "the items need an export");
    let wrong = program(
        "item mul_words(uint64, uint256) -> (uint256);
         contract T { fn f(a: uint64) external pure -> uint256 { return mul_words(a, 1); } }",
    );
    assert!(Machine::new(&wrong, Some(&export), THIS).is_err(), "the item has another layout");
}

/// A program of one function `f(a: lhs, b: rhs) -> result { return value; }`, without the checker.
fn one_function(lhs: Ty, rhs: Ty, result: Ty, value: ExprKind) -> Program {
    let local = |name: &str, ty| Local { name: name.to_owned(), ty, mutable: false, span: Span::default() };
    let span = Span::default();
    let value = Expr { kind: value, ty: result.clone(), span };
    let f = Function {
        name: "f".to_owned(),
        params: vec![0, 1],
        result,
        locals: vec![local("a", lhs), local("b", rhs)],
        body: vec![Stmt { kind: StmtKind::Return(Some(value)), span }],
        span,
    };
    Program {
        name: "T".to_owned(),
        sources: Sources::default(),
        structs: vec![],
        enums: vec![],
        contracts: vec![],
        packing: None,
        storage: vec![],
        immutables: vec![],
        events: vec![],
        errors: vec![],
        items: vec![],
        functions: vec![f],
        entries: vec![],
        receive: None,
        fallback: None,
        constructor: None,
        payable_constructor: false,
        children: vec![],
        linearization: vec!["T".to_owned()],
    }
}

fn operand(local: usize, ty: &Ty) -> Box<Expr> {
    let place = Place::Local { local, path: vec![] };
    Box::new(Expr { kind: ExprKind::Load(place), ty: ty.clone(), span: Span::default() })
}

/// The one 8-bit value congruent to `v`.
fn wrap(v: i32, signed: bool) -> i32 {
    let low = v & 0xff;
    if signed && low > 127 { low - 256 } else { low }
}

/// The page's rule for one operator on 8-bit values. `Err` is a panic code.
fn model(op: BinOp, a: i32, b: i32, signed: bool) -> Result<i32, u8> {
    let checked = |v: i32| if v == wrap(v, signed) { Ok(v) } else { Err(OVERFLOW) };
    let divides = matches!(op, BinOp::Div | BinOp::DivWrapping | BinOp::Rem);
    if divides && b == 0 {
        return Err(DIVISION);
    }
    match op {
        BinOp::Add => checked(a + b),
        BinOp::Sub => checked(a - b),
        BinOp::Mul => checked(a * b),
        BinOp::Div => checked(a / b),
        BinOp::Rem => Ok(a % b),
        BinOp::AddWrapping => Ok(wrap(a + b, signed)),
        BinOp::SubWrapping => Ok(wrap(a - b, signed)),
        BinOp::MulWrapping => Ok(wrap(a * b, signed)),
        BinOp::DivWrapping => Ok(wrap(a / b, signed)),
        BinOp::Shl => Ok(if b < 8 { wrap(a << b, signed) } else { 0 }),
        BinOp::Shr => Ok(a >> b.min(8)),
        BinOp::BitAnd => Ok(a & b),
        BinOp::BitOr => Ok(a | b),
        BinOp::BitXor => Ok(a ^ b),
        BinOp::Eq => Ok(i32::from(a == b)),
        BinOp::Ne => Ok(i32::from(a != b)),
        BinOp::Lt => Ok(i32::from(a < b)),
        BinOp::Le => Ok(i32::from(a <= b)),
        BinOp::Gt => Ok(i32::from(a > b)),
        BinOp::Ge => Ok(i32::from(a >= b)),
        BinOp::And | BinOp::Or => unreachable!("not on integers"),
    }
}

const INTEGER_OPS: [BinOp; 20] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::Div,
    BinOp::Rem,
    BinOp::AddWrapping,
    BinOp::SubWrapping,
    BinOp::MulWrapping,
    BinOp::DivWrapping,
    BinOp::Shl,
    BinOp::Shr,
    BinOp::BitAnd,
    BinOp::BitOr,
    BinOp::BitXor,
    BinOp::Eq,
    BinOp::Ne,
    BinOp::Lt,
    BinOp::Le,
    BinOp::Gt,
    BinOp::Ge,
];

fn expect_8bit(m: &mut Machine, a: i32, b: i32, expected: Result<i32, u8>, what: &str) {
    let got = run(m, "f", &[int(a.into()), int(b.into())]);
    let expected = expected.map(|v| vec![int(v.into())]).map_err(panics);
    assert_eq!(got, expected, "{what} of {a} and {b}");
}

/// Every operator on every pair of `int8` values and of `uint8` values. A shift amount is always a `uint8`.
#[test]
fn every_operator_on_every_8bit_pair() {
    let pairs = parallel(2 * INTEGER_OPS.len(), |i| {
        let (op, signed) = (INTEGER_OPS[i / 2], i % 2 == 1);
        let ty = if signed { Ty::Int(8) } else { Ty::Uint(8) };
        let range = |signed: bool| if signed { -128..=127 } else { 0..=255 };
        let shift = matches!(op, BinOp::Shl | BinOp::Shr);
        let compares = matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
        let rhs = if shift { Ty::Uint(8) } else { ty.clone() };
        let result = if compares { Ty::Bool } else { ty.clone() };
        let value = ExprKind::Binary(op, operand(0, &ty), operand(1, &rhs));
        let p = one_function(ty, rhs, result, value);
        let mut m = machine(&p);
        let mut pairs = 0;
        for a in range(signed) {
            for b in range(signed && !shift) {
                expect_8bit(&mut m, a, b, model(op, a, b, signed), &format!("{op:?} signed={signed}"));
                pairs += 1;
            }
        }
        pairs
    });
    assert_eq!(pairs, [65_536; 2 * INTEGER_OPS.len()]);
}

#[test]
fn every_unary_operator_on_every_8bit_value() {
    for (op, signed) in [
        (UnOp::Neg, true),
        (UnOp::NegWrapping, true),
        (UnOp::NegWrapping, false),
        (UnOp::BitNot, true),
        (UnOp::BitNot, false),
    ] {
        let ty = if signed { Ty::Int(8) } else { Ty::Uint(8) };
        let p = one_function(ty.clone(), ty.clone(), ty.clone(), ExprKind::Unary(op, operand(0, &ty)));
        let mut m = machine(&p);
        for a in if signed { -128..=127 } else { 0..=255 } {
            let expected = match op {
                UnOp::Neg if a == -128 => Err(OVERFLOW),
                UnOp::Neg | UnOp::NegWrapping => Ok(wrap(-a, signed)),
                _ => Ok(wrap(!a, signed)),
            };
            expect_8bit(&mut m, a, 0, expected, &format!("{op:?} signed={signed}"));
        }
    }
}
