//! Contracts that call and create each other on the host. Expected bytes are laid out by hand from the ABI
//! specification, and addresses come from published vectors or the rules of EIP-1014 and RLP.

use std::sync::{Arc, Mutex};

use num_bigint::BigUint;

use barchan::address::Address;
use barchan::codegen::abi::keccak256;
use barchan::lang::interp::{
    Bytecode, Halt, Host, Machine, Outcome, Receipt, RunError, World, create_address, create2_address,
};
use barchan::lang::ir::{CallKind, Program};

use super::lang_common::{check_files, panic_data as panics, program};
use super::{ALICE, BOB, THIS, int, left, n, precompiles, who, word};

const PEER: Address = Address([0xdd; 20]);
const NOBODY: Address = Address([0xee; 20]);

/// One argument or result.
enum Arg {
    W(BigUint),
    B(Vec<u8>),
}
use Arg::{B, W};

/// The strict ABI encoding, written apart from the interpreter's.
fn abi(args: &[Arg]) -> Vec<u8> {
    let mut out = vec![];
    let mut at = 32 * args.len();
    for arg in args {
        out.extend(word(&match arg {
            W(v) => v.clone(),
            B(bytes) => {
                let here = at;
                at += 32 + bytes.len().div_ceil(32) * 32;
                here.into()
            }
        }));
    }
    for arg in args {
        if let B(bytes) = arg {
            out.extend(word(&bytes.len().into()));
            out.extend(bytes);
            out.extend(vec![0; bytes.len().div_ceil(32) * 32 - bytes.len()]);
        }
    }
    out
}

fn call(signature: &str, args: &[Arg]) -> Vec<u8> {
    [&keccak256(signature.as_bytes())[..4], &abi(args)].concat()
}

fn text(s: &str) -> Arg {
    B(s.as_bytes().to_vec())
}

fn reason(s: &str) -> Vec<u8> {
    [&[0x08, 0xc3, 0x79, 0xa0], &abi(&[text(s)])[..]].concat()
}

/// A world with `p` at `THIS`. Alice and the contract have 100 wei each.
fn world(p: &Program) -> World<'_> {
    let mut w = World::new();
    w.install(THIS, p, None).unwrap();
    w.set_balance(ALICE, 100u8);
    w.set_balance(THIS, 100u8);
    w
}

fn pay(w: &mut World, value: u128, data: &[u8]) -> Receipt {
    w.transact(ALICE, THIS, &n(value), data).unwrap()
}

fn send(w: &mut World, data: &[u8]) -> Receipt {
    pay(w, 0, data)
}

/// The result of a call that must succeed.
fn ok(w: &mut World, signature: &str, args: &[Arg]) -> Vec<u8> {
    send(w, &call(signature, args)).result.unwrap_or_else(|data| panic!("{signature} gave 0x{}", hex::encode(data)))
}

fn slot(w: &World, address: Address, slot: u128) -> BigUint {
    BigUint::from_bytes_be(&w.storage(address).get(&word(&n(slot))).copied().unwrap_or_default())
}

/// A peer that answers every call with `reply`.
fn answers(w: &mut World, reply: Result<Vec<u8>, Vec<u8>>) {
    w.install_native(PEER, &[0xfe], move |_: &mut Host| reply.clone().map_err(Halt::revert));
}

fn bytecode(p: &Program) -> Option<Bytecode> {
    // Any distinct bytes will do: only their hash and length matter.
    Some(Bytecode {
        creation: format!("creates {}", p.name).into(),
        runtime: format!("runs {}", p.name).into(),
        immutables: Default::default(),
    })
}

#[test]
fn a_call_ends_by_what_the_callee_has_and_replies() {
    let p = program(
        "interface IPeer { fn ask() external -> bool; fn look() external view -> bool; fn act() external; fn two() external -> (uint8, bytes); }
         contract T {
             storage n: uint256;
             fn ask(p: IPeer) external -> bool { return p.ask(); }
             fn look(p: IPeer) external view -> bool { return p.look(); }
             fn act(p: IPeer) external { p.act(); }
             fn two(p: IPeer) external -> (uint8, bytes) { return p.two(); }
             fn try_ask(p: IPeer) external -> uint8 { try p.ask() -> (b) { return b ? 1 : 0; } catch { return 9; } }
             fn try_drop(p: IPeer) external -> uint8 { try p.ask() { return 1; } catch { return 9; } }
             fn try_act(p: IPeer) external -> uint8 { try p.act() { return 1; } catch { return 9; } }
             fn low(p: address) external -> (bool, bytes) { return p.call(hex); }
             const hex: uint8 = 0;
         }"
        .replace("p.call(hex)", "p.call(\"hi\")")
        .replace("const hex: uint8 = 0;", "")
        .as_str(),
    );
    let yes = abi(&[W(n(1))]);
    let long = [yes.clone(), vec![7; 5]].concat();
    let dirty = abi(&[W(n(2))]);
    let raw = vec![1, 2, 3];
    let count = |k: u128| Ok(abi(&[W(n(k))]));
    let low = |success: u128, data: &[u8]| Ok(abi(&[W(n(success)), B(data.to_vec())]));
    let empty = Err(vec![]);
    // The callee, then what `ask`, `act`, `try_ask`, `try_drop`, `try_act` and `low` give.
    type Row = (&'static str, Option<Result<Vec<u8>, Vec<u8>>>, [Result<Vec<u8>, Vec<u8>>; 6]);
    let rows: Vec<Row> = vec![
        ("no code", None, [empty.clone(), empty.clone(), empty.clone(), empty.clone(), empty.clone(), low(1, &[])]),
        (
            "an empty reply",
            Some(Ok(vec![])),
            [empty.clone(), Ok(vec![]), empty.clone(), empty.clone(), count(1), low(1, &[])],
        ),
        ("a reply", Some(Ok(yes.clone())), [Ok(yes.clone()), Ok(vec![]), count(1), count(1), count(1), low(1, &yes)]),
        (
            "a long reply",
            Some(Ok(long.clone())),
            [Ok(yes.clone()), Ok(vec![]), count(1), count(1), count(1), low(1, &long)],
        ),
        (
            "one byte short",
            Some(Ok(yes[..31].to_vec())),
            [empty.clone(), Ok(vec![]), empty.clone(), empty.clone(), count(1), low(1, &yes[..31])],
        ),
        (
            "no bool",
            Some(Ok(dirty.clone())),
            [empty.clone(), Ok(vec![]), empty.clone(), empty.clone(), count(1), low(1, &dirty)],
        ),
        (
            "a revert",
            Some(Err(raw.clone())),
            [Err(raw.clone()), Err(raw.clone()), count(9), count(9), count(9), low(0, &raw)],
        ),
        (
            "an empty revert",
            Some(Err(vec![])),
            [empty.clone(), empty.clone(), count(9), count(9), count(9), low(0, &[])],
        ),
    ];
    for (what, reply, expected) in rows {
        let mut w = world(&p);
        if let Some(reply) = reply {
            answers(&mut w, reply);
        }
        let names = ["ask", "act", "try_ask", "try_drop", "try_act", "low"];
        for (name, expected) in names.into_iter().zip(expected) {
            let got = send(&mut w, &call(&format!("{name}(address)"), &[W(who(PEER))])).result;
            assert_eq!(got, expected, "`{name}` with {what}");
        }
        let looked = send(&mut w, &call("look(address)", &[W(who(PEER))])).result;
        let asked = send(&mut w, &call("ask(address)", &[W(who(PEER))])).result;
        assert_eq!(looked, asked, "a static call decodes alike");
    }
    let mut w = world(&p);
    // The tail may lie anywhere, here behind a gap, with no padding.
    let reply = [&word(&n(5))[..], &word(&n(96)), &[0xff; 32], &word(&n(2)), b"ok"].concat();
    answers(&mut w, Ok(reply.clone()));
    assert_eq!(ok(&mut w, "two(address)", &[W(who(PEER))]), abi(&[W(n(5)), text("ok")]));
    answers(&mut w, Ok(reply[..reply.len() - 1].to_vec()));
    assert_eq!(send(&mut w, &call("two(address)", &[W(who(PEER))])).result, Err(vec![]));
}

/// The peer sees the calldata, value, caller and origin of its own call.
#[test]
fn a_message_carries_its_context() {
    let p = program(
        "interface IPeer { fn take(a: uint8, b: bytes) external payable -> address; }
         contract T {
             fn go(p: IPeer) external payable -> address { return p.take{value: msg.value + 1}(7, \"xyz\"); }
             fn seen() external payable -> (address, address, address, uint256, bytes4, bytes, uint256) {
                 return (caller, tx.origin, this, msg.value, msg.sig, msg.data, this.balance);
             }
         }",
    );
    let mut w = world(&p);
    w.install_native(PEER, &[0xfe], |host: &mut Host| {
        assert_eq!((host.caller(), host.origin(), host.this()), (THIS, ALICE, PEER));
        assert_eq!((host.value(), host.balance(PEER), host.balance(THIS)), (&n(4), n(4), n(99)));
        assert_eq!(host.data(), call("take(uint8,bytes)", &[W(n(7)), text("xyz")]));
        // The contract's view when somebody else calls it in the same transaction.
        let (success, seen) = host.call(CallKind::Call, THIS, 2u8, &call("seen()", &[]))?;
        assert!(success);
        let expected = [
            W(who(PEER)),
            W(who(ALICE)),
            W(who(THIS)),
            W(n(2)),
            W(BigUint::from_bytes_be(&call("seen()", &[])) << 224),
            B(call("seen()", &[])),
            W(n(101)),
        ];
        assert_eq!(seen, abi(&expected));
        Ok(word(&who(BOB)).to_vec())
    });
    let done = pay(&mut w, 3, &call("go(address)", &[W(who(PEER))]));
    assert_eq!(done.result, Ok(word(&who(BOB)).to_vec()));
    assert_eq!((w.balance(ALICE), w.balance(THIS), w.balance(PEER)), (n(97), n(101), n(2)));
    assert_eq!(w.nonce(ALICE), 1);
}

const LEDGER: &str = "interface ISink { fn hit(k: uint256) external payable; }
    contract T {
        storage n: uint256;
        event Own(k: uint256);
        fn caught(p: ISink) external {
            n = 1; emit Own(1);
            try p.hit{value: 5}(1) { n += 10; } catch { n += 20; }
            emit Own(n);
        }
        fn uncaught(p: ISink) external { n = 1; emit Own(1); p.hit{value: 5}(1); n = 2; }
        fn undone(p: ISink) external { n = 1; p.hit{value: 5}(0); revert(\"late\"); }
        fn low(p: address) external -> bool {
            n = 3;
            let (sent, _) = p.call{value: 5}(\"\");
            return sent;
        }
        fn read() external view -> uint256 { return n; }
    }";

/// Stores, logs, sends one wei on to Bob, and fails if its argument is not zero.
fn sink(host: &mut Host) -> Result<Vec<u8>, Halt> {
    host.store([0; 32], word(&n(77)))?;
    host.log(vec![[9; 32]], vec![1])?;
    assert_eq!(host.call(CallKind::Call, BOB, 1u8, &[])?, (true, vec![]));
    if host.data().last() == Some(&1) { Err(Halt::revert([4, 2])) } else { Ok(vec![]) }
}

#[test]
fn a_failure_undoes_exactly_the_failed_call() {
    let p = program(LEDGER);
    let peer = [W(who(PEER))];
    let fresh = || {
        let mut w = world(&p);
        w.install_native(PEER, &[0xfe], sink);
        w
    };
    let balances = |w: &World| [THIS, PEER, BOB].map(|a| w.balance(a));

    let mut w = fresh();
    let done = send(&mut w, &call("caught(address)", &peer));
    assert_eq!(done.result, Ok(vec![]));
    // The caller's own effects stay, and the callee's store, log and transfers go.
    assert_eq!(
        done.logs.iter().map(|l| (l.address, l.log.data.clone())).collect::<Vec<_>>(),
        [(THIS, word(&n(1)).to_vec()), (THIS, word(&n(21)).to_vec())]
    );
    assert!(done.writes.iter().all(|write| write.address == THIS));
    assert_eq!((slot(&w, THIS, 0), slot(&w, PEER, 0), balances(&w)), (n(21), n(0), [n(100), n(0), n(0)]));

    let mut w = fresh();
    let done = send(&mut w, &call("uncaught(address)", &peer));
    assert_eq!((done.result, done.logs, done.writes), (Err(vec![4, 2]), vec![], vec![]));
    assert_eq!((slot(&w, THIS, 0), slot(&w, PEER, 0), balances(&w)), (n(0), n(0), [n(100), n(0), n(0)]));
    assert_eq!(w.nonce(ALICE), 1, "a failed transaction counts");

    // The callee succeeds and the caller fails later.
    let done = send(&mut w, &call("undone(address)", &peer));
    assert_eq!((done.result, done.logs), (Err(reason("late")), vec![]));
    assert_eq!((slot(&w, THIS, 0), slot(&w, PEER, 0), balances(&w)), (n(0), n(0), [n(100), n(0), n(0)]));

    assert_eq!(ok(&mut w, "low(address)", &peer), word(&n(1)));
    assert_eq!((slot(&w, PEER, 0), balances(&w)), (n(77), [n(95), n(4), n(1)]));
}

/// A callback reads what the caller wrote before the call, and its own writes are there when the call returns.
#[test]
fn a_callback_sees_earlier_writes_at_once() {
    let p = program(
        "interface IHook { fn hook() external; }
         contract T {
             storage n: uint256;
             fn go(p: IHook) external -> (uint256, uint256) {
                 n = 5;
                 let before = n;
                 p.hook();
                 return (before, n);
             }
             fn add(k: uint256) external -> uint256 { n += k; return n; }
             fn fail() external { n = 1000; revert(); }
         }",
    );
    let mut w = world(&p);
    let seen = Arc::new(Mutex::new(vec![]));
    let log = seen.clone();
    w.install_native(PEER, &[0xfe], move |host: &mut Host| {
        for data in [call("add(uint256)", &[W(n(3))]), call("fail()", &[]), call("add(uint256)", &[W(n(4))])] {
            log.lock().unwrap().push(host.call(CallKind::Call, THIS, 0u8, &data)?);
        }
        Ok(vec![])
    });
    assert_eq!(ok(&mut w, "go(address)", &[W(who(PEER))]), abi(&[W(n(5)), W(n(12))]));
    let one = |k: u128| (true, word(&n(k)).to_vec());
    assert_eq!(*seen.lock().unwrap(), [one(8), (false, vec![]), one(12)]);
    assert_eq!(slot(&w, THIS, 0), n(12));
}

#[test]
fn a_static_call_refuses_every_effect() {
    let child = "contract Child layout whole { }";
    let root = "import { Child } from \"child.barchan\";
        contract T {
            storage n: uint256;
            event E();
            receive() external payable { }
            fn read() external view -> uint256 { return n; }
            fn write() external { n = 1; }
            fn same() external { n = n; }
            fn log() external { emit E(); }
            fn make() external { new Child(); }
            fn send() external -> bool { let (sent, _) = this.call{value: 1}(\"\"); return sent; }
            fn nothing() external -> bool { let (sent, _) = this.call{value: 0}(\"\"); return sent; }
            fn deep() external -> bool { let (done, _) = this.call(abi.encodeCall(this.write)); return done; }
            fn probe(data: bytes) external view -> (bool, bytes) { return this.staticcall(data); }
            fn loud(data: bytes) external -> (bool, bytes) { return this.call(data); }
        }";
    let p = check_files(&[("contract.barchan", root), ("child.barchan", child)]).unwrap();
    let mut w = world(&p);
    let yes = word(&n(1)).to_vec();
    let no = word(&n(0)).to_vec();
    // Whether the call succeeds, and its data.
    type End<'a> = (u128, &'a [u8]);
    let rows: [(&str, End, End); 8] = [
        ("read()", (1, &no), (1, &no)),
        ("write()", (0, &[]), (1, &[])),
        ("same()", (0, &[]), (1, &[])),
        ("log()", (0, &[]), (1, &[])),
        ("make()", (0, &[]), (1, &[])),
        ("send()", (0, &[]), (1, &yes)),
        ("nothing()", (1, &yes), (1, &yes)),
        // The restriction reaches through a plain call, whose own failure the caller sees.
        ("deep()", (1, &no), (1, &yes)),
    ];
    for (name, frozen, free) in rows {
        let data = || [B(call(name, &[]))];
        let expect = |(success, data): End| abi(&[W(n(success)), B(data.to_vec())]);
        let before = w.storage(THIS).clone();
        let probed = send(&mut w, &call("probe(bytes)", &data()));
        assert_eq!(probed.result, Ok(expect(frozen)), "static {name}");
        assert!(probed.logs.is_empty() && probed.writes.is_empty() && *w.storage(THIS) == before, "static {name}");
        let mut other = w.clone();
        assert_eq!(ok(&mut other, "loud(bytes)", &data()), expect(free), "plain {name}");
    }
    assert_eq!(w.nonce(THIS), 1, "no creation counts");
}

#[test]
fn the_first_clause_that_fits_takes_the_failure() {
    let p = program(
        "interface IPeer { fn hit() external; }
         contract T {
             fn all(p: IPeer) external -> (uint8, bytes) {
                 try p.hit() { return (0, \"\"); }
                 catch Error(why) { return (1, bytes(why)); }
                 catch Panic(code) { return (2, abi.encode(code)); }
                 catch (data) { return (3, data); }
             }
             fn some(p: IPeer) external -> uint8 {
                 try p.hit() { return 0; } catch Error(_) { return 1; } catch Panic(_) { return 2; }
             }
             fn inner(p: IPeer) external -> uint8 {
                 try p.hit() { revert(\"in the body\"); } catch { return 9; }
             }
         }",
    );
    let error = |args: &[u8]| [&[0x08, 0xc3, 0x79, 0xa0], args].concat();
    let caught = |clause: u128, data: &[u8]| Ok(abi(&[W(n(clause)), B(data.to_vec())]));
    let short_panic = panics(1)[..35].to_vec();
    let long_panic = [panics(0x11), vec![1]].concat();
    let big_panic = [&[0x4e, 0x48, 0x7b, 0x71], &[0xff; 32][..]].concat();
    let cut = reason("abc")[..4 + 64 + 2].to_vec();
    let loose = error(&[&word(&n(32))[..], &word(&n(3)), b"abc"].concat());
    let far = error(&[&word(&(n(1) << 64))[..], &word(&n(0))].concat());
    let itself = error(&[&word(&n(0))[..], &word(&n(5))].concat());
    let tiny = error(&word(&n(0)));
    let rows: Vec<(&str, Vec<u8>, u128, Vec<u8>)> = vec![
        ("a reason", reason("no"), 1, b"no".to_vec()),
        ("an empty reason", reason(""), 1, vec![]),
        ("a reason without padding", loose, 1, b"abc".to_vec()),
        ("a reason whose length is its own offset", itself, 1, vec![]),
        ("a cut reason", cut.clone(), 3, cut),
        ("a reason far away", far.clone(), 3, far),
        ("a reason without room for a length", tiny.clone(), 3, tiny),
        ("only the selector", error(&[]), 3, error(&[])),
        ("a panic", panics(0x11), 2, word(&n(0x11)).to_vec()),
        ("a panic with more data", long_panic, 2, word(&n(0x11)).to_vec()),
        ("a panic with any code", big_panic, 2, vec![0xff; 32]),
        ("a cut panic", short_panic.clone(), 3, short_panic),
        ("a custom error", vec![1, 2, 3, 4, 5], 3, vec![1, 2, 3, 4, 5]),
        ("nothing", vec![], 3, vec![]),
    ];
    let peer = [W(who(PEER))];
    for (what, data, clause, bound) in rows {
        let mut w = world(&p);
        answers(&mut w, Err(data.clone()));
        assert_eq!(send(&mut w, &call("all(address)", &peer)).result, caught(clause, &bound), "{what}");
        let expected = if clause == 3 { Err(data) } else { Ok(word(&n(clause)).to_vec()) };
        assert_eq!(send(&mut w, &call("some(address)", &peer)).result, expected, "{what}, with no clause for the rest");
    }
    let mut w = world(&p);
    answers(&mut w, Ok(vec![]));
    let inner = send(&mut w, &call("inner(address)", &peer)).result;
    assert_eq!(inner, Err(reason("in the body")), "a clause takes no failure of the body");
}

/// A transfer that the caller cannot pay fails like the callee, and costs nothing.
#[test]
fn a_call_beyond_the_balance_fails() {
    let p = program(
        "interface IPeer { fn hit() external payable -> uint8; }
         contract T {
             fn typed(p: IPeer) external { p.hit{value: 101}(); }
             fn caught(p: IPeer) external -> uint8 { try p.hit{value: 101}() { return 0; } catch (data) { return data.length == 0 ? 1 : 2; } }
             fn low(p: address, v: uint256) external -> (bool, bytes) { return p.call{value: v}(\"\"); }
             fn own(v: uint256) external -> bool { let (sent, _) = this.call{value: v}(\"\"); return sent; }
             receive() external payable { }
         }",
    );
    let mut w = world(&p);
    w.install_native(PEER, &[0xfe], |_: &mut Host| Ok(word(&n(1)).to_vec()));
    let peer = || W(who(PEER));
    assert_eq!(send(&mut w, &call("typed(address)", &[peer()])).result, Err(vec![]));
    assert_eq!(ok(&mut w, "caught(address)", &[peer()]), word(&n(1)));
    let low = |v| [peer(), W(n(v))];
    assert_eq!(ok(&mut w, "low(address,uint256)", &low(101)), abi(&[W(n(0)), B(vec![])]));
    assert_eq!(ok(&mut w, "own(uint256)", &[W(n(101))]), word(&n(0)));
    assert_eq!(ok(&mut w, "own(uint256)", &[W(n(100))]), word(&n(1)), "a transfer to itself");
    assert_eq!(w.balance(THIS), n(100));
    assert_eq!(ok(&mut w, "low(address,uint256)", &low(100)), abi(&[W(n(1)), B(word(&n(1)).to_vec())]));
    assert_eq!((w.balance(THIS), w.balance(PEER)), (n(0), n(100)));
    // The sender itself: no block can hold such a transaction.
    assert_eq!(w.transact(ALICE, THIS, &n(101), &[]), Err(RunError::Funds { from: ALICE }));
    assert_eq!(w.nonce(ALICE), 6);
}

#[test]
fn delegated_code_runs_on_the_callers_account() {
    let proxy = program(
        "contract Proxy {
             storage n: uint256;
             storage to: address at 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc;
             constructor(first: address) { to = first; }
             fallback(input: bytes) external payable -> bytes {
                 let (done, out) = to.delegatecall(input);
                 if !done { revert(out); }
                 return out;
             }
         }",
    );
    let logic = program(
        "contract Logic {
             storage n: uint256;
             event Added(who: address, n: uint256);
             error TooMuch(n: uint256);
             fn add(k: uint256) external payable -> (address, address, uint256, uint256) {
                 n += k; emit Added(caller, n);
                 if n > 50 { revert TooMuch(n); }
                 return (this, caller, msg.value, this.balance);
             }
             fn free() external { n = 0; }
         }",
    );
    let mut w = World::new();
    w.set_balance(ALICE, 100u8);
    w.install(PEER, &logic, None).unwrap();
    let made = w.create(ALICE, &proxy, None, &n(0), &abi(&[W(who(PEER))])).unwrap();
    let at = made.created.unwrap();
    assert_eq!(at, create_address(ALICE, 0));
    let add = |k| call("add(uint256)", &[W(n(k))]);
    let done = w.transact(ALICE, at, &n(7), &add(40)).unwrap();
    assert_eq!(done.result, Ok(abi(&[W(who(at)), W(who(ALICE)), W(n(7)), W(n(7))])));
    assert_eq!((done.logs.len(), done.logs[0].address), (1, at));
    assert_eq!(done.logs[0].log.data, abi(&[W(who(ALICE)), W(n(40))]));
    assert!(done.writes.iter().all(|write| write.address == at));
    assert_eq!((slot(&w, at, 0), slot(&w, PEER, 0)), (n(40), n(0)));
    let failed = w.transact(ALICE, at, &n(7), &add(11)).unwrap();
    assert_eq!(failed.result, Err(call("TooMuch(uint256)", &[W(n(51))])));
    assert_eq!((slot(&w, at, 0), w.balance(at), w.balance(PEER)), (n(40), n(7), n(0)));
    // The value check of the logic's function applies to the value it is shown.
    assert_eq!(w.transact(ALICE, at, &n(1), &call("free()", &[])).unwrap().result, Err(vec![]));
    assert_eq!(w.transact(ALICE, at, &n(0), &call("free()", &[])).unwrap().result, Ok(vec![]));
    assert_eq!(slot(&w, at, 0), n(0));
}

/// The addresses of the EIP-1014 table, and the first contracts of a well-known example of the RLP rule.
#[test]
fn created_addresses_match_published_vectors() {
    let address = |digits: &str| Address::parse(&format!("0x{}", digits.to_lowercase())).unwrap();
    let creator = address("6ac7ea33f8831ea9dcc53393aaa88b25a785dbf0");
    for (nonce, made) in [
        (0, "cd234a471b72ba2f1ccf0a70fcaba648a5eecd8d"),
        (1, "343c43a37d37dff08ae8c4a11544c718abb4fcf8"),
        (2, "f778b86fa74e846c4f0a1fbd1335fe81c00a0c91"),
        (3, "fffd933a0bc612844eaf0c6fe3e5b8e9b6c1d19c"),
    ] {
        assert_eq!(create_address(creator, nonce), address(made), "nonce {nonce}");
    }
    // Above 127 the nonce has a length before it, and the list one more byte.
    for (nonce, digits) in [(127u64, "d6947f"), (128, "d7948180"), (255, "d79481ff"), (256, "d894820100")] {
        let (head, tail) = digits.split_at(4);
        let list = [&hex::decode(head).unwrap()[..], &creator.0, &hex::decode(tail).unwrap()].concat();
        assert_eq!(create_address(creator, nonce).0, keccak256(&list)[12..], "nonce {nonce}");
    }
    let zero = Address::ZERO;
    let beef = address("deadbeef00000000000000000000000000000000");
    let mut salt = [0; 32];
    salt[12..].copy_from_slice(&address("feed000000000000000000000000000000000000").0);
    for (creator, salt, init, made) in [
        (zero, [0; 32], vec![0], "4D1A2e2bB4F88F0250f26Ffff098B0b30B26BF38"),
        (beef, [0; 32], vec![0], "B928f69Bb1D91Cd65274e3c79d8986362984fDA3"),
        (beef, salt, vec![0], "D04116cDd17beBE565EB2422F2497E06cC1C9833"),
        (zero, [0; 32], vec![0xde, 0xad, 0xbe, 0xef], "70f2b2914A2a4b783FaEFb75f459A580616Fcb5e"),
        (zero, [0; 32], vec![], "E33C0C7F7df4809055C3ebA6c09CFe4BaF1BD9e0"),
    ] {
        assert_eq!(create2_address(creator, &salt, &init), address(made));
    }
}

const FACTORY: &str = "import { Child } from \"child.barchan\";
    contract T {
        storage last: address;
        fn plain(k: uint8, note: string) external payable -> address { let c = new Child{value: msg.value}(k, note); last = address(c); return last; }
        fn salted(k: uint8, s: bytes32) external -> address { return address(new Child{salt: s}(k, \"s\")); }
        fn caught(k: uint8) external -> (address, bytes) {
            try new Child(k, \"c\") -> (c) { return (address(c), \"\"); } catch (data) { return (address(0), data); }
        }
        fn poor() external -> bytes { try new Child{value: 101}(1, \"\") { return \"made\"; } catch (data) { return data; } }
        fn code() external pure -> bytes { return Child.creationCode; }
    }";
const CHILD: &str = "contract Child layout whole {
        storage k: uint8;
        storage by: address;
        storage size: uint256;
        storage blank: bool;
        event Born(k: uint8, note: uint256);
        error Bad(k: uint8);
        constructor(first: uint8, note: string) payable {
            k = first; by = caller; size = address(this).code.length;
            blank = msg.data.length == 0 && msg.sig == bytes4(0);
            emit Born(first, note.length);
            if first == 0 { revert Bad(first); }
        }
        fn get() external view -> uint8 { return k; }
    }";

#[test]
fn a_creation_runs_the_constructor_and_installs_the_child() {
    let p = check_files(&[("contract.barchan", FACTORY), ("child.barchan", CHILD)]).unwrap();
    let mut w = world(&p);
    let made = pay(&mut w, 9, &call("plain(uint8,string)", &[W(n(4)), text("hello")]));
    let child = create_address(THIS, 1);
    assert_eq!(made.result, Ok(word(&who(child)).to_vec()));
    assert_eq!((made.logs.len(), made.logs[0].address), (1, child));
    assert_eq!(made.logs[0].log.data, abi(&[W(n(4)), W(n(5))]));
    // The code is absent while the constructor runs, and calldata is empty.
    let stored = [slot(&w, child, 0), slot(&w, child, 1), slot(&w, child, 2), slot(&w, child, 3)];
    assert_eq!(stored, [n(4), who(THIS), n(0), n(1)]);
    assert_eq!((w.balance(child), w.balance(THIS), w.nonce(child), w.nonce(THIS)), (n(9), n(100), 1, 2));
    assert_eq!(w.transact(BOB, child, &n(0), &call("get()", &[])).unwrap().result, Ok(word(&n(4)).to_vec()));

    // An uncaught failure undoes the nonce too, and a caught one does not.
    let bad = call("Bad(uint8)", &[W(n(0))]);
    let failed = send(&mut w, &call("plain(uint8,string)", &[W(n(0)), text("")]));
    assert_eq!((failed.result, failed.logs, w.nonce(THIS)), (Err(bad.clone()), vec![], 2));
    let caught = send(&mut w, &call("caught(uint8)", &[W(n(0))]));
    assert_eq!(caught.result, Ok(abi(&[W(n(0)), B(bad)])));
    assert!(caught.logs.is_empty() && caught.writes.is_empty());
    let lost = create_address(THIS, 2);
    assert_eq!((w.nonce(THIS), w.has_code(lost), w.nonce(lost), w.storage(lost).len()), (3, false, 0, 0));
    let next = ok(&mut w, "caught(uint8)", &[W(n(1))]);
    assert_eq!(next, abi(&[W(who(create_address(THIS, 3))), B(vec![])]));

    // Too little wei fails before the nonce moves.
    assert_eq!(ok(&mut w, "poor()", &[]), abi(&[B(vec![])]));
    assert_eq!(w.nonce(THIS), 4);

    // The address of a CREATE2 depends on bytes that only a compiler has.
    let salt = left("5a17");
    let salted = |k| call("salted(uint8,bytes32)", &[W(n(k)), W(salt.clone())]);
    assert_eq!(w.transact(ALICE, THIS, &n(0), &salted(1)), Err(RunError::NoBytecode("Child".to_owned())));
    assert_eq!(w.nonce(THIS), 4, "a run error changes nothing");
    w.set_bytecode(bytecode);
    let init = |k| [b"creates Child", &abi(&[W(n(k)), text("s")])[..]].concat();
    let at = |k| create2_address(THIS, &word(&salt), &init(k));
    assert_eq!(send(&mut w, &salted(1)).result, Ok(word(&who(at(1))).to_vec()));
    assert_eq!(send(&mut w, &salted(1)).result, Err(vec![]), "the address is taken");
    assert_eq!(send(&mut w, &salted(2)).result, Ok(word(&who(at(2))).to_vec()));
    assert_ne!(at(1), at(2));
    assert_eq!(ok(&mut w, "code()", &[]), abi(&[text("creates Child")]));
}

/// An address is taken by code, by a nonce or by storage (EIP-684 and EIP-7610), but not by wei that someone sent there.
#[test]
fn a_creation_needs_an_unused_address() {
    let p = check_files(&[("contract.barchan", FACTORY), ("child.barchan", CHILD)]).unwrap();
    let at = create_address(THIS, 1);
    let caught = call("caught(uint8)", &[W(n(1))]);
    let failed = abi(&[W(n(0)), B(vec![])]);
    let made = abi(&[W(who(at)), B(vec![])]);
    type Prepare = fn(&mut World, Address);
    let rows: [(&str, Prepare, &[u8]); 4] = [
        ("a nonce", |w, at| w.set_nonce(at, 1), &failed),
        ("storage", |w, at| w.set_storage(at, [9; 32], [1; 32]), &failed),
        ("code", |w, at| w.install_native(at, &[0xfe], |_: &mut Host| Ok(vec![])), &failed),
        ("wei", |w, at| w.set_balance(at, 3u8), &made),
    ];
    for (what, prepare, expected) in rows {
        let mut w = world(&p);
        prepare(&mut w, at);
        assert_eq!(send(&mut w, &caught).result.as_deref(), Ok(expected), "{what}");
        assert_eq!(w.nonce(THIS), 2, "{what}: the attempt counts");
    }
}

/// A creation by the transaction itself, and the constructor of a `Machine`.
#[test]
fn a_wallet_creates_with_encoded_arguments() {
    let p = program(
        "contract T {
             storage n: uint256; storage paid: uint256;
             constructor(note: string, k: uint8) payable { n = note.length + k; paid = msg.value; }
         }",
    );
    let free = program("contract Free { storage n: uint256; constructor() { n = 1; } }");
    let bare = program("contract Bare { }");
    let mut w = World::new();
    w.set_balance(ALICE, 10u8);
    let args = abi(&[text("four"), W(n(3))]);
    let made = w.create(ALICE, &p, None, &n(6), &args).unwrap();
    let at = made.created.unwrap();
    assert_eq!((slot(&w, at, 0), slot(&w, at, 1), w.balance(at)), (n(7), n(6), n(6)));
    for (what, args) in [("short", &args[..95]), ("cut", &args[..64]), ("none", &[])] {
        let failed = w.create(ALICE, &p, None, &n(0), args).unwrap();
        assert_eq!((failed.result, failed.created), (Err(vec![]), None), "{what}");
    }
    for p in [&free, &bare] {
        let refused = w.create(ALICE, p, None, &n(1), &[]).unwrap();
        assert_eq!((refused.result, refused.created), (Err(vec![]), None), "{} takes no value", p.name);
        let at = w.create(ALICE, p, None, &n(0), &[]).unwrap().created.unwrap();
        assert!(w.has_code(at));
    }
    assert_eq!((w.nonce(ALICE), w.balance(ALICE)), (8, n(4)));
    let mut m = Machine::new(&p, None, THIS).unwrap();
    let words: Vec<BigUint> = args.chunks(32).map(BigUint::from_bytes_be).collect();
    assert!(matches!(m.construct(BOB, &words), Ok(Outcome::Returned { .. })));
    assert_eq!(m.storage()[&[0; 32]], word(&n(7)));
}

#[test]
fn calldata_finds_its_entry_point() {
    let both = "contract T {
        event In(which: uint8, v: uint256);
        fn free(k: uint8) external { emit In(1, k); }
        fn paid() external payable { emit In(2, msg.value); }
        receive() external payable { emit In(3, msg.value); }
        fallback() external { emit In(4, msg.data.length); }
    }";
    let echo = "contract T {
        event In(which: uint8, v: uint256);
        fn free(k: uint8) external { emit In(1, k); }
        fn paid() external payable { emit In(2, msg.value); }
        fallback(input: bytes) external payable -> bytes { emit In(5, msg.value); return input; }
    }";
    let neither = "contract T {
        event In(which: uint8, v: uint256);
        fn free(k: uint8) external { emit In(1, k); }
        fn paid() external payable { emit In(2, msg.value); }
    }";
    let free = call("free(uint8)", &[W(n(8))]);
    let dirty = call("free(uint8)", &[W(n(256))]);
    let paid = call("paid()", &[]);
    let odd = hex::decode("deadbeef01").unwrap();
    // The calldata and value, then the log and output for each contract. `None` is an empty revert.
    type End = Option<(u8, u128, Vec<u8>)>;
    let rows: Vec<(&str, Vec<u8>, u128, [End; 3])> = vec![
        ("known", free.clone(), 0, [Some((1, 8, vec![])), Some((1, 8, vec![])), Some((1, 8, vec![]))]),
        ("known, with value", free, 1, [None, None, None]),
        ("malformed", dirty, 0, [None, None, None]),
        ("payable", paid.clone(), 6, [Some((2, 6, vec![])), Some((2, 6, vec![])), Some((2, 6, vec![]))]),
        ("empty", vec![], 5, [Some((3, 5, vec![])), Some((5, 5, vec![])), None]),
        ("unknown", odd.clone(), 0, [Some((4, 5, vec![])), Some((5, 0, odd.clone())), None]),
        ("unknown, with value", odd.clone(), 2, [None, Some((5, 2, odd)), None]),
        ("short", paid[..3].to_vec(), 0, [Some((4, 3, vec![])), Some((5, 0, paid[..3].to_vec())), None]),
    ];
    for (i, source) in [both, echo, neither].into_iter().enumerate() {
        let p = program(source);
        for (what, data, value, ends) in &rows {
            let mut w = world(&p);
            let done = pay(&mut w, *value, data);
            let what = format!("contract {i}, {what}");
            match &ends[i] {
                Some((which, v, output)) => {
                    assert_eq!(done.result.as_ref(), Ok(output), "{what}");
                    assert_eq!(done.logs[0].log.data, abi(&[W(n((*which).into())), W(n(*v))]), "{what}");
                    assert_eq!(w.balance(THIS), n(100 + value), "{what}");
                }
                None => assert_eq!((done.result, w.balance(THIS)), (Err(vec![]), n(100)), "{what}"),
            }
        }
    }
}

#[test]
fn dynamic_arguments_are_checked_as_solidity_does() {
    let p = program(
        "contract T {
             fn f(a: bytes, k: uint8, s: string) external pure -> (string, uint256, bytes) { return (s, a.length + k, a); }
             fn d(b: bytes) external pure -> (bytes, bool) { return abi.decode(b, bytes, bool); }
         }",
    );
    let mut w = world(&p);
    let signature = "f(bytes,uint8,string)";
    let long = vec![0xab; 33];
    let good = call(signature, &[B(long.clone()), W(n(2)), text("hey")]);
    let result = abi(&[text("hey"), W(n(35)), B(long)]);
    assert_eq!(send(&mut w, &good).result, Ok(result.clone()));
    let with = |at: usize, v: BigUint| {
        let mut data = good.clone();
        data[4 + at..4 + at + 32].copy_from_slice(&word(&v));
        data
    };
    let end = good.len() - 4;
    // The heads are at 0, 32 and 64, the tails at 96 and 192, and `hey` is followed by 29 zeros.
    assert_eq!(end, 256);
    let rows = [
        ("no padding", good[..good.len() - 29].to_vec(), true),
        ("a cut string", good[..good.len() - 30].to_vec(), false),
        ("a cut length", good[..4 + 192 + 31].to_vec(), false),
        ("cut heads", good[..4 + 95].to_vec(), false),
        ("dirty padding", [&good[..good.len() - 1], &[1]].concat(), true),
        ("more data", [&good[..], &[1; 40]].concat(), true),
        ("a dirty word", with(32, n(256)), false),
        ("an offset at the end", with(64, end.into()), false),
        ("an offset past the end", with(64, n(1) << 200), false),
        ("the largest offset", with(64, (n(1) << 256) - 1u8), false),
        ("an offset that wraps", with(64, (n(1) << 64) - 32u8), false),
        ("a length past the end", with(192, n(33)), false),
        ("the largest length", with(192, (n(1) << 256) - 1u8), false),
        ("a length that wraps", with(192, (n(1) << 64) - 1u8), false),
    ];
    for (what, data, fits) in rows {
        let expected = if fits { Ok(result.clone()) } else { Err(vec![]) };
        assert_eq!(send(&mut w, &data).result, expected, "{what}");
    }
    // Two heads may share a tail, and an offset may point into the heads.
    assert_eq!(send(&mut w, &with(64, n(96))).result, Ok(abi(&[B(vec![0xab; 33]), W(n(35)), B(vec![0xab; 33])])));
    let inner = call("f(bytes,uint8,string)", &[B(vec![]), W(n(0)), B(vec![])]);
    let mut into_heads = inner.clone();
    into_heads[4 + 64..4 + 96].copy_from_slice(&word(&n(32)));
    assert_eq!(send(&mut w, &into_heads).result, Ok(abi(&[B(vec![]), W(n(0)), B(vec![])])));

    let packed = abi(&[text("in"), W(n(1))]);
    assert_eq!(ok(&mut w, "d(bytes)", &[B(packed.clone())]), packed);
    for (what, data) in
        [("cut", packed[..97].to_vec()), ("empty", vec![]), ("a dirty bool", abi(&[text("in"), W(n(2))]))]
    {
        assert_eq!(send(&mut w, &call("d(bytes)", &[B(data)])).result, Err(vec![]), "{what}");
    }
}

#[test]
fn encodings_and_hashes_give_the_documented_bytes() {
    let p = program(
        "enum Mode { Off, On }
         interface I { fn f(a: uint8, b: bytes) external; }
         contract T {
             fn packed(a: uint16, b: int24, c: bool, d: bytes3, e: address, s: string, m: Mode) external pure -> bytes {
                 return abi.encodePacked(a, b, c, d, e, s, m, I(e));
             }
             fn strict(a: int24, s: string, d: bytes3) external pure -> bytes { return abi.encode(a, s, d, \"\"); }
             fn calls(b: bytes) external pure -> (bytes, bytes) {
                 return (abi.encodeCall(I.f, 7, b), abi.encodeWithSelector(I.f.selector, uint8(7), b));
             }
             fn none() external pure -> (bytes, bytes) { return (abi.encode(), abi.encodePacked()); }
             fn hashes(b: bytes) external pure -> (bytes32, bytes32, bytes20) { return (keccak256(b), sha256(b), ripemd160(b)); }
             fn signer(h: bytes32, v: uint8, r: bytes32, s: bytes32) external pure -> address { return ecrecover(h, v, r, s); }
             fn sizes(b: bytes, s: string) external pure -> (uint256, uint256, uint256) { return (b.length, bytes(s).length, \"four\".length); }
             fn pre(k: uint160, b: bytes) external view -> (bool, bytes) { return address(k).staticcall(b); }
         }",
    );
    let mut w = world(&p);
    let minus_two: BigUint = (n(1) << 256) - 2u8;
    let args = [W(n(0x102)), W(minus_two.clone()), W(n(1)), W(left("aabbcc")), W(who(BOB)), text("hi"), W(n(1))];
    let packed = [&[1, 2, 0xff, 0xff, 0xfe, 1, 0xaa, 0xbb, 0xcc][..], &BOB.0, b"hi", &[1], &BOB.0].concat();
    assert_eq!(ok(&mut w, "packed(uint16,int24,bool,bytes3,address,string,uint8)", &args), abi(&[B(packed)]));
    let strict = [W(minus_two), text("abc"), W(left("aabbcc")), text("")];
    assert_eq!(ok(&mut w, "strict(int24,string,bytes3)", &strict[..3]), abi(&[B(abi(&strict))]));
    let encoded = || B(call("f(uint8,bytes)", &[W(n(7)), text("zz")]));
    assert_eq!(ok(&mut w, "calls(bytes)", &[text("zz")]), abi(&[encoded(), encoded()]));
    assert_eq!(ok(&mut w, "none()", &[]), abi(&[B(vec![]), B(vec![])]));
    assert_eq!(ok(&mut w, "sizes(bytes,string)", &[text("abcde"), text("é")]), abi(&[W(n(5)), W(n(2)), W(n(4))]));

    // Without the test's precompiled contracts there is no answer.
    let hashes = call("hashes(bytes)", &[text("abc")]);
    assert_eq!(w.transact(ALICE, THIS, &n(0), &hashes), Err(RunError::Precompile(3)));
    precompiles::install(&mut w);
    let of_abc = [
        "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45",
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc000000000000000000000000",
    ];
    assert_eq!(send(&mut w, &hashes).result, Ok(hex::decode(of_abc.concat()).unwrap()));
    let signed = [
        "456e9aea5e197a1f1af7a3e85a3212fa4049a3ba34c2289b4c860fc0b0c64ef3",
        "000000000000000000000000000000000000000000000000000000000000001c",
        "9242685bf161793cc25603c231bc2f568eb630ea16aa137d2664ac8038825608",
        "4f8ae3bd7535248d0bd448298cc2e2071e56992d0774dc340c368ae950852ada",
    ];
    let mut args = signed.map(|digits| W(super::hex(digits)));
    let recover = "signer(bytes32,uint8,bytes32,bytes32)";
    let signer = super::hex("7156526fbd7a3c72969b54f64e42c10fbb768c8a");
    assert_eq!(ok(&mut w, recover, &args), word(&signer));
    args[1] = W(n(2));
    assert_eq!(ok(&mut w, recover, &args), word(&n(0)), "an invalid signature gives zero");

    let pre = |k, data: &str| [W(n(k)), text(data)];
    let got = |success: u128, data: &[u8]| abi(&[W(n(success)), B(data.to_vec())]);
    assert_eq!(ok(&mut w, "pre(uint160,bytes)", &pre(4, "same")), got(1, b"same"));
    assert_eq!(ok(&mut w, "pre(uint160,bytes)", &pre(2, "abc")), got(1, &hex::decode(of_abc[1]).unwrap()));
    let modexp = call("pre(uint160,bytes)", &pre(5, ""));
    assert_eq!(w.transact(ALICE, THIS, &n(0), &modexp), Err(RunError::Precompile(5)));
}

#[test]
fn a_failure_carries_its_data() {
    let p = program(
        "error Bad(code: uint256, why: string);
         contract T {
             storage n: uint256;
             event Asked();
             error Plain();
             fn note() internal -> string { emit Asked(); return \"asked\"; }
             fn go(k: uint8, raw: bytes) external {
                 if k == 1 { revert Bad(7, \"seven\"); }
                 if k == 2 { revert(\"text\"); }
                 if k == 3 { revert(raw); }
                 if k == 4 { revert Plain(); }
                 require(k != 5, \"five\");
                 require(k != 6, Bad(6, string(raw)));
                 require(k != 7, note());
             }
         }",
    );
    let mut w = world(&p);
    let mut go = |k: u128| send(&mut w, &call("go(uint8,bytes)", &[W(n(k)), text("raw")]));
    let bad = |k, why| Err(call("Bad(uint256,string)", &[W(n(k)), text(why)]));
    assert_eq!(go(1).result, bad(7, "seven"));
    assert_eq!(go(2).result, Err(reason("text")));
    assert_eq!(go(3).result, Err(b"raw".to_vec()));
    assert_eq!(go(4).result, Err(call("Plain()", &[])));
    assert_eq!(go(5).result, Err(reason("five")));
    assert_eq!(go(6).result, bad(6, "raw"));
    assert_eq!(go(7).result, Err(reason("asked")));
    let passed = go(8);
    assert_eq!(passed.result, Ok(vec![]));
    assert!(passed.logs.is_empty(), "what a failure would carry is not evaluated");
}

#[test]
fn the_environment_is_the_callers() {
    let p = program(
        "contract T {
             fn block_() external view -> (uint256, uint256, uint256, uint256, uint256, uint256, uint256, address) {
                 return (block.number, block.timestamp, block.chainid, block.basefee, block.blobbasefee,
                         block.prevrandao, block.gaslimit, block.coinbase);
             }
             fn tx_() external view -> (address, uint256, bytes32, bytes32) { return (tx.origin, tx.gasprice, blobhash(0), blobhash(1)); }
             fn past(k: uint256) external view -> bytes32 { return blockhash(k); }
             fn gas() external view -> uint256 { return gasleft(); }
             fn about(a: address) external view -> (uint256, uint256, bytes32, bytes) { return (a.balance, a.code.length, a.codehash, a.code); }
         }",
    );
    let mut w = world(&p);
    (w.env.number, w.env.timestamp, w.env.chain_id, w.env.base_fee) = (300, 1_700_000_000, 31_337, 7);
    (w.env.blob_base_fee, w.env.prev_randao, w.env.gas_limit) = (3, [0xee; 32], 30_000_000);
    (w.env.coinbase, w.env.gas_price, w.env.blob_hashes) = (BOB, 9, vec![[1; 32]]);
    w.env.block_hashes = [(44, [2; 32]), (299, [3; 32]), (43, [4; 32]), (300, [5; 32])].into();
    let randao = BigUint::from_bytes_be(&[0xee; 32]);
    let block = [n(300), n(1_700_000_000), n(31_337), n(7), n(3), randao, n(30_000_000), who(BOB)];
    assert_eq!(ok(&mut w, "block_()", &[]), abi(&block.map(W)));
    assert_eq!(ok(&mut w, "tx_()", &[]), [word(&who(ALICE)), word(&n(9)), [1; 32], [0; 32]].concat());
    // Only the last 256 blocks have a hash, and the current one has none.
    for (number, hash) in [(44, 2), (299, 3), (43, 0), (300, 0), (301, 0)] {
        assert_eq!(ok(&mut w, "past(uint256)", &[W(n(number))]), [hash; 32], "block {number}");
    }
    assert_eq!(ok(&mut w, "past(uint256)", &[W(n(1) << 64)]), [0; 32]);
    let missing = call("past(uint256)", &[W(n(45))]);
    assert_eq!(w.transact(ALICE, THIS, &n(0), &missing), Err(RunError::BlockHash(45)));
    assert_eq!(w.transact(ALICE, THIS, &n(0), &call("gas()", &[])), Err(RunError::GasLeft));

    let about = |a: Address| call("about(address)", &[W(who(a))]);
    assert_eq!(w.transact(ALICE, THIS, &n(0), &about(THIS)), Err(RunError::NoBytecode("T".to_owned())));
    w.set_bytecode(bytecode);
    answers(&mut w, Ok(vec![]));
    w.set_balance(BOB, 1u8);
    let hash = |bytes: &[u8]| W(BigUint::from_bytes_be(&keccak256(bytes)));
    for (address, expected) in [
        (THIS, [W(n(100)), W(n(6)), hash(b"runs T"), text("runs T")]),
        (PEER, [W(n(0)), W(n(1)), hash(&[0xfe]), B(vec![0xfe])]),
        // An account that was used but has no code hashes nothing, and one that never was has no hash.
        (BOB, [W(n(1)), W(n(0)), hash(&[]), B(vec![])]),
        (NOBODY, [W(n(0)), W(n(0)), W(n(0)), B(vec![])]),
    ] {
        assert_eq!(send(&mut w, &about(address)).result, Ok(abi(&expected)), "{address}");
    }
}

/// Gas is not counted, so a cap has an answer only where it cannot matter.
#[test]
fn a_gas_cap_is_answered_only_when_it_is_clear() {
    let p = program(
        "interface I { fn f() external payable; }
         contract T {
             fn low(a: address, g: uint256, v: uint256) external -> bool { let (done, _) = a.call{value: v, gas: g}(\"\"); return done; }
             fn typed(a: I, g: uint256) external -> uint8 { try a.f{gas: g}() { return 1; } catch { return 2; } }
         }",
    );
    let mut w = world(&p);
    answers(&mut w, Ok(vec![]));
    let mut low = |a: Address, g: u128, v: u128| {
        w.transact(ALICE, THIS, &n(0), &call("low(address,uint256,uint256)", &[W(who(a)), W(n(g)), W(n(v))]))
            .map(|r| r.result)
    };
    let gave = |k: u128| Ok(Ok(word(&n(k)).to_vec()));
    let unclear = |g: u128| Err(RunError::GasCap { gas: n(g) });
    assert_eq!(low(BOB, 0, 1), gave(1), "nothing runs");
    assert_eq!(low(PEER, 100_000, 1), gave(1));
    assert_eq!(low(PEER, 99_999, 1), unclear(99_999));
    assert_eq!(low(PEER, 0, 1), unclear(0));
    assert_eq!(low(PEER, 0, 0), gave(0), "the first instruction runs out");
    let typed = call("typed(address,uint256)", &[W(who(PEER)), W(n(500))]);
    assert_eq!(w.transact(ALICE, THIS, &n(0), &typed), Err(RunError::GasCap { gas: n(500) }));
    w.ample_gas = 500;
    assert_eq!(send(&mut w, &typed).result, Ok(word(&n(1)).to_vec()));
}

/// Limits of the interpreter end the run, even inside a call whose failure is caught, and change nothing.
#[test]
fn a_limit_is_never_caught() {
    let p = program(
        "contract T {
             storage n: uint256;
             fn down(k: uint256) external -> uint256 {
                 n += 1;
                 if k == 0 { return 0; }
                 try this.down(k - 1) -> (r) { return r + 1; } catch { return 777; }
             }
             fn spin() external { while true { } }
             fn guard() external { n = 5; try this.spin() { } catch { } }
             fn grow() external -> uint256 { let mut b: bytes = \"0123456789abcdef\"; while true { b = abi.encodePacked(b, b); } return b.length; }
         }",
    );
    let mut w = world(&p);
    let down = |k: u128| call("down(uint256)", &[W(n(k))]);
    assert_eq!(send(&mut w, &down(900)).result, Ok(word(&n(900)).to_vec()), "deep calls need a deep stack");
    assert_eq!(slot(&w, THIS, 0), n(901), "the dropped attempt leaves nothing");
    let nonce = w.nonce(ALICE);
    assert_eq!(w.transact(ALICE, THIS, &n(0), &down(1024)), Err(RunError::CallDepth { limit: 1024 }));
    assert_eq!((slot(&w, THIS, 0), w.nonce(ALICE)), (n(901), nonce));
    assert!(matches!(w.transact(ALICE, THIS, &n(0), &call("grow()", &[])), Err(RunError::TooLong { .. })));
    w.fuel = 1000;
    assert_eq!(w.transact(ALICE, THIS, &n(0), &call("guard()", &[])), Err(RunError::OutOfSteps { limit: 1000 }));
    assert_eq!(slot(&w, THIS, 0), n(901));

    // Two peers that only call each other end too.
    w.install_native(PEER, &[0xfe], |host: &mut Host| {
        let (_, data) = host.call(CallKind::Call, PEER, 0u8, &[])?;
        Ok(data)
    });
    w.fuel = 1_000_000;
    assert_eq!(w.transact(ALICE, PEER, &n(0), &[]), Err(RunError::CallDepth { limit: 1024 }));
}

/// A failed call gives back the depth it used, or many of them would exhaust the limit.
#[test]
fn caught_failures_free_their_depth() {
    let p = program(
        "contract T {
             fn fail(k: uint8) external { if k == 0 { revert(); } inner(k); }
             fn inner(k: uint8) internal { this.fail(k - 1); }
             fn many() external -> uint256 {
                 let mut c: uint256 = 0;
                 for i in 0..200 { try this.fail(3) { } catch { c += 1; } }
                 return c;
             }
         }",
    );
    let mut w = world(&p);
    w.call_depth = 20;
    assert_eq!(ok(&mut w, "many()", &[]), word(&n(200)));
}

/// Operands of calls and creations run left to right: the callee, the options as written, then the arguments.
#[test]
fn a_call_evaluates_its_parts_in_order() {
    let root = "import { Child } from \"child.barchan\";
        interface I { fn f(a: uint256, b: uint256) external payable; }
        contract T {
            event At(k: uint256);
            fn at(k: uint256) internal -> uint256 { emit At(k); return k; }
            fn to(a: address) internal -> address { emit At(0); return a; }
            fn typed(a: address) external { I(to(a)).f{gas: at(1) * 1_000_000, value: at(2)}(at(3), at(4)); }
            fn low(a: address) external { to(a).call{value: at(1), gas: at(2) * 1_000_000}(abi.encode(at(3))); }
            fn make() external { new Child{salt: bytes32(at(0)), value: at(1)}(at(2), at(3)); }
        }";
    let child = "contract Child layout whole { constructor(a: uint256, b: uint256) payable { } }";
    let p = check_files(&[("contract.barchan", root), ("child.barchan", child)]).unwrap();
    let mut w = world(&p);
    w.set_bytecode(bytecode);
    answers(&mut w, Ok(vec![]));
    for (data, last) in [
        (call("typed(address)", &[W(who(PEER))]), 4),
        (call("low(address)", &[W(who(PEER))]), 3),
        (call("make()", &[]), 3),
    ] {
        let done = send(&mut w, &data);
        assert_eq!(done.result, Ok(vec![]));
        let order: Vec<Vec<u8>> = done.logs.into_iter().map(|l| l.log.data).collect();
        assert_eq!(order, (0..=last).map(|k| word(&n(k)).to_vec()).collect::<Vec<_>>());
    }
    assert_eq!(w.balance(PEER), n(3));
}

/// The escrow of the RFC: Bob pays through Party, and the refund goes to Party, not to Bob.
#[test]
fn a_refund_reaches_the_account_that_paid() {
    let p = program(
        "contract Escrow {
             storage arbiter: address; storage payee: address; storage paid: address => uint256;
             event Refunded(who: address, amount: uint256);
             constructor(a: address, p: address) { arbiter = a; payee = p; }
             fn deposit() external payable { require(msg.value > 0); paid[caller] += msg.value; }
             fn refund(who: address) external {
                 require(caller == arbiter);
                 let owed = paid[who];
                 require(owed > 0);
                 paid[who] = 0;
                 emit Refunded(who, owed);
                 let (sent, data) = who.call{value: owed}(\"\");
                 if !sent { revert(data); }
             }
             fn release() external { require(caller == arbiter); let (sent, _) = payee.call{value: this.balance}(\"\"); require(sent); }
         }",
    );
    let (arbiter, payee) = (Address([1; 20]), Address([2; 20]));
    let mut w = World::new();
    w.set_balance(ALICE, 5u8);
    w.set_balance(BOB, 7u8);
    let made = w.create(BOB, &p, None, &n(0), &abi(&[W(who(arbiter)), W(who(payee))])).unwrap();
    let escrow = made.created.unwrap();
    // Party forwards a deposit, and takes a refund only while slot 0 is zero.
    w.install_native(PEER, &[0xfe], move |host: &mut Host| {
        if host.caller() == escrow {
            return if host.load([0; 32]) == [0; 32] { Ok(vec![]) } else { Err(Halt::revert(*b"shut")) };
        }
        let value = host.value().clone();
        assert!(host.call(CallKind::Call, escrow, value, &call("deposit()", &[]))?.0);
        Ok(vec![])
    });
    let tx = |w: &mut World, from, to, value, data: &[u8]| w.transact(from, to, &n(value), data).unwrap();
    assert!(tx(&mut w, ALICE, escrow, 5, &call("deposit()", &[])).result.is_ok());
    assert!(tx(&mut w, BOB, PEER, 7, &[]).result.is_ok());
    assert_eq!(w.balance(escrow), n(12));
    let refund = call("refund(address)", &[W(who(PEER))]);
    w.set_storage(PEER, [0; 32], word(&n(1)));
    let refused = tx(&mut w, arbiter, escrow, 0, &refund);
    assert_eq!((refused.result, refused.logs, w.balance(escrow)), (Err(b"shut".to_vec()), vec![], n(12)));
    assert!(tx(&mut w, ALICE, escrow, 0, &refund).result.is_err());
    w.set_storage(PEER, [0; 32], [0; 32]);
    assert_eq!(tx(&mut w, arbiter, escrow, 0, &refund).logs.len(), 1);
    assert!(tx(&mut w, arbiter, escrow, 0, &refund).result.is_err(), "a second refund");
    assert!(tx(&mut w, arbiter, escrow, 0, &call("release()", &[])).result.is_ok());
    assert_eq!([escrow, PEER, BOB, payee].map(|a| w.balance(a)), [n(0), n(7), n(0), n(5)]);
    assert!(tx(&mut w, ALICE, escrow, 0, &[]).result.is_err(), "a plain transfer");
}

/// The code holds an immutable, so each contract has its own values, a delegated call reads those of the callee, and
/// the code's hash depends on them.
#[test]
fn immutables_belong_to_the_code() {
    let p = program(
        "abstract contract A { immutable a: int16; constructor(v: int16) { a = v; } }
         contract T is A {
             immutable b: uint8;
             storage before: uint256;
             constructor(v: uint8) A(-3) { before = sum(); b = 1; b += v; a *= 2; if v == 9 { delete b; } }
             fn sum() internal view -> uint256 { return uint256(b) * 1000 + (a < 0 ? 1 : 0); }
             fn read() external view -> (int16, uint8, uint256) { return (a, b, before); }
             fn hash() external view -> bytes32 { return address(this).codehash; }
             fn of(other: address, m: bytes) external -> (bool, bytes) { return other.delegatecall(m); }
         }",
    );
    let word = 40;
    let mut w = World::new();
    w.set_bytecode(move |p: &Program| {
        assert_eq!(p.immutables[1].qualified_name(), "T.b");
        let places = [("A.a".to_owned(), vec![2]), ("T.b".to_owned(), vec![word, word + 40])];
        Some(Bytecode { creation: vec![1], runtime: vec![0; 120], immutables: places.into() })
    });
    let [x, y, z] = [4, 5, 9].map(|v| {
        let made = w.create(ALICE, &p, None, &BigUint::ZERO, &abi(&[W(n(v))])).unwrap();
        made.created.unwrap()
    });
    let mut send = |to, data: &[u8]| w.transact(ALICE, to, &BigUint::ZERO, data).unwrap().result.unwrap();
    let read = call("read()", &[]);
    let values = |b: u128| abi(&[W(int(-6)), W(n(b)), W(n(1))]);
    assert_eq!([x, y, z].map(|at| send(at, &read)), [values(5), values(6), values(0)]);

    let of = |other: Address| {
        let at = BigUint::from_bytes_be(&other.0);
        call("of(address,bytes)", &[W(at), B(read.clone())])
    };
    assert_eq!(send(x, &of(y)), abi(&[W(n(1)), B(values(6))]), "its immutables on the storage of the caller");
    let mut code = vec![0; 120];
    code[2..34].copy_from_slice(&abi(&[W(int(-6))]));
    (code[word + 31], code[word + 71]) = (6, 6);
    assert_eq!(send(y, &call("hash()", &[])), keccak256(&code));
}
