//! Runs that nest too deeply for the caller's stack. The number of threads and the refused one need private access;
//! `tests/lang_interp.rs` covers the language.

use super::world::put as store;
use super::*;
use crate::codegen::abi::keccak256;
use crate::lang::ir::panic;
use crate::lang::source::{SourceFile, Sources};
use crate::lang::{check, load};

const ALICE: Address = Address([0xaa; 20]);

/// `deep(k)` nests `k` calls, and logs and stores on the way down and on the way up.
const SOURCE: &str = "contract T {
    storage total: uint256;
    storage last: uint256;
    event At(k: uint256);
    fn deep(k: uint256) internal -> uint256 {
        emit At(k);
        total += 1;
        if k == 0 { return 0; }
        let below = deep(k - 1);
        last = k;
        return below + k;
    }
    fn once(k: uint256) external -> uint256 { return deep(k); }
    fn many(n: uint256, k: uint256) external -> uint256 {
        let mut sum: uint256 = 0;
        for i in 0..n { sum += deep(k); }
        return sum;
    }
    fn fail(k: uint256) external { total = 77; deep(k); assert(false); }
}";

fn program() -> Program {
    let file = SourceFile { path: "contract.barchan".to_owned(), text: SOURCE.to_owned() };
    let sources = Sources { files: vec![file], ..Sources::default() };
    check::check(&load::from_sources(sources).unwrap()).unwrap()
}

fn machine(p: &Program) -> Machine<'_> {
    Machine::new(p, None, Address([0xcc; 20])).unwrap()
}

fn word(n: u64) -> Word {
    word_of(&n.into()).unwrap()
}

fn call(m: &mut Machine, name: &str, args: &[u64]) -> Result<Outcome, RunError> {
    let args: Vec<BigUint> = args.iter().map(|n| BigUint::from(*n)).collect();
    m.call_function(ALICE, name, &args)
}

/// What `n` runs of `deep(k)` must do from empty storage, written without recursion.
fn expected(n: u64, k: u64) -> Outcome {
    let topic = keccak256(b"At(uint256)");
    let (mut logs, mut writes, mut total) = (vec![], vec![], 0);
    for _ in 0..n {
        for at in (0..=k).rev() {
            total += 1;
            logs.push(Log { topics: vec![topic], data: word(at).to_vec() });
            writes.push((word(0), word(total)));
        }
        writes.extend((1..=k).map(|at| (word(1), word(at))));
    }
    Outcome::Returned { data: word(n * k * (k + 1) / 2).to_vec(), logs, writes }
}

/// Every depth around the switch gives the same bytes, logs and writes as the rule, each exactly once.
#[test]
fn a_deep_run_does_what_a_shallow_one_does() {
    let p = program();
    let mut switched = vec![];
    for k in (0..40).chain([500]) {
        let mut m = machine(&p);
        assert_eq!(call(&mut m, "T.once", &[k]), Ok(expected(1, k)), "depth {k}");
        let mut storage = Storage::from([(word(0), word(k + 1))]);
        store(&mut storage, word(1), word(k));
        assert_eq!(*m.storage(), storage, "depth {k}");
        switched.push(m.world.threads);
    }
    assert_eq!((switched[0], switched[40]), (0, 1), "the depths lie on both sides of the switch");
    assert!(switched.is_sorted() && switched.iter().all(|n| *n <= 1), "{switched:?}");
}

#[test]
fn repeated_deep_calls_share_one_thread() {
    let p = program();
    let mut m = machine(&p);
    assert_eq!(call(&mut m, "T.many", &[200, 50]), Ok(expected(200, 50)));
    assert_eq!(m.world.threads, 1);
    assert_eq!(*m.storage(), Storage::from([(word(0), word(200 * 51)), (word(1), word(50))]));
    call(&mut m, "T.many", &[200, 1]).unwrap();
    assert_eq!(m.world.threads, 1, "a shallow run needs no thread");
}

#[test]
fn a_failure_after_the_switch_changes_nothing() {
    let p = program();
    let mut m = machine(&p);
    call(&mut m, "T.once", &[3]).unwrap();
    let before = m.storage().clone();
    let Outcome::Reverted { data } = call(&mut m, "T.fail", &[100]).unwrap() else { panic!("the call reverts") };
    assert_eq!((data.len(), data[35]), (36, panic::ASSERT));
    assert_eq!((m.storage(), m.world.threads), (&before, 1));

    m.call_depth = 50;
    assert_eq!(call(&mut m, "T.once", &[100]), Err(RunError::CallDepth { limit: 50 }));
    assert_eq!((m.storage(), m.world.threads), (&before, 2));
}

/// The dropped attempt's steps don't count: the limit is the same as for a run that never switches.
#[test]
fn the_step_limit_ignores_the_dropped_attempt() {
    let p = program();
    let mut m = machine(&p);
    // `once` returns, each of the 100 upper calls runs six statements, and the lowest runs three and its `return`.
    let steps = 1 + 100 * 6 + 4;
    m.fuel = steps - 1;
    assert_eq!(call(&mut m, "T.once", &[100]), Err(RunError::OutOfSteps { limit: steps - 1 }));
    assert!(m.storage().is_empty());
    m.fuel = steps;
    assert_eq!(call(&mut m, "T.once", &[100]), Ok(expected(1, 100)));
}

#[test]
fn a_refused_thread_is_an_error() {
    let p = program();
    let mut m = machine(&p);
    let stack = m.world.deep_stack;
    // More than any address space holds.
    m.world.deep_stack = 1 << 60;
    assert!(matches!(call(&mut m, "T.once", &[100]), Err(RunError::NoThread { .. })));
    assert!(m.storage().is_empty());
    assert_eq!(call(&mut m, "T.once", &[1]), Ok(expected(1, 1)), "a shallow run needs no thread");
    m.set_storage(word(0), word(0));
    m.set_storage(word(1), word(0));
    m.world.deep_stack = stack;
    assert_eq!(call(&mut m, "T.once", &[100]), Ok(expected(1, 100)));
}
