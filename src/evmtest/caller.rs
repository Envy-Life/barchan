//! RFC 0003's matrix for a caller-restricted contract, on simulated calls from chosen senders.
//!
//! The senders are test values chosen independently of the generator. A call's expected outcome depends only
//! on the sender this module passes to `eth_call`, the configured address and the example's `ORACLE`, never
//! on the generated Yul.

use anyhow::{Context, Result, bail};

use super::{Published, Report};
use crate::address::Address;
use crate::codegen::abi::{AbiFunction, word};
use crate::codegen::caller::{GETTER, RESTRICTED};
use crate::mir::interp::interpret;
use crate::mir::ir::{Function, IntTy};
use crate::oracle::Oracle;
use crate::tools::anvil::{Node, Outcome};
use crate::wrapper::Caller;

/// Policy A's address.
const A: Address = Address([0x11; 20]);
/// Policy B's address: equal to A in its low 128 bits, different in its high 32.
const B: Address = Address(*b"\x22\x22\x22\x22\x11\x11\x11\x11\x11\x11\x11\x11\x11\x11\x11\x11\x11\x11\x11\x11");
/// A sender whose first four bytes are zero, so a getter that drops leading zeros fails.
const LEADING_ZERO: Address =
    Address(*b"\x00\x00\x00\x00\x11\x11\x11\x11\x11\x11\x11\x11\x11\x11\x11\x11\x11\x11\x11\x11");

/// The argument of the spot checks, and the value the configured caller's step must return for it.
const PROBE: u128 = 41;

/// The forwarder F's creation code before its runtime: copy the 46 runtime bytes at offset 10, return them.
const FORWARDER_INIT: &str = "602e600a5f39602e5ff3";
/// F's runtime before the target: copy all calldata to memory, then `PUSH20` the target.
const FORWARDER_HEAD: &str = "365f5f375f5f365f5f73";
/// F's runtime after the target: `CALL` with all gas and no value, copy the return data, and return it on
/// success or revert with it on failure. `tests/fixtures/caller/README.md` lists every instruction.
const FORWARDER_TAIL: &str = "5af13d5f5f3e602a573d5ffd5b3d5ff3";

/// The instructions a caller runtime may contain: arithmetic and comparison, calldata, `CALLER`, memory,
/// control flow, stack, `RETURN`, `REVERT` and solc's `INVALID` for an unreachable panic. No storage, log,
/// external call, environment or block opcode.
const ALLOWED_OPCODES: &[u8] = &[
    0x01, 0x03, 0x10, 0x11, 0x14, 0x15, 0x16, 0x1c, // ADD SUB LT GT EQ ISZERO AND SHR
    0x33, 0x34, 0x35, 0x36, // CALLER CALLVALUE CALLDATALOAD CALLDATASIZE
    0x50, 0x52, 0x56, 0x57, 0x5b, 0x5f, // POP MSTORE JUMP JUMPI JUMPDEST PUSH0
    0xf3, 0xfd, 0xfe, // RETURN REVERT INVALID
];

/// The forwarder's runtime, which calls `target` with the unchanged calldata and propagates the result.
fn forwarder_runtime(target: &Address) -> Vec<u8> {
    hex::decode(format!("{FORWARDER_HEAD}{}{FORWARDER_TAIL}", hex::encode(target.0))).expect("constant hex")
}

/// The forwarder's creation code.
fn forwarder_creation(target: &Address) -> Vec<u8> {
    [hex::decode(FORWARDER_INIT).expect("constant hex"), forwarder_runtime(target)].concat()
}

/// The instructions of `code`, skipping `PUSH` immediates.
fn opcodes(code: &[u8]) -> Vec<u8> {
    let (mut out, mut i) = (vec![], 0);
    while i < code.len() {
        let op = code[i];
        out.push(op);
        i += 1 + if (0x60..=0x7f).contains(&op) { usize::from(op - 0x5f) } else { 0 };
    }
    out
}

/// The instructions of `runtime` outside `ALLOWED_OPCODES`, or an error if it never reads `CALLER`.
fn disallowed_opcodes(runtime: &[u8]) -> Result<Vec<u8>, &'static str> {
    let ops = opcodes(runtime);
    if !ops.contains(&0x33) {
        return Err("the runtime never reads CALLER");
    }
    let allowed = |op: &u8| ALLOWED_OPCODES.contains(op) || (0x60..=0x9f).contains(op);
    Ok(ops.into_iter().filter(|op| !allowed(op)).collect())
}

/// The sender with byte `i` of `a` flipped: equal to `a` everywhere else.
fn near(a: &Address, i: usize) -> Address {
    let mut b = *a;
    b.0[i] ^= 0x01;
    b
}

/// A selector with its last byte flipped.
fn near_selector(s: [u8; 4]) -> [u8; 4] {
    [s[0], s[1], s[2], s[3] ^ 0x01]
}

/// Parses an address the node returned, which may be checksummed.
fn node_address(s: &str) -> Result<Address> {
    Address::parse(&s.to_ascii_lowercase()).with_context(|| format!("the node returned the address {s}"))
}

/// One deployment of a caller contract and what its calls must do.
struct Contract<'a> {
    node: &'a Node,
    address: &'a str,
    config: &'a Caller,
    getter: &'a AbiFunction,
    restricted: &'a AbiFunction,
}

impl Contract<'_> {
    fn call(&self, from: &Address, data: &[u8], value: u64) -> Result<Outcome> {
        self.node.call_from(from, self.address, data, value)
    }

    fn step_call(&self, x: [u8; 32]) -> Vec<u8> {
        [&self.restricted.selector()[..], &x[..]].concat()
    }

    /// Records whether `got` is `want`.
    fn expect(&self, report: &mut Report, what: String, got: Outcome, want: Outcome) {
        let detail = || format!("expected {want:?}, got {got:?}");
        report.check(what, got == want, detail);
    }
}

/// Runs the caller matrix against the contract `p` deployed at `address`.
pub(super) fn run(
    node: &Node,
    address: &str,
    p: &Published,
    config: &Caller,
    oracle: &Oracle,
    host: Option<&[u128]>,
    report: &mut Report,
) -> Result<()> {
    let [getter, restricted] = p.abi.functions.as_slice() else { bail!("a caller contract has exactly two endpoints") };
    if getter.name != GETTER || restricted.name != RESTRICTED {
        bail!("unexpected endpoints {} and {}", getter.signature(), restricted.signature());
    }
    let step = restricted.backing(&p.export).context("the restricted endpoint has no backing function")?;
    match disallowed_opcodes(&p.runtime) {
        Ok(bad) => report.check(
            "the runtime reads CALLER and uses no storage, log, call, origin or block opcode".into(),
            bad.is_empty(),
            || format!("disallowed opcodes {bad:02x?}"),
        ),
        Err(why) => report.check("the runtime reads CALLER".into(), false, || why.to_owned()),
    }
    let c = Contract { node, address, config, getter, restricted };
    getter_checks(&c, report)?;
    sweep(&c, step, oracle, host, report)?;
    near_callers(&c, oracle, report)?;
    forwarding(&c, report)?;
    malformed(&c, step, report)?;
    Ok(())
}

/// The getter returns each sender, canonically encoded.
fn getter_checks(c: &Contract, report: &mut Report) -> Result<()> {
    let get = c.getter.selector();
    for sender in [A, B, LEADING_ZERO, c.config.allowed] {
        let got = c.call(&sender, &get, 0)?;
        c.expect(report, format!("{GETTER}() from {sender} returns that sender"), got, returned(sender.word()));
    }
    Ok(())
}

/// Every argument byte from the configured caller, A and B: only the configured caller succeeds, and only
/// where the step is defined. The translator's interpreter, the oracle and Rattle's host run must agree.
fn sweep(c: &Contract, step: &Function, oracle: &Oracle, host: Option<&[u128]>, report: &mut Report) -> Result<()> {
    let max = IntTy::U8.max_unsigned();
    let mut senders = vec![c.config.allowed];
    senders.extend([A, B].into_iter().filter(|s| *s != c.config.allowed));
    for sender in senders {
        let configured = sender == c.config.allowed;
        let start = report.failed.len();
        let (mut returns, mut reverts) = (0usize, 0usize);
        for x in 0..=max {
            let model = interpret(step, &[x]);
            let independent = oracle.eval(step.name(), max, x);
            let rattle = host.map(|h| usize::try_from(x).ok().and_then(|i| h.get(i)).copied());
            if model != independent || rattle.is_some_and(|r| r != model) {
                report.check(format!("models agree on {}({x})", step.name()), false, || {
                    format!("translator's interpreter {model:?}, oracle {independent:?}, Rattle {rattle:?}")
                });
                continue;
            }
            let want = match independent {
                Some(y) if configured => returned(word(y)),
                _ => Outcome::Reverted(vec![]),
            };
            let got = c.call(&sender, &c.step_call(word(x)), 0)?;
            match (got == want, &got) {
                (true, Outcome::Returned(_)) => returns += 1,
                (true, Outcome::Reverted(_)) => reverts += 1,
                (false, _) => c.expect(report, format!("{RESTRICTED}({x}) from {sender}"), got, want),
            }
        }
        let (role, agree) = match (configured, host.is_some()) {
            (false, _) => ("another caller", ""),
            (true, true) => ("the configured caller", ", matching Rattle's interpreter and the oracle"),
            (true, false) => ("the configured caller", ", matching the oracle (no Rattle run)"),
        };
        report.since(
            start,
            format!(
                "{RESTRICTED} from {sender} ({role}): 256 argument bytes, {returns} return{agree}, {reverts} revert"
            ),
            !configured || returns > 0,
        );
    }
    Ok(())
}

/// Senders equal to the configured address except in one byte, and the leading-zero sender, are refused.
fn near_callers(c: &Contract, oracle: &Oracle, report: &mut Report) -> Result<()> {
    let call = c.step_call(word(PROBE));
    let want = oracle.eval(&c.config.step, IntTy::U8.max_unsigned(), PROBE).context("the oracle defines the probe")?;
    let got = c.call(&c.config.allowed, &call, 0)?;
    c.expect(
        report,
        format!("{RESTRICTED}({PROBE}) from the configured caller returns {want}"),
        got,
        returned(word(want)),
    );
    let start = report.failed.len();
    let mut senders: Vec<Address> = (0..20).map(|i| near(&c.config.allowed, i)).collect();
    senders.push(LEADING_ZERO);
    for sender in senders.into_iter().filter(|s| *s != c.config.allowed) {
        let got = c.call(&sender, &call, 0)?;
        if got != Outcome::Reverted(vec![]) {
            c.expect(report, format!("{RESTRICTED}({PROBE}) from {sender}"), got, Outcome::Reverted(vec![]));
        }
    }
    report.since(
        start,
        format!("{RESTRICTED}({PROBE}) reverts from all 20 senders one byte away from the configured one, and from {LEADING_ZERO}"),
        true,
    );
    Ok(())
}

/// Through a forwarder F: the getter sees F, and the configured caller's authorization does not carry through.
fn forwarding(c: &Contract, report: &mut Report) -> Result<()> {
    let target = node_address(c.address)?;
    let (f_address, installed) = c.node.deploy(&forwarder_creation(&target))?;
    let f = node_address(&f_address)?;
    let distinct = f != A && f != B && f != c.config.allowed;
    report.check(
        "the forwarder installs the expected runtime and differs from A, B and the configured caller".into(),
        installed == forwarder_runtime(&target) && distinct,
        || format!("F = {f}, runtime 0x{}", hex::encode(&installed)),
    );
    let allowed = c.config.allowed;
    let via_f = c.node.call_from(&allowed, &f_address, &c.getter.selector(), 0)?;
    c.expect(report, format!("{GETTER}() from {allowed} through F returns F"), via_f, returned(f.word()));
    let step = c.step_call(word(PROBE));
    let via_f = c.node.call_from(&allowed, &f_address, &step, 0)?;
    c.expect(
        report,
        format!("{RESTRICTED}({PROBE}) from {allowed} through F reverts"),
        via_f,
        Outcome::Reverted(vec![]),
    );
    // The same call made by F directly, so the revert above is F's identity and not some other failure.
    let direct = c.call(&f, &step, 0)?;
    c.expect(report, format!("{RESTRICTED}({PROBE}) sent by F itself reverts"), direct, Outcome::Reverted(vec![]));
    Ok(())
}

/// Calls outside the calling convention, from the configured caller so that only the malformation rejects
/// them. Every one reverts with empty data.
fn malformed(c: &Contract, step: &Function, report: &mut Report) -> Result<()> {
    let allowed = c.config.allowed;
    c.node.fund(&allowed, 1_000_000_000_000_000_000)?;
    let get = c.getter.selector().to_vec();
    let good = c.step_call(word(PROBE));
    let mut high = word(1);
    high[0] = 1;
    let mut address_like = word(PROBE);
    address_like[12..16].copy_from_slice(&[0x22; 4]);
    let with_arg = |s: [u8; 4], x: [u8; 32]| [&s[..], &x[..]].concat();
    let calls: Vec<(String, Vec<u8>, u64)> = vec![
        (format!("{GETTER}() with a trailing word"), [&get[..], &word(0)[..]].concat(), 0),
        (format!("{GETTER}() with a trailing byte"), [&get[..], &[0u8][..]].concat(), 0),
        (format!("{GETTER}() missing a byte"), get[..3].to_vec(), 0),
        (format!("{GETTER}() carrying one wei"), get.clone(), 1),
        (format!("{GETTER}'s selector with its last byte flipped"), near_selector(c.getter.selector()).to_vec(), 0),
        (format!("{RESTRICTED}(256)"), c.step_call(word(256)), 0),
        (format!("{RESTRICTED} with a nonzero high byte"), c.step_call(high), 0),
        (format!("{RESTRICTED} with B's high bytes in the argument"), c.step_call(address_like), 0),
        (format!("{RESTRICTED} with the selector alone"), c.restricted.selector().to_vec(), 0),
        (format!("{RESTRICTED} one byte short"), good[..good.len() - 1].to_vec(), 0),
        (format!("{RESTRICTED} with a trailing byte"), [&good[..], &[0u8][..]].concat(), 0),
        (format!("{RESTRICTED}({PROBE}) carrying one wei"), good.clone(), 1),
        (
            format!("{RESTRICTED}'s selector with its last byte flipped"),
            with_arg(near_selector(c.restricted.selector()), word(PROBE)),
            0,
        ),
    ];
    for (what, data, value) in calls {
        let got = c.call(&allowed, &data, value)?;
        c.expect(
            report,
            format!("{what} from the configured caller reverts with empty data"),
            got,
            Outcome::Reverted(vec![]),
        );
    }
    // The step must not be callable under its own signature: there is no unrestricted alias. A step that
    // shares an endpoint's selector is that endpoint, which the checks above cover.
    let pure = AbiFunction::of(step);
    if pure.selector() != c.restricted.selector() && pure.selector() != c.getter.selector() {
        let data = with_arg(pure.selector(), word(PROBE));
        for sender in [allowed, A, B] {
            let got = c.call(&sender, &data, 0)?;
            let what = format!("the pure selector {} from {sender} reverts with empty data", pure.signature());
            c.expect(report, what, got, Outcome::Reverted(vec![]));
        }
    }
    Ok(())
}

fn returned(w: [u8; 32]) -> Outcome {
    Outcome::Returned(w.to_vec())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_opcode_allowlist_rejects_state_and_environment_access() {
        let push20_with_sload = [&[0x33u8, 0x73][..], &[0x54; 20][..], &[0x00][..]].concat();
        assert_eq!(disallowed_opcodes(&push20_with_sload), Ok(vec![0x00]), "push data is skipped, STOP is not allowed");
        assert_eq!(disallowed_opcodes(&[0x33, 0x5f, 0xf3]), Ok(vec![]));
        for (op, name) in
            [(0x32, "ORIGIN"), (0x54, "SLOAD"), (0x55, "SSTORE"), (0xa0, "LOG0"), (0xf1, "CALL"), (0x43, "NUMBER")]
        {
            assert_eq!(disallowed_opcodes(&[0x33, op]), Ok(vec![op]), "{name}");
        }
        assert!(disallowed_opcodes(&[0x5f, 0xf3]).is_err(), "a runtime without CALLER");
    }

    #[test]
    fn the_forwarder_is_well_formed() {
        let target = B;
        let runtime = forwarder_runtime(&target);
        assert_eq!(runtime.len(), 0x2e);
        assert_eq!(runtime[0x0a..0x1e], target.0, "the PUSH20 immediate");
        assert_eq!((runtime[0x24], runtime[0x25], runtime[0x26]), (0x60, 0x2a, 0x57), "PUSH1 0x2a JUMPI");
        assert_eq!(runtime[0x2a], 0x5b, "the success branch lands on a JUMPDEST");
        let creation = forwarder_creation(&target);
        assert_eq!(creation[..10], [0x60, 0x2e, 0x60, 0x0a, 0x5f, 0x39, 0x60, 0x2e, 0x5f, 0xf3]);
        assert_eq!(creation[10..], runtime[..]);
    }
}
