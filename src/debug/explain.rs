//! Why a frame of a Barchan contract failed: the statement that ended it, and the source that asked for it.
//!
//! `replay` finds the statement in the generated Yul, with the calls that led there. Most checks are in helpers that the
//! whole contract shares, such as `checked_sub_uint256`. Then the call of the helper is the expression that asked.
//!
//! The compiled code alone could not say this. solc's optimizer merges equal code of different functions, and its map
//! then names one of them, which need not be the one that ran.

use std::cmp::Ordering;

use num_bigint::BigUint;

use super::artifact::{Builds, Unit};
use super::op::{self, mnemonic};
use super::replay::{self, Compared, End, Setting};
use super::trace::{Outcome, Trace, Word};
use super::word;
use crate::lang::ir::panic;
use crate::sourcemap::encode::Jump;
use crate::sourcemap::origin::{Precision, Role};
use crate::tools::solc::Profile;

/// Why a frame failed.
pub struct Explained {
    /// The kind of failure, for a program to match.
    pub cause: &'static str,
    /// The same for a reader.
    pub summary: String,
    /// The marks of the places that may be the one that failed. None when nothing tells.
    pub places: Vec<usize>,
    /// Whether no other place can be it.
    pub complete: bool,
    /// What the failed check compared: a name, the magnitude and whether it is negative.
    pub values: Vec<(&'static str, BigUint, bool)>,
    /// The calls inside the contract between the entry point and the failure, outermost first.
    pub calls: Vec<usize>,
    /// What the reader should know of the answer.
    pub note: Option<&'static str>,
    /// The step of the call whose failure this is. Its callee then holds the answer.
    pub blames: Option<usize>,
}

/// An end, seen from the source.
struct Asked {
    mark: usize,
    /// What failed there. A helper that makes a whole external call says it for the place that calls the helper.
    role: Role,
    /// The helper that the place calls, if the failure is in one.
    helper: Option<String>,
    /// The calls that lead to the place.
    calls: Vec<usize>,
    compared: Option<Compared>,
    passes_on: Option<usize>,
}

/// The cause and summary for a creation whose code was not stored.
pub const NOT_STORED: (&str, &str) = (
    "code_not_stored",
    "the constructor returned, but the code was not stored: gas ran out for that, or the EVM forbids this code",
);

/// Explains why frame `id` of `trace`, which ran unit `unit`, failed.
pub fn explain(builds: &Builds, unit: usize, trace: &Trace, id: usize) -> Explained {
    let (u, frame) = (&builds.units[unit], &trace.frames[id]);
    if frame.outcome == Outcome::NotStored {
        let (cause, summary) = (NOT_STORED.0, NOT_STORED.1.to_owned());
        let note = Some("no statement failed: storing the code comes after the last one");
        return Explained {
            cause,
            summary,
            places: vec![],
            complete: true,
            values: vec![],
            calls: vec![],
            note,
            blames: None,
        };
    }
    let object = |name: &str| builds.object(unit, name);
    // What a creation ran has its arguments after the code.
    let code = frame.init.as_ref().unwrap_or(&u.code(frame.kind).bytes);
    let immutables = u.immutables(frame);
    let shared = |mark: usize| u.map.origin(mark).precision == Precision::Shared;
    let setting = Setting {
        block: u.block(frame.kind),
        trace,
        frame,
        code,
        object: &object,
        immutables: &immutables,
        shared: &shared,
    };
    let halted = frame.outcome == Outcome::Halted;
    let own = frame.revert_data();
    let own = own.as_deref();

    let mut found: Vec<Asked> = vec![];
    let mut note = None;
    let mut complete = true;
    if halted && u.map.profile == Profile::Default {
        found.extend(stopped(u, trace, id));
    } else if halted {
        let halt = replay::halts(&setting).unwrap_or_default();
        complete = !halt.limited;
        if complete {
            found.extend(halt.at.iter().filter_map(|e| asked(u, e)));
        }
        if found.is_empty() {
            let mut marks: Vec<usize> = halt.around.into_iter().collect();
            marks.sort_unstable();
            found.extend(marks.into_iter().map(|mark| Asked::at(u, mark, vec![])));
        }
    } else {
        let ends = replay::reverts(&setting).unwrap_or_default();
        found.extend(ends.iter().filter_map(|e| asked(u, e)));
    }
    if !complete {
        note = Some("the generated code runs on past what could be followed, so it may be another place than these");
    }
    if found.is_empty() {
        note = Some("the trace does not hold enough of what the code read to tell where it stopped");
    }

    // One place that several ways lead to is one place, and so are several checks of it.
    let mut places: Vec<usize> = vec![];
    for a in &found {
        let span = u.map.origin(a.mark).span;
        if !places.iter().any(|p| *p == a.mark || span.is_some() && u.map.origin(*p).span == span) {
            places.push(a.mark);
        }
    }
    // What all the candidates agree on holds whichever of them it was.
    let agreed = |of: &dyn Fn(&Asked) -> Option<usize>| {
        let first = found.first().and_then(of);
        first.filter(|_| found.iter().all(|a| of(a) == first))
    };
    let first = found.first();
    let role = first.map(|a| a.role);
    let role = role.filter(|role| found.iter().all(|a| a.role == *role));
    let helper = first.and_then(|a| a.helper.as_deref());
    let helper = helper.filter(|h| found.iter().all(|a| a.helper.as_deref() == Some(h)));
    let blames = agreed(&|a| match a.role {
        // solc's own way to end a frame whose call failed. The callee may have given no data.
        Role::ExternalCall | Role::Create
            if !halted
                && (a.role != u.map.origin(a.mark).role
                    || a.helper.as_deref().is_none_or(|h| h == "revert_forward")) =>
        {
            frame.last_call().map(|(at, _)| at)
        }
        _ => a.passes_on,
    });
    if blames.is_some() && role == Some(Role::Revert) {
        note = Some("it passes on the revert data of the last call");
    }
    let (cause, summary) = if halted {
        let op = mnemonic(frame.steps.last().expect("a frame has steps").op);
        ("halt", format!("execution stopped at {op}: out of gas, or an operation that the EVM forbids here"))
    } else {
        match describe(role, helper, own) {
            (cause @ "unknown", _) if places.len() > 1 => {
                (cause, "the contract reverted, and the trace does not tell at which of the places below".to_owned())
            }
            known => known,
        }
    };
    let values = match found.as_slice() {
        [one] if complete => values(one, own).unwrap_or_default(),
        _ => vec![],
    };
    let calls = first.map(|a| a.calls.clone()).filter(|calls| found.iter().all(|a| a.calls == *calls));
    let written = |m: &usize| matches!(u.map.origin(*m).precision, Precision::Expression | Precision::Statement);
    let calls = calls.unwrap_or_default().into_iter().filter(written).collect();
    Explained { cause, summary, places, complete, values, calls, note, blames }
}

impl Asked {
    fn at(u: &Unit, mark: usize, calls: Vec<usize>) -> Asked {
        Asked { mark, role: u.map.origin(mark).role, helper: None, calls, compared: None, passes_on: None }
    }
}

/// The place that asked for the code at which `end` is. `None` if the map does not have it.
fn asked(u: &Unit, end: &End) -> Option<Asked> {
    let mut out = Asked { passes_on: end.passes_on, ..Asked::at(u, end.mark?, vec![]) };
    let mut open = end.open.as_slice();
    let mut branch = None;
    while let [outer @ .., last] = open {
        // The innermost branch is the check, wherever between the statement and the place it is.
        branch = branch.or(last.branch.as_ref());
        if u.map.origin(out.mark).precision != Precision::Shared || last.mark.is_none() {
            break;
        }
        out.mark = last.mark?;
        if matches!(out.role, Role::Helper | Role::Compute) {
            out.role = u.map.origin(out.mark).role;
        }
        // These only end the frame. What asked for that is the check.
        let ends = matches!(last.function.as_str(), "panic" | "revert_with");
        out.helper = (!ends).then(|| last.function.clone());
        open = outer;
    }
    out.compared = branch.cloned().flatten();
    out.calls = open.iter().filter_map(|o| o.mark).collect();
    Some(out)
}

/// The place of the last instruction of code in which nothing is shared. solc marks each jump into or out of a
/// function, so the calls that lead there are those whose jumps are open.
fn stopped(u: &Unit, trace: &Trace, id: usize) -> Option<Asked> {
    let frame = &trace.frames[id];
    let mut open: Vec<Option<usize>> = vec![];
    let instructions: Vec<_> = frame.steps.iter().map(|s| u.instruction(frame.kind, s.pc)).collect();
    for i in instructions[..instructions.len() - 1].iter().flatten().filter(|i| i.op == op::JUMP) {
        match i.jump {
            Jump::Into => open.push(i.origin),
            Jump::Out => {
                open.pop();
            }
            Jump::Regular => {}
        }
    }
    let mut out = Asked::at(u, instructions.last().copied().flatten()?.origin?, vec![]);
    while u.map.origin(out.mark).precision == Precision::Shared
        && let Some(call) = open.pop()
    {
        out.mark = call?;
    }
    out.calls = open.into_iter().flatten().collect();
    Some(out)
}

/// A cause's name and what it means to the author.
fn describe(role: Option<Role>, helper: Option<&str>, data: Option<&[u8]>) -> (&'static str, String) {
    let panic = data.and_then(panic_code);
    let (cause, summary) = match (panic, role) {
        (_, Some(Role::Assert)) => ("assert", "`assert` is false"),
        (_, Some(Role::Revert)) => ("revert", "the contract reverts here"),
        (_, Some(Role::ExternalCall)) => ("external_call", "the external call failed"),
        (_, Some(Role::Create)) => ("create", "the contract creation failed"),
        (Some(0x11), _) => match helper.and_then(|h| h.strip_prefix("checked_")).and_then(|h| h.split('_').next()) {
            Some("add") => ("arithmetic", "checked addition leaves its type's range"),
            Some("sub") => ("arithmetic", "checked subtraction leaves its type's range"),
            Some("mul") => ("arithmetic", "checked multiplication leaves its type's range"),
            _ => ("arithmetic", "checked arithmetic leaves its type's range"),
        },
        (Some(0x12), _) => ("divisor", "division by zero"),
        (Some(0x21), _) => ("conversion", "no variant of the enum has this number"),
        (Some(0x31), _) => ("empty_pop", "`pop` of an empty array"),
        (Some(0x32), _) => ("index", "the index is past the end"),
        (Some(0x41), _) => ("memory", "the array is too large for memory"),
        (Some(0x01), _) => ("assert", "`assert` is false"),
        (Some(_), _) => ("panic", "the contract panicked"),
        (None, Some(Role::Require)) => ("require", "`require` is false"),
        (None, Some(Role::Arithmetic)) => ("arithmetic", "checked arithmetic leaves its type's range"),
        (None, Some(Role::Divisor)) => ("divisor", "division by zero"),
        (None, Some(Role::Dispatch)) => ("dispatch", "no entry point has this selector"),
        (None, Some(Role::CallValue)) => ("call_value", "ether was sent to code that takes none"),
        (None, Some(Role::ArgumentLength)) => {
            ("argument_length", "the call data or constructor arguments have the wrong length")
        }
        (None, Some(Role::ArgumentDecoding)) => ("argument_decoding", "an argument is not a value of its type"),
        (None, Some(Role::Decoding)) => ("decoding", "the data does not hold values of the asked types"),
        (None, Some(Role::StoredValue)) => ("stored_value", "a stored word is not a value of its type"),
        (None, Some(Role::ExternalCode)) => ("external_code", "the call's target has no code"),
        (None, Some(Role::ExternalResult)) => {
            ("external_result", "the external call returned data that does not hold its results")
        }
        (None, _) => ("unknown", "the contract reverted at a check that its map does not name"),
    };
    (cause, summary.to_owned())
}

/// The code in `Panic(uint256)`.
pub fn panic_code(data: &[u8]) -> Option<u8> {
    let code = data.strip_prefix(&panic::SELECTOR)?;
    (code.len() == 32 && code[..31].iter().all(|b| *b == 0)).then(|| code[31])
}

/// The operands that the failed check compared, where their meaning in the source is known.
fn values(a: &Asked, data: Option<&[u8]>) -> Option<Vec<(&'static str, BigUint, bool)>> {
    let Compared { op: code, operands: [(first, x), (second, y)] } = a.compared.as_ref()?;
    let named = |a: &str, b: &str| first.as_deref() == Some(a) && second.as_deref() == Some(b);
    let labels = match &a.helper {
        Some(h) if h.starts_with("checked_sub") && named("a", "b") => ["left", "right"],
        Some(_) if data.and_then(panic_code) == Some(panic::INDEX) && named("index", "len") => ["index", "length"],
        None if matches!(a.role, Role::Require | Role::Assert) => ["left", "right"],
        // The guard of a Rattle function's subtraction. An addition's compares with what is left of the range.
        None if a.role == Role::Arithmetic && *code == op::LT => ["left", "right"],
        _ => return None,
    };
    let signed = matches!(*code, op::SLT | op::SGT);
    let value = |w: &Word| {
        let negative = signed && word::compare(w, &word::ZERO, true) == Ordering::Less;
        let n = BigUint::from_bytes_be(w);
        (if negative { (BigUint::from(1u8) << 256u32) - n } else { n }, negative)
    };
    let ((x, x_negative), (y, y_negative)) = (value(x), value(y));
    Some(vec![(labels[0], x, x_negative), (labels[1], y, y_negative)])
}
