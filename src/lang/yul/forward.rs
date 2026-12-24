//! Passes calldata and replies on without a `bytes` value, for the optimizer.
//!
//! The calldata never changes. When the program does nothing with a copy of all of it but give it to one call, the bytes can
//! go to free memory right before that call, and nothing needs their length or their memory after it.
//!
//! `let (ok, reply) = to.call(data);` copies the reply to a `bytes` value. When the program only reverts with that value,
//! or returns it as the fallback's raw output, and no other call has replaced the reply by then, the copy can wait: the
//! statement that ends the call reads the reply itself. A proxy then keeps no value of the implementation's reply, and
//! a program that passes a callee's revert data on pays for the copy only when it reverts.
//!
//! The reply is what the last call or creation left. Only those builtins replace it, so the pass rejects a use after
//! one of them, or after any function, which may contain one.

use super::immutable;
use super::tree::{Func, S, Y, any_call, count, free_memory, is_builtin, run};

/// What the walk of a function knows about the reply.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Reply {
    /// The variable has no value yet.
    Unread,
    /// The variable's value is still the last reply.
    Last,
    Replaced,
}

/// Rewrites `func` for every reply that it only passes on. In the `fallback`, the first result is the raw output.
pub fn forward_replies(func: &mut Func, fallback: bool) {
    let output = if fallback { func.results.first().cloned() } else { None };
    let mut names = vec![];
    read_replies(&func.body, &mut names);
    for (temporary, name) in names {
        // The temporary goes to the variable alone, which has no other value.
        let only = temporary == name || count(&func.body, &temporary) == (1, 1);
        // The caller reads a result after the last statement, where no count sees it.
        if !only || count(&func.body, &name).1 != 1 || func.results.contains(&name) {
            continue;
        }
        let mut walk = Walk { temporary: &temporary, name: &name, output: output.as_deref(), passes: 0 };
        let ends = walk.block(&func.body, true, Reply::Unread).is_some();
        // Every use of the variable is one that `Walk` found and that `rewrite` replaces.
        if ends && walk.passes == count(&func.body, &name).0 {
            rewrite(&mut func.body, &temporary, &name);
        }
    }
}

/// Rewrites `func` for each `let v := whole_calldata()` that it only gives to a call, and for `parameter`, which holds the
/// same. Whether `func` still reads `parameter`.
pub fn forward_calldata(func: &mut Func, parameter: Option<&str>) -> bool {
    let mut names = vec![];
    whole_calldata(&func.body, &mut names);
    for name in names {
        if count(&func.body, &name) == (2, 1) && copy_at_call(&mut func.body, &name) {
            drop_binding(&mut func.body, &name);
        }
    }
    let Some(name) = parameter else { return false };
    if count(&func.body, name) == (2, 0) {
        copy_at_call(&mut func.body, name);
    }
    count(&func.body, name) != (0, 0)
}

/// Each variable that `body` declares with the whole calldata.
fn whole_calldata(body: &[S], out: &mut Vec<String>) {
    for s in body {
        match s {
            S::Let(names, Some(Y::Call(callee, ..))) if callee == "whole_calldata" => out.extend(names.clone()),
            _ => s.blocks().for_each(|b| whole_calldata(b, out)),
        }
    }
}

/// Makes the one call whose input is the `bytes` value `name` copy the calldata instead, unless a loop might repeat it.
fn copy_at_call(body: &mut Vec<S>, name: &str) -> bool {
    let input = [Y::var(name).offset(1), Y::load(Y::var(name))];
    for i in 0..body.len() {
        let (call, at_call) = match &mut body[i] {
            S::Let(_, Some(Y::Call(callee, args, at))) | S::Set(_, Y::Call(callee, args, at)) if is_call(callee) => {
                (args, *at)
            }
            S::For { .. } => continue,
            s => {
                if s.blocks_mut().any(|b| copy_at_call(b, name)) {
                    return true;
                }
                continue;
            }
        };
        let Some(at) = call.windows(2).position(|pair| *pair == input) else { continue };
        // No other argument may look at the memory that the copy fills.
        let blind = |y: &Y| match y {
            Y::Call(callee, args, _) => {
                args.is_empty() && (matches!(callee.as_str(), "gas" | "callvalue") || immutable::is_read(callee))
            }
            Y::Num(_) | Y::Var(_) => true,
        };
        if !call.iter().enumerate().all(|(k, y)| k == at || k == at + 1 || blind(y)) {
            return false;
        }
        let copy = format!("calldata_{name}");
        let start = Y::var(&copy);
        let mut size = Y::call("calldatasize", []);
        size.stamp(at_call);
        call[at] = start.clone();
        call[at + 1] = size.clone();
        let mut fill = [S::Let(vec![copy], Some(free_memory())), run("calldatacopy", [start, Y::num(0), size])];
        fill.iter_mut().for_each(|s| s.stamp(at_call));
        body.splice(i..i, fill);
        return true;
    }
    false
}

fn is_call(name: &str) -> bool {
    matches!(name, "call" | "delegatecall" | "staticcall")
}

fn drop_binding(body: &mut Vec<S>, name: &str) {
    body.retain(|s| !matches!(s, S::Let(names, _) if names.as_slice() == [name]));
    body.iter_mut().flat_map(S::blocks_mut).for_each(|b| drop_binding(b, name));
}

/// Each `let temporary := return_data()` with the variable that the same block then assigns it to, or with itself.
fn read_replies(body: &[S], out: &mut Vec<(String, String)>) {
    for (i, s) in body.iter().enumerate() {
        if let S::Let(names, Some(Y::Call(callee, ..))) = s
            && callee == "return_data"
            && let [temporary] = names.as_slice()
        {
            let target = body[i + 1..].iter().find_map(|s| match s {
                S::Set(names, Y::Var(from)) if from == temporary && names.len() == 1 => Some(names[0].clone()),
                _ => None,
            });
            out.push((temporary.clone(), target.unwrap_or_else(|| temporary.clone())));
        }
        s.blocks().for_each(|b| read_replies(b, out));
    }
}

struct Walk<'a> {
    temporary: &'a str,
    name: &'a str,
    /// The variable whose value the caller returns as the raw output.
    output: Option<&'a str>,
    /// The uses that end the call with the reply.
    passes: usize,
}

impl Walk<'_> {
    /// What `body` leaves, or `None` if the pass must keep the value. `last` says that the function ends after `body`.
    fn block(&mut self, body: &[S], last: bool, mut reply: Reply) -> Option<Reply> {
        for (i, s) in body.iter().enumerate() {
            let rest = &body[i + 1..];
            reply = match s {
                S::Let(names, Some(_)) if names.as_slice() == [self.temporary] => Reply::Last,
                S::Do(y) if *y == revert_with(self.name) => self.pass(reply)?,
                S::Set(names, Y::Var(from)) if from == self.name => {
                    let ends = match rest.iter().find(|s| **s != S::Release) {
                        Some(next) => *next == S::Leave,
                        None => last,
                    };
                    if !ends || self.output.is_none_or(|output| names.as_slice() != [output]) {
                        return None;
                    }
                    self.pass(reply)?
                }
                S::For { .. } if replaces(std::slice::from_ref(s)) => {
                    // An iteration may come after the call of an earlier one.
                    let start = if reply == Reply::Last { Reply::Replaced } else { reply };
                    self.arms(s, false, start)?
                }
                S::If(..) | S::Switch(..) | S::For { .. } | S::Block(_) => {
                    let ends = last && rest.is_empty();
                    self.arms(s, ends, reply)?
                }
                _ if reply == Reply::Last && replaces(std::slice::from_ref(s)) => Reply::Replaced,
                _ => reply,
            };
        }
        Some(reply)
    }

    /// Every block of `s`, each from the state before it.
    fn arms(&mut self, s: &S, last: bool, before: Reply) -> Option<Reply> {
        if let S::Block(body) = s {
            return self.block(body, last, before);
        }
        let start = if before == Reply::Last && matches!(s, S::If(y, ..) | S::Switch(y, ..) if may_call(y)) {
            Reply::Replaced
        } else {
            before
        };
        let mut after = start;
        for body in s.blocks() {
            let end = self.block(body, last && !matches!(s, S::For { .. }), start)?;
            // The variable belongs to the block that reads the reply, so after it only `Replaced` could matter.
            if end != start {
                after = Reply::Replaced;
            }
        }
        Some(after)
    }

    fn pass(&mut self, reply: Reply) -> Option<Reply> {
        self.passes += 1;
        (reply == Reply::Last).then_some(reply)
    }
}

/// Whether running `body` may replace the last reply.
fn replaces(body: &[S]) -> bool {
    any_call(body, &replaces_reply)
}

fn may_call(y: &Y) -> bool {
    replaces(&[S::Do(y.clone())])
}

fn replaces_reply(name: &str) -> bool {
    // Helpers that make no call, among those that lowering puts near one.
    const OTHERS: [&str; 4] = ["return_data", "revert_with", "revert_forward", "panic"];
    is_call(name)
        || matches!(name, "create" | "create2")
        || !(is_builtin(name) || OTHERS.contains(&name) || immutable::is_read(name))
}

fn revert_with(name: &str) -> Y {
    Y::call("revert_with", [Y::var(name)])
}

/// Drops the value and passes the reply on in its place.
fn rewrite(body: &mut Vec<S>, temporary: &str, name: &str) {
    for s in &mut *body {
        match s {
            S::Do(y) if *y == revert_with(name) => {
                let mut forward = Y::call("revert_forward", []);
                forward.stamp(y.at());
                *y = forward;
            }
            S::Set(_, Y::Var(from)) if from == name => *s = run("return_forward", []),
            _ => s.blocks_mut().for_each(|b| rewrite(b, temporary, name)),
        }
    }
    body.retain(|s| match s {
        S::Let(names, Some(_)) => names.as_slice() != [temporary],
        S::Let(names, None) => names.as_slice() != [name],
        S::Set(_, Y::Var(from)) => from != temporary,
        _ => true,
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sourcemap::origin::Origin;

    fn set(name: &str, y: Y) -> S {
        S::Set(vec![name.to_owned()], y)
    }

    fn bind(name: &str, y: Y) -> S {
        S::Let(vec![name.to_owned()], Some(y))
    }

    /// `let ok let v { let t := delegatecall() let u := return_data() ok := t v := u }`
    fn call() -> Vec<S> {
        let unset = |name: &str| S::Let(vec![name.to_owned()], None);
        let inner = vec![
            bind("t", Y::call("delegatecall", [])),
            bind("u", Y::call("return_data", [])),
            set("ok", Y::var("t")),
            set("v", Y::var("u")),
        ];
        vec![unset("ok"), unset("v"), S::Block(inner)]
    }

    fn unless_ok(body: Vec<S>) -> S {
        S::when(Y::call("iszero", [Y::var("ok")]), body)
    }

    fn rejects() -> S {
        S::Do(revert_with("v"))
    }

    /// The function's text after the pass, or `None` if it keeps the value.
    fn forwarded(rest: Vec<S>, fallback: bool) -> Option<String> {
        let body = [call(), rest].concat();
        let mut func = Func {
            name: "f".to_owned(),
            comment: String::new(),
            params: vec![],
            results: vec!["r_0".to_owned()],
            body: body.clone(),
            owner: Origin::NOWHERE,
        };
        forward_replies(&mut func, fallback);
        (func.body != body).then(|| func.lines(None)[1..].join("\n"))
    }

    #[test]
    fn a_proxy_keeps_no_reply() {
        let rest = || vec![unless_ok(vec![rejects()]), set("r_0", Y::var("v"))];
        let text = "function f() -> r_0 {
    let ok
    {
        let t := delegatecall()
        ok := t
    }
    if iszero(ok) { revert_forward() }
    return_forward()
}";
        assert_eq!(forwarded(rest(), true).unwrap(), text);
        // Another function gives the value to its caller.
        assert_eq!(forwarded(rest(), false), None);
        let early = |after: S| vec![S::when(Y::var("ok"), vec![set("r_0", Y::var("v")), S::Release, after]), rejects()];
        assert!(forwarded(early(S::Leave), true).is_some());
        // The output may still change.
        assert_eq!(forwarded(early(set("r_0", Y::num(0))), true), None);
        assert_eq!(forwarded(vec![set("r_0", Y::var("v")), S::Do(Y::call("log0", []))], true), None);
    }

    #[test]
    fn a_later_call_keeps_the_value() {
        let calls = |name: &str| S::Do(Y::call(name, []));
        for name in ["call", "staticcall", "create2", "fn$g"] {
            assert_eq!(forwarded(vec![calls(name), unless_ok(vec![rejects()])], false), None, "{name}");
            assert_eq!(
                forwarded(vec![S::when(Y::call(name, []), vec![rejects()])], false),
                None,
                "{name} in a condition"
            );
            let in_an_arm = vec![S::when(Y::var("ok"), vec![calls(name)]), rejects()];
            assert_eq!(forwarded(in_an_arm, false), None, "{name} in an arm before");
            // The revert ends the function, so no call follows it.
            assert!(forwarded(vec![unless_ok(vec![rejects()]), calls(name)], false).is_some(), "{name} after");
        }
        assert!(forwarded(vec![S::Do(Y::call("sstore", [])), rejects()], false).is_some());
        assert!(forwarded(vec![S::when(immutable::read(12), vec![rejects()])], false).is_some());
    }

    #[test]
    fn a_loop_may_have_called_in_an_earlier_iteration() {
        let looped = |body| S::For { init: vec![], cond: Y::num(1), post: vec![], body };
        let last = S::Do(Y::call("call", []));
        assert_eq!(forwarded(vec![looped(vec![unless_ok(vec![rejects()]), last])], false), None);
        assert!(forwarded(vec![looped(vec![unless_ok(vec![rejects()])])], false).is_some());
    }

    #[test]
    fn any_other_use_keeps_the_value() {
        for other in [
            set("size", Y::load(Y::var("v"))),
            S::Do(Y::call("revert_with", [Y::call("slice", [Y::var("v"), Y::num(4)])])),
            set("v", Y::num(96)),
        ] {
            assert_eq!(forwarded(vec![unless_ok(vec![rejects()]), other.clone()], false), None, "{other:?}");
        }
    }

    fn sends(args: [Y; 6]) -> S {
        bind("t", Y::call("delegatecall", args))
    }

    /// `delegatecall(gas(), to, <the contents of v>, 0, 0)`
    fn sends_all(to: Y) -> S {
        sends([Y::call("gas", []), to, Y::var("v").offset(1), Y::load(Y::var("v")), Y::num(0), Y::num(0)])
    }

    /// The function's body after the pass, and whether it still reads its parameter `v`.
    fn passes_calldata(body: Vec<S>) -> (Vec<S>, bool) {
        let (params, results) = (vec!["v".to_owned()], vec![]);
        let mut func =
            Func { name: "f".to_owned(), comment: String::new(), params, results, body, owner: Origin::NOWHERE };
        let reads = forward_calldata(&mut func, Some("v"));
        (func.body, reads)
    }

    #[test]
    fn calldata_goes_to_its_one_call() {
        let copied = [
            "let calldata_v := mload(64)",
            "calldatacopy(calldata_v, 0, calldatasize())",
            "let t := delegatecall(gas(), to, calldata_v, calldatasize(), 0, 0)",
        ];
        let lines = |body: &[S]| body.iter().map(S::to_line).collect::<Vec<_>>();
        let (body, reads) = passes_calldata(vec![sends_all(Y::var("to"))]);
        assert_eq!((lines(&body), reads), (copied.map(str::to_owned).to_vec(), false));
        let bound = vec![bind("v", Y::call("whole_calldata", [])), sends_all(Y::var("to"))];
        let (params, results) = (vec![], vec![]);
        let mut func =
            Func { name: "f".to_owned(), comment: String::new(), params, results, body: bound, owner: Origin::NOWHERE };
        forward_calldata(&mut func, None);
        assert_eq!(lines(&func.body), copied);
        assert!(!passes_calldata(vec![S::Do(Y::call("log0", []))]).1, "an unused parameter");
        assert!(!passes_calldata(vec![sends_all(immutable::read(12))]).1, "an immutable target");
    }

    #[test]
    fn calldata_with_another_use_stays_a_value() {
        let size = set("size", Y::load(Y::var("v")));
        let looped = S::For { init: vec![], cond: Y::num(1), post: vec![], body: vec![sends_all(Y::var("to"))] };
        for body in [
            vec![sends_all(Y::var("to")), size],
            vec![sends_all(Y::var("to")), sends_all(Y::var("to"))],
            vec![sends_all(Y::load(Y::num(96)))],
            vec![looped],
        ] {
            assert_eq!(passes_calldata(body.clone()), (body, true));
        }
    }

    #[test]
    fn a_result_keeps_the_value() {
        // `return to.call(data);`
        let body = vec![bind("t", Y::call("return_data", [])), set("r_1", Y::var("t"))];
        let results = vec!["r_0".to_owned(), "r_1".to_owned()];
        let mut func = Func {
            name: "f".to_owned(),
            comment: String::new(),
            params: vec![],
            results,
            body: body.clone(),
            owner: Origin::NOWHERE,
        };
        forward_replies(&mut func, true);
        assert_eq!(func.body, body);
    }

    #[test]
    fn a_clause_may_read_the_reply_itself() {
        let body = vec![bind("v", Y::call("return_data", [])), rejects()];
        let mut func = Func {
            name: "f".to_owned(),
            comment: String::new(),
            params: vec![],
            results: vec![],
            body,
            owner: Origin::NOWHERE,
        };
        forward_replies(&mut func, false);
        assert_eq!(func.body, [run("revert_forward", [])]);
    }
}
