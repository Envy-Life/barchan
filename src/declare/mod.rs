//! RFC 0017: a contract plan written as named declarations, from `CONTRACT` beside the crate's `BUILD.bazel`.
//!
//! The file lowers to the same `contract::Plan` that an `EVM.json` version 2 file parses to, so both spellings
//! of one contract produce the same ABI, Yul and bytecode. Names replace the plan's numbered values: an input is
//! named by its parameter, and a `let` names a read or a call's results. Each statement is one plan step, in
//! document order, so the step numbers match a hand-written plan with the same steps.
//!
//! ```text
//! # The fixed-supply token's interface; `#` starts a comment.
//! item spend(uint256, uint256) -> (uint256)
//! storage supply: uint256 @ 0
//! storage balances: address => uint256 @ 1
//! event Transfer(from: address indexed, to: address indexed, value: uint256)
//!
//! constructor(holder: address, amount: uint256) {
//!     require holder != 0
//!     supply = amount
//!     balances[holder] = amount
//!     emit Transfer(0, holder, amount)
//! }
//!
//! view balanceOf(owner: address) -> (uint256) {
//!     let b = balances[owner]
//!     return b
//! }
//! ```
//!
//! A statement is `let x = field[k]…` (a read), `let (a, b) = item(…)` or `item(…)` (a call; `_` drops a
//! result), `field[k]… = v` (a write), `require c`, `if c { … } else { … }`, `emit Event(…)`, or a final
//! `return …` in an endpoint. A condition is `a == b`, `a != b` or `iszero(a)`. A value is a name, `caller`,
//! a decimal, a 40-digit `0x` address, `true` or `false`; a literal takes its type from where it is used.
//! Names bound in an arm end with it. Items, fields and events share one namespace, and a local or parameter
//! may not reuse any of their names or another visible local. Endpoints have their own namespace, since only
//! the ABI names them, so an endpoint may share its item's name. An event's field names are labels for the
//! reader, distinct within the event, and nothing refers to them. An endpoint's mutability must cover its
//! effects, as `codegen::plan` requires: `pure` reads no state and no caller, and `view` writes nothing.
//!
//! RFC 0018 adds external calls. `extern transfer(to: address, value: uint256) -> (bool)` declares the
//! signature of another contract's function; the selector is derived from `transfer(address,uint256)`. Its
//! parameters and results are `address`, `uint256` or `bool`, and `-> …` may be omitted when it returns nothing.
//! An extern shares the namespace of items, fields and events, and may not share an endpoint's name. A call is
//! `let (a, b) = target.name(…)`, `let x = target.name(…)`, or a bare `target.name(…)` for an extern that returns
//! nothing, where `target` is an address value. It checks arity and types like an item call, and binds one name
//! per declared result: neither a bare call nor `_` may drop a result, which could be a `false` that nothing
//! checks.
//! The value `this` is the contract's own address. Only a `nonpayable` endpoint or the constructor may call out,
//! and a `pure` endpoint may not read `this`.
//!
//! ```text
//! extern transferFrom(from: address, to: address, value: uint256) -> (bool)
//! storage token: address @ 0
//!
//! nonpayable deposit(amount: uint256) {
//!     let t = token
//!     let ok = t.transferFrom(caller, this, amount)
//!     require ok == true
//! }
//! ```

mod resolve;
mod syntax;

use std::fmt;

use anyhow::Result;

use crate::contract::Plan;

/// The declarations' file name, in the crate's directory.
pub const FILE: &str = "CONTRACT";

/// A line and column in the file, both from 1.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Pos {
    line: usize,
    col: usize,
}

impl fmt::Display for Pos {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

/// Parses and resolves a whole `CONTRACT` file. Errors start with the line and column of the offending token
/// and, for a conflict, name where the other declaration is.
pub fn parse(text: &str) -> Result<Plan> {
    resolve::resolve(syntax::parse(text)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codegen::abi::AbiType;
    use crate::contract::{Condition, PlanValue, Step};

    const GOOD: &str = "\
item spend(uint256, uint256) -> (uint256)
storage supply: uint256 @ 0
storage balances: address => uint256 @ 1
event Transfer(from: address indexed, to: address indexed, value: uint256)

constructor(holder: address, amount: uint256) {
    require holder != 0
    supply = amount
    balances[holder] = amount
    emit Transfer(0, holder, amount)
}

nonpayable burn(amount: uint256) -> (bool) {
    let own = balances[caller]
    if caller == 0x00000000000000000000000000000000000000ff {
        let rest = spend(own, amount)
        balances[caller] = rest
    } else {
        spend(own, amount)
    }
    emit Transfer(caller, 0, amount)
    return true
}
";

    fn value(text: &str) -> PlanValue {
        PlanValue::parse(text).unwrap()
    }

    #[test]
    fn statements_lower_to_numbered_steps() {
        let plan = parse(GOOD).unwrap();
        let burn = &plan.endpoints[0];
        assert_eq!(burn.inputs, [AbiType::Uint256]);
        assert_eq!(burn.returns, [value("const.bool.1")]);
        let read = Step::Read { field: "balances".into(), keys: vec![PlanValue::Caller] };
        let spend = |args: [&str; 2]| Step::Call { item: "spend".into(), args: args.map(value).to_vec() };
        let branch = Step::Branch {
            condition: Condition::Eq(PlanValue::Caller, value("const.address.255")),
            then_steps: vec![
                spend(["step.0.0", "arg.0"]),
                Step::Write { field: "balances".into(), keys: vec![PlanValue::Caller], value: value("step.2.0") },
            ],
            else_steps: vec![spend(["step.0.0", "arg.0"])],
        };
        let emit = Step::Emit {
            event: "Transfer".into(),
            args: vec![PlanValue::Caller, value("const.address.0"), value("arg.0")],
        };
        assert_eq!(burn.steps, [read, branch, emit]);
        let constructor = plan.constructor.unwrap();
        assert_eq!(constructor.inputs, [AbiType::Address, AbiType::Uint256]);
        assert_eq!(constructor.steps[0], Step::Require(Condition::Ne(value("arg.0"), value("const.address.0"))));
    }

    /// Each edit of `GOOD` must fail with a diagnostic that names the position and the conflict.
    #[test]
    fn bad_declarations_name_the_conflict() {
        let cases = [
            (
                "storage supply: uint256 @ 0",
                "storage spend: uint256 @ 0",
                "2:9: duplicate name `spend`: already declared at 1:6 as an item",
            ),
            (
                "storage balances: address => uint256 @ 1",
                "storage balances: address => uint256 @ 0",
                "3:9: field `balances` reuses root 0 of `supply`, declared at 2:9",
            ),
            ("value: uint256)", "from: uint256)", "4:60: duplicate field `from` of event `Transfer`: already at 4:16"),
            (
                "burn(amount: uint256)",
                "burn(amount: uint256, amount: address)",
                "13:34: duplicate name `amount`: already a parameter at 13:17",
            ),
            (
                "burn(amount: uint256)",
                "burn(supply: uint256)",
                "13:17: duplicate name `supply`: already declared at 2:9 as a storage field",
            ),
            ("let rest = spend", "let own = spend", "16:13: duplicate name `own`: already bound at 14:9"),
            ("let own = balances[caller]", "let own = balance[caller]", "14:15: unknown storage field `balance`"),
            (
                "let own = balances[caller]",
                "let own = spend[caller]",
                "14:15: `spend` is an item (declared at 1:6), not a storage field",
            ),
            ("let own = balances[caller]", "let own = balances", "14:15: `balances` takes 1 key, found 0"),
            (
                "emit Transfer(caller, 0, amount)",
                "emit Transferred(caller, 0, amount)",
                "21:10: unknown event `Transferred`",
            ),
            (
                "emit Transfer(caller, 0, amount)",
                "emit Transfer(caller, amount)",
                "21:10: `Transfer` has 3 fields, found 2 values",
            ),
            ("emit Transfer(caller, 0, amount)", "emit Transfer(caller, rest, amount)", "21:27: unknown name `rest`"),
            (
                "emit Transfer(caller, 0, amount)",
                "emit Transfer(caller, supply, amount)",
                "`supply` is a storage field; read it",
            ),
            (
                "        spend(own, amount)\n    }",
                "        spend(own)\n    }",
                "19:9: `spend` takes 2 arguments, found 1",
            ),
            ("let rest = spend", "let (rest, more) = spend", "16:28: `spend` returns 1 value, but the `let` binds 2"),
            ("if caller == 0x", "if 1 == 0x", "15:8: the type of this comparison is ambiguous"),
            ("if caller == 0x", "if iszero(0) {} if caller == 0x", "15:15: the type of this constant is ambiguous"),
            ("if caller == 0x", "if own == 0x", "15:15: a 0x literal is a 40-digit address"),
            ("if caller == 0x", "if own == caller {} if caller == 0x", "15:15: compares uint256 with address"),
            ("balances[caller] = rest", "balances[caller] = true", "17:28: expected uint256, found a bool"),
            ("balances[caller] = rest", "balances[rest] = rest", "17:18: expected address, found uint256 `rest`"),
            (
                "require holder != 0",
                "require holder != 1461501637330902918203684832716283019655932542976",
                "does not fit in address",
            ),
            ("    return true\n", "", "13:12: the endpoint declares 1 output but does not end with `return`"),
            (
                "    return true\n",
                "    return true, true\n",
                "22:5: returns 2 values, but the endpoint declares 1 output",
            ),
            (
                "    emit Transfer(caller, 0, amount)\n    return true",
                "    return true\n    emit Transfer(caller, 0, amount)",
                "21:5: `return` must be the endpoint's last statement",
            ),
            (
                "        spend(own, amount)\n    }\n",
                "        spend(own, amount)\n    }\n    burn(own, amount)\n",
                "21:5: unknown item `burn`",
            ),
            (
                "    emit Transfer(caller, 0, amount)\n    return",
                "    balances[caller] = rest\n    return",
                "21:24: unknown name `rest`",
            ),
            (
                "constructor(holder",
                "constructor() {}\nconstructor(holder",
                "7:1: a second constructor; the first is at 6:1",
            ),
            ("item spend", "item let", "1:6: `let` is a keyword, not an item name"),
            ("storage supply", "storage uint64", "2:9: `uint64` is a type name, not a field name"),
            (
                "burn(amount: uint256)",
                "burn(address: uint256)",
                "13:17: `address` is a type name, not a parameter name",
            ),
            ("@ 0", "@ 00", "2:27: root `00`"),
            ("storage supply: uint256", "storage supply: uint8", "2:17: unknown type `uint8`"),
            (
                "storage balances: address => uint256",
                "storage balances: uint256 => uint256",
                "3:9: uint256 keys are unsupported",
            ),
            ("require holder != 0", "require holder < 0", "7:20: unexpected character `<`"),
            ("require holder != 0", "require holder != 0abc", "7:23: `0abc` is not a decimal"),
            ("nonpayable burn", "payable burn", "13:1: expected a declaration"),
            ("nonpayable burn", "view burn", "13:6: `burn` is view but writes state or emits"),
            ("nonpayable burn", "pure burn", "13:6: `burn` is pure but reads or changes state or the caller"),
            ("burn(amount: uint256)", "burn(_: uint256)", "13:17: `_` is a keyword, not a parameter name"),
            ("require holder != 0", "require holder != 1_000", "7:23: `1_000` is not a decimal"),
            ("balances[caller] = rest", "own = rest", "17:9: `own` is a local value, not a storage field"),
            (
                "constructor(holder",
                "view burn() {}\nconstructor(holder",
                "14:12: duplicate endpoint `burn`: already declared at 6:6",
            ),
            ("        spend(own, amount)\n    }", "        spnd(own, amount)\n    }", "19:9: unknown item `spnd`"),
            (
                "        spend(own, amount)\n    }",
                "        supply(own, amount)\n    }",
                "19:9: `supply` is a storage field (declared at 2:9), not an item",
            ),
            ("    return true\n", "    return\n", "22:5: returns 0 values, but the endpoint declares 1 output"),
            ("    require holder != 0", "    return 1\n    require holder != 0", "7:5: a constructor returns nothing"),
            (
                "    emit Transfer(caller, 0, amount)\n    return true",
                "    return\n    emit Transfer(caller, 0, amount)\n    return true",
                "21:5: `return` must be the endpoint's last statement",
            ),
            ("    require holder != 0", "    return\n    require holder != 0", "7:5: a constructor returns nothing"),
        ];
        assert_edits_fail(GOOD, &cases);
    }

    /// Each `(from, to, needle)` replaces `from`, which must occur once in `base`, by `to`; parsing the result
    /// must fail with an error that contains `needle`. Reports every case that does not.
    fn assert_edits_fail(base: &str, cases: &[(&str, &str, &str)]) {
        let mut wrong = vec![];
        for (from, to, needle) in cases {
            assert_eq!(base.matches(from).count(), 1, "`{from}` must occur once");
            match parse(&base.replacen(from, to, 1)) {
                Ok(_) => wrong.push(format!("{needle}\n  parsed")),
                Err(e) if !format!("{e:#}").contains(needle) => wrong.push(format!("{needle}\n  got: {e:#}")),
                Err(_) => {}
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }

    /// Only the ABI names an endpoint, so it may share its item's name, and a bare `return` ends a body.
    #[test]
    fn endpoints_have_their_own_namespace() {
        let text = format!(
            "{GOOD}pure spend(a: uint256, b: uint256) -> (uint256) {{\n    let burn = spend(a, b)\n    return burn\n}}\nnonpayable noop() {{\n    return\n}}\n"
        );
        let plan = parse(&text).unwrap();
        let names: Vec<&str> = plan.endpoints.iter().map(|e| e.name.as_str()).collect();
        assert_eq!(names, ["burn", "spend", "noop"]);
        assert_eq!(
            plan.endpoints[1].steps,
            [Step::Call { item: "spend".into(), args: vec![value("arg.0"), value("arg.1")] }]
        );
        assert_eq!(plan.endpoints[2].steps, []);
    }

    /// RFC 0017: a `uint64` is a plan type like any other, bound to one limb of the item it is passed to.
    #[test]
    fn a_uint64_parameter_is_declared() {
        let plan = parse(
            "item div_words(uint256, uint64) -> (uint256)\npure div(a: uint256, d: uint64) -> (uint256) {\n    let q = div_words(a, d)\n    return q\n}\n",
        )
        .unwrap();
        let d = AbiType::Int(crate::mir::ir::IntTy::U64);
        assert_eq!(plan.items[0].params, [AbiType::Uint256, d]);
        assert_eq!(plan.endpoints[0].inputs, [AbiType::Uint256, d]);
        assert_eq!(
            plan.endpoints[0].steps,
            [Step::Call { item: "div_words".into(), args: vec![value("arg.0"), value("arg.1")] }]
        );
        // A word is not a `uint64`: the argument's type must match the item's.
        let err = parse(
            "item f(uint256, uint64) -> (uint256)\npure g(a: uint256) -> (uint256) {\n    let q = f(a, a)\n    return q\n}\n",
        );
        let err = err.unwrap_err().to_string();
        assert!(err.contains("uint64"), "{err}");
    }

    /// RFC 0018: a token pull, written as the pool will write it.
    const EXTERNAL: &str = "\
extern transfer(to: address, value: uint256) -> (bool)
extern transferFrom(from: address, to: address, value: uint256) -> (bool)
extern quote() -> (uint256, address)
extern ping()
storage token: address @ 0

nonpayable pull(amount: uint256) -> (bool) {
    let t = token
    let ok = t.transferFrom(caller, this, amount)
    require ok == true
    let (q, who) = t.quote()
    t.ping()
    let sent = t.transfer(who, q)
    return ok
}

view me() -> (address) {
    return this
}
";

    #[test]
    fn external_calls_lower_to_steps() {
        let plan = parse(EXTERNAL).unwrap();
        let names: Vec<&str> = plan.externs.iter().map(|x| x.name.as_str()).collect();
        assert_eq!(names, ["transfer", "transferFrom", "quote", "ping"]);
        assert_eq!(plan.externs[2].results, [AbiType::Uint256, AbiType::Address]);
        assert_eq!(plan.externs[3].signature(), "ping()");
        let call = |name: &str, args: &[&str]| Step::Extern {
            name: name.into(),
            target: value("step.0.0"),
            args: args.iter().map(|a| value(a)).collect(),
        };
        let pull = &plan.endpoints[0];
        assert_eq!(
            pull.steps,
            [
                Step::Read { field: "token".into(), keys: vec![] },
                call("transferFrom", &["caller", "this", "arg.0"]),
                Step::Require(Condition::Eq(value("step.1.0"), value("const.bool.1"))),
                call("quote", &[]),
                call("ping", &[]),
                call("transfer", &["step.3.1", "step.3.0"]),
            ]
        );
        assert_eq!(pull.returns, [value("step.1.0")]);
        assert_eq!(plan.endpoints[1].returns, [PlanValue::This]);
        let effects = pull.effects();
        assert!(effects.calls && effects.reads_this && !effects.writes);
    }

    /// Each edit of `EXTERNAL` must fail with a diagnostic that names the position and the declaration.
    #[test]
    fn bad_external_calls_name_the_extern() {
        let cases = [
            ("t.transferFrom(", "t.transferForm(", "9:16: unknown extern `transferForm`"),
            (
                "t.transferFrom(caller, this, amount)",
                "t.transferFrom(caller, amount)",
                "9:16: extern `transferFrom` (declared at 2:8) takes 3 arguments, found 2",
            ),
            (
                "t.transferFrom(caller, this, amount)",
                "t.transferFrom(caller, amount, amount)",
                "9:37: expected address, found uint256 `amount`, as argument 2 of extern `transferFrom` (declared at 2:8)",
            ),
            (
                "t.transferFrom(caller, this, amount)",
                "t.transferFrom(caller, this, true)",
                "9:43: expected uint256, found a bool, as argument 3 of extern `transferFrom`",
            ),
            (
                "let (q, who) = t.quote()",
                "let q = t.quote()",
                "11:15: extern `quote` (declared at 3:8) returns 2 values, but the `let` binds 1",
            ),
            ("    t.ping()", "    let x = t.ping()", "12:15: extern `ping` (declared at 4:8) returns 0 values"),
            ("    return ok", "    return q", "14:12: expected bool, found uint256 `q`"),
            (
                "let sent = t.transfer(who, q)",
                "let sent = t.transfer(q, who)",
                "13:27: expected address, found uint256 `q`",
            ),
            // A dropped result could be an unchecked `false`, so an extern's results must all be bound.
            (
                "let sent = t.transfer(who, q)",
                "t.transfer(who, q)",
                "13:7: a bare call discards what extern `transfer` (declared at 1:8) returns; bind every result and \
                 check it, as in `let ok = t.transfer(…)` then `require ok == true`",
            ),
            (
                "let sent = t.transfer(who, q)",
                "let _ = t.transfer(who, q)",
                "13:15: `_` discards what extern `transfer`",
            ),
            ("let (q, who) = t.quote()", "let (q, _) = t.quote()", "11:20: `_` discards what extern `quote`"),
            ("let (q, who) = t.quote()", "let (_, who) = t.quote()", "11:22: `_` discards what extern `quote`"),
            (
                "let ok = t.transferFrom",
                "let ok = amount.transferFrom",
                "9:14: the target of `.transferFrom` must be an address, found uint256 `amount`",
            ),
            ("let ok = t.transferFrom", "let ok = ok.transferFrom", "9:14: unknown name `ok`"),
            (
                "extern ping()",
                "extern ping()\nextern ping()",
                "5:8: duplicate name `ping`: already declared at 4:8 as an extern",
            ),
            (
                "extern ping()",
                "extern ping()\nitem ping() -> (bool)",
                "5:6: duplicate name `ping`: already declared at 4:8 as an extern",
            ),
            ("extern ping()", "extern token()", "5:9: duplicate name `token`: already declared at 4:8 as an extern"),
            ("view me()", "view ping()", "17:6: duplicate name `ping`: already declared at 4:8 as an extern"),
            (
                "    return this\n}\n",
                "    return this\n}\nextern me()\n",
                "20:8: duplicate name `me`: already declared at 17:6 as an endpoint",
            ),
            ("extern ping()", "extern ping(n: uint64)", "4:8: extern `ping` uses uint64"),
            (
                "extern ping()",
                "extern ping(a: bool, a: bool)",
                "4:22: duplicate parameter `a` of extern `ping`: already at 4:13",
            ),
            ("view me()", "pure me()", "18:12: `me` is pure but reads `this`"),
            ("nonpayable pull", "view pull", "9:16: `pull` is view but calls extern `transferFrom`"),
            ("nonpayable pull", "pure pull", "9:16: `pull` is pure but calls extern `transferFrom`"),
            ("    t.ping()", "    ping()", "12:5: `ping` is an extern (declared at 4:8), not an item"),
            ("    return ok", "    return transfer", "14:12: `transfer` is an extern (declared at 1:8), not a value"),
            ("let t = token", "let this = token", "8:9: `this` is a keyword, not a binding name"),
            (
                "pull(amount: uint256)",
                "pull(transfer: uint256)",
                "7:17: duplicate name `transfer`: already declared at 1:8 as an extern",
            ),
            ("    t.ping()", "    t.ping", "13:5: expected `(`"),
        ];
        assert_edits_fail(EXTERNAL, &cases);
    }

    /// The constructor may call another contract and read `this`; it has no mutability to exceed.
    #[test]
    fn a_constructor_may_call_out() {
        let text = EXTERNAL.replace(
            "view me()",
            "constructor(t: address) {\n    let ok = t.transfer(this, 1)\n    require ok == true\n}\nview me()",
        );
        let plan = parse(&text).unwrap();
        let steps = &plan.constructor.unwrap().steps;
        assert_eq!(
            steps[0],
            Step::Extern {
                name: "transfer".into(),
                target: value("arg.0"),
                args: vec![PlanValue::This, value("const.uint256.1")]
            }
        );
    }

    #[test]
    fn a_contract_needs_an_endpoint() {
        let err = parse("item spend(uint256, uint256) -> (uint256)\n").unwrap_err().to_string();
        assert!(err.contains("at least one endpoint"), "{err}");
    }
}
