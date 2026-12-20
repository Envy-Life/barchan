//! RFC 0004: checked arithmetic across one branch.
//!
//! The two real exports in `tests/fixtures/arithmetic/` drive these tests. Every other input below is
//! **synthetic**: a named textual edit of a real export, so each failure case differs from a real one in
//! exactly the way its name says.

use std::path::Path;

use rattle_evm::artifacts;
use rattle_evm::codegen::abi::Abi;
use rattle_evm::codegen::yul;
use rattle_evm::guard::{guard_crate, manifest_entry, table_crate};
use rattle_evm::mir::analysis::{Domain, Shape, shape};
use rattle_evm::mir::export::{self, Export};
use rattle_evm::mir::interp::interpret;
use rattle_evm::mir::ir::{Function, Op, Operand, item_id};
use rattle_evm::mir::validate::{rfc0001_subset, validate};
use rattle_evm::oracle::Oracle;

const U16_MAX: u128 = 65535;

fn real(name: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/fixtures/arithmetic/real-{name}.txt"));
    std::fs::read_to_string(path).unwrap()
}

fn oracle(example: &str) -> Oracle {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("rattle/examples/{example}/ORACLE"));
    Oracle::parse(&std::fs::read_to_string(path).unwrap()).unwrap()
}

/// A synthetic edit: replaces the first `from` with `to`, which must be present, so a typo cannot silently test
/// the unedited export.
fn edited(base: &str, from: &str, to: &str) -> String {
    assert!(base.contains(from), "`{from}` is not in the export");
    base.replacen(from, to, 1)
}

/// Several edits, applied in order with `edited`.
fn edits(base: &str, pairs: &[(&str, &str)]) -> String {
    pairs.iter().fold(base.to_owned(), |text, (from, to)| edited(&text, from, to))
}

fn function(text: &str) -> Function {
    let e = export::parse(text).unwrap_or_else(|err| panic!("{err:#}"));
    let f = e.functions[0].clone();
    validate(&f).unwrap_or_else(|err| panic!("{err:#}"));
    f
}

fn yul_of(e: &Export) -> String {
    for f in &e.functions {
        validate(f).unwrap();
    }
    yul::generate(e, &Abi::of(e).unwrap())
}

#[test]
fn real_exports_are_schema_3_and_piecewise() {
    for (name, want) in [
        ("quote", Shape::Piecewise { t: 10, a: 1, m: 3, max_input: 21855 }),
        ("quote_alt", Shape::Piecewise { t: 4, a: 2, m: 2, max_input: 32771 }),
    ] {
        let e = export::parse(&real(name)).unwrap();
        assert_eq!((e.schema, e.adapter_version.as_str()), (3, "0.3.0"), "{name}");
        let f = &e.functions[0];
        validate(f).unwrap();
        assert_eq!(shape(f).unwrap(), want, "{name}");
        assert!(!rfc0001_subset(f), "{name} must stay out of the wrappers' subset");
        let abi = Abi::of(&e).unwrap();
        assert_eq!(abi.functions[0].signature(), "quote(uint16)");
        assert_eq!(abi.functions[0].selector_hex(), "0x4e8df16d");
    }
}

/// The interpreter, the independent oracle and the analysed shape agree on every input word below 2^16.
#[test]
fn every_input_agrees_with_the_oracle_and_the_shape() {
    for (name, example) in [("quote", "quote"), ("quote_alt", "quote_alt")] {
        let f = function(&real(name));
        let o = oracle(example);
        let Shape::Piecewise { t, a, m, max_input } = shape(&f).unwrap() else { panic!("{name}: not piecewise") };
        let mut returned = 0;
        for x in 0..=U16_MAX {
            let model = interpret(&f, &[x]);
            assert_eq!(model, o.eval("quote", U16_MAX, x), "{name}({x}): interpreter and oracle");
            let predicted = (x <= max_input).then(|| if x < t { x + a } else { (x - t) * m });
            assert_eq!(model, predicted, "{name}({x}): interpreter and shape");
            returned += usize::from(model.is_some());
        }
        assert_eq!(returned as u128, max_input + 1, "{name}: the admitted inputs are a prefix");
    }
}

#[test]
fn the_rfc_input_tables_hold() {
    let q = function(&real("quote"));
    for (x, want) in [(0, Some(1)), (9, Some(10)), (10, Some(0)), (11, Some(3)), (100, Some(270))] {
        assert_eq!(interpret(&q, &[x]), want, "quote({x})");
    }
    assert_eq!(interpret(&q, &[21855]), Some(65535));
    assert_eq!((interpret(&q, &[21856]), interpret(&q, &[65535])), (None, None));
    let alt = function(&real("quote_alt"));
    let got = [3, 4, 32771, 32772].map(|x| interpret(&alt, &[x]));
    assert_eq!(got, [Some(5), Some(0), Some(65534), None]);
}

/// Each mutation must be visible against the independent oracle on some input.
#[test]
fn mutations_are_detected() {
    let base = real("quote");
    let o = oracle("quote");
    let differs = |text: &str| {
        let f = function(text);
        (0..=U16_MAX).find(|x| interpret(&f, &[*x]) != o.eval("quote", U16_MAX, *x))
    };
    // `x <= 10` is `x < 11`: at 10 the low arm returns 11 instead of 0.
    let le = edited(&base, "binary lt - u16 copy 0 const u16 10", "binary lt - u16 copy 0 const u16 11");
    assert_eq!(differs(&le), Some(10));
    let wider_m = edited(&base, "copy 3 const u16 3", "copy 3 const u16 4");
    assert!(differs(&wider_m).is_some());
    assert_eq!(shape(&function(&wider_m)).unwrap().max_input(), 10 + 65535 / 4);
    // Evaluating the subtraction before the branch makes x < 10 underflow.
    let eager = edits(
        &base,
        &[
            ("ops 3 6", "ops 4 6"),
            (
                "op 1 cond copy 2 then 1 else 2",
                "op 1 assign 3 binary sub strict u16 copy 0 const u16 10\nop 2 cond copy 2 then 1 else 1",
            ),
            ("op 1.then.0", "op 2.then.0"),
            ("op 1.else.0 assign 3 binary sub strict u16 copy 0 const u16 10\n", ""),
            ("op 1.else.1", "op 2.else.0"),
            ("op 2 return", "op 3 return"),
        ],
    );
    assert_eq!(differs(&eager), Some(0));
    assert!(shape(&function(&eager)).is_err(), "an eager subtraction is outside the model");
    // `le` itself is not admitted.
    let err = validate(&export::parse(&edited(&base, "binary lt -", "binary le -")).unwrap().functions[0])
        .unwrap_err()
        .to_string();
    assert!(err.contains("binary operator `le`"), "{err}");
}

#[test]
fn malformed_schema_3_exports_are_rejected_when_read() {
    let base = real("quote");
    let counter =
        std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/real-counter.txt")).unwrap();
    let cases = [
        ("op line count", edited(&base, "ops 3 6", "ops 3 7"), "declares 7 op lines"),
        ("missing else op", edited(&base, "then 1 else 2", "then 1 else 3"), "expected 1.else.2"),
        ("extra arm op", edited(&base, "then 1 else 2", "then 1 else 1"), "expected 2, found 1.else.1"),
        ("misnumbered arm", edited(&base, "op 1.then.0", "op 1.then.1"), "expected 1.then.0"),
        ("arm keyword", edited(&base, "then 1 else 2", "then 1 otherwise 2"), "expected `else`"),
        ("arms beyond the op lines", edited(&base, "then 1 else 2", "then 1 else 4"), "more than the 4 op lines"),
        ("arm count beyond the limit", edited(&base, "then 1 else 2", "then 1 else 65537"), "more than the 65536"),
        ("cond trailing field", edited(&base, "then 1 else 2", "then 1 else 2 x"), "unexpected `x`"),
        ("schema 3 with adapter 0.2.0", edited(&base, "export 0.3.0", "export 0.2.0"), "for schema 3"),
        ("schema 2 with adapter 0.3.0", edited(&counter, "export 0.2.0", "export 0.3.0"), "for schema 2"),
        ("unknown schema", edited(&base, "rattle-evm-mir 3", "rattle-evm-mir 4"), "schema 4"),
        (
            "branch under schema 2",
            edited(&edited(&base, "rattle-evm-mir 3", "rattle-evm-mir 2"), "export 0.3.0", "export 0.2.0"),
            "`ops` takes 1 fields",
        ),
        (
            "schema 3 without a branch",
            edited(&edited(&edited(&counter, "mir 2", "mir 3"), "export 0.2.0", "export 0.3.0"), "ops 2", "ops 2 2"),
            "has no branch",
        ),
        ("trailing data", format!("{base}op 3 return copy 1\n"), "data after"),
    ];
    for (what, text, needle) in cases {
        let err = format!("{:#}", export::parse(&text).expect_err(what));
        assert!(err.contains(needle), "{what}: {err}");
    }
}

#[test]
fn unsupported_branches_are_rejected_by_validation() {
    let base = real("quote");
    let then_add = "op 1.then.0 assign 1 binary add strict u16 copy 0 const u16 1";
    // The branch without its comparison, to test what the branch itself may test.
    let no_lt = edits(
        &base,
        &[
            ("ops 3 6", "ops 2 5"),
            ("op 0 assign 2 binary lt - u16 copy 0 const u16 10\n", ""),
            ("op 1 cond", "op 0 cond"),
            ("op 1.then.0", "op 0.then.0"),
            ("op 1.else.0", "op 0.else.0"),
            ("op 1.else.1", "op 0.else.1"),
            ("op 2 return", "op 1 return"),
        ],
    );
    let cases = [
        (
            "cross-arm read",
            edited(&base, then_add, "op 1.then.0 assign 1 binary add strict u16 copy 3 const u16 1"),
            "op 1.then.0: local 3 is read before",
        ),
        (
            "join on one arm",
            edited(&base, then_add, "op 1.then.0 assign 3 binary add strict u16 copy 0 const u16 1"),
            "op 2: local 1 is read before",
        ),
        ("bool returned", edited(&base, "op 2 return copy 1", "op 2 return copy 2"), "has type bool"),
        ("constant test", edited(&no_lt, "cond copy 2", "cond const bool 1"), "branches on a constant"),
        ("integer test", edited(&no_lt, "cond copy 2", "cond copy 0"), "branches on local 0 of type u16"),
        (
            "u8 comparison",
            edited(&base, "lt - u16 copy 0 const u16 10", "lt - u8 copy 0 const u8 10"),
            "binary operator `lt` on u8",
        ),
        ("wrapping sub", edited(&base, "sub strict", "sub wrapping"), "op 1.else.0: wrapping subtraction"),
        ("wrapping mul", edited(&base, "mul strict", "mul wrapping"), "op 1.else.1: wrapping multiplication"),
        ("saturating add", edited(&base, "add strict", "add saturating"), "saturating addition"),
        ("nested branch", edited(&base, then_add, "op 1.then.0 unsupported Cond"), "statement Cond is unsupported"),
        ("return in an arm", edited(&base, then_add, "op 1.then.0 return copy 0"), "returns inside a branch"),
        ("narrowing", edited(&base, "local 3 var u16", "local 3 var u8"), "local 3 has type u8; only u16"),
        (
            "join missing on the else arm",
            edits(
                &base,
                &[("local 4 var non-null", "local 4 var u16"), ("op 1.else.1 assign 1", "op 1.else.1 assign 4")],
            ),
            "op 2: local 1 is read before",
        ),
        (
            "assigning the parameter",
            edited(&base, then_add, "op 1.then.0 assign 0 binary add strict u16 copy 0 const u16 1"),
            "assigns to parameter 0",
        ),
        (
            "two branches",
            edits(&base, &[("ops 3 6", "ops 4 7"), ("op 2 return", "op 2 cond copy 2 then 0 else 0\nop 3 return")]),
            "op 2: only one branch",
        ),
        (
            "local minus local",
            edited(&base, "sub strict u16 copy 0 const u16 10", "sub strict u16 copy 0 copy 0"),
            "subtraction of a constant from a local",
        ),
        (
            "multiplying by zero",
            edited(&base, "copy 3 const u16 3", "copy 3 const u16 0"),
            "op 1.else.1: multiplication by zero",
        ),
        (
            "a comparison that is not the test",
            edits(
                &base,
                &[
                    ("ops 3 6", "ops 3 7"),
                    ("then 1 else 2", "then 1 else 3"),
                    ("local 4 var non-null", "local 4 var bool"),
                    ("op 2 return", "op 1.else.2 assign 4 binary lt - u16 copy 3 const u16 5\nop 2 return"),
                ],
            ),
            "op 1.else.2: a comparison is supported only as the branch's test",
        ),
        (
            "constant minus local",
            edited(&base, "sub strict u16 copy 0 const u16 10", "sub strict u16 const u16 10 copy 0"),
            "subtraction of a constant from a local",
        ),
        (
            "two locals multiplied",
            edited(&base, "copy 3 const u16 3", "copy 3 copy 0"),
            "multiplication of a local and a constant",
        ),
        (
            "constant out of range",
            edited(&base, "const u16 10\nop 1 cond", "const u16 65536\nop 1 cond"),
            "does not fit in u16",
        ),
    ];
    for (what, text, needle) in cases {
        let e = export::parse(&text).unwrap_or_else(|err| panic!("{what}: {err:#}"));
        let err = validate(&e.functions[0]).expect_err(what).to_string();
        assert!(err.contains(needle) && err.starts_with("quote::quote"), "{what}: {err}");
    }
}

#[test]
fn shapes_outside_the_model_are_rejected_by_the_analysis() {
    let base = real("quote");
    let cases = [
        ("reversed comparison", edited(&base, "lt - u16 copy 0 const u16 10", "lt - u16 const u16 10 copy 0"), "op 0"),
        (
            "subtracting another constant",
            edited(&base, "sub strict u16 copy 0 const u16 10", "sub strict u16 copy 0 const u16 9"),
            "op 1.else.0",
        ),
        (
            "low arm overflows",
            edited(&base, "copy 0 const u16 1\n", "copy 0 const u16 65535\n"),
            "overflows for some x < 10",
        ),
        ("comparing with zero", edited(&base, "lt - u16 copy 0 const u16 10", "lt - u16 copy 0 const u16 0"), "op 0"),
    ];
    for (what, text, needle) in cases {
        let err = shape(&function(&text)).expect_err(what).to_string();
        assert!(err.contains(needle) && err.starts_with("quote::quote"), "{what}: {err}");
    }
}

/// The subtraction and multiplication, and their guards, run only on the high arm; the addition only on the low.
#[test]
fn the_yul_branches_and_guards_each_arm() {
    let text = yul_of(&export::parse(&real("quote")).unwrap());
    let (_, after_switch) = text.split_once("switch t_2").expect("a switch on the test");
    let (high, low) = after_switch.split_once("default {").expect("a default arm");
    for needle in [
        "if lt(p_0, 10) { revert(0, 0) }",
        "let t_3 := sub(p_0, 10)",
        "if gt(t_3, 21845) { revert(0, 0) }",
        "t_1 := mul(t_3, 3)",
    ] {
        assert!(high.contains(needle) && !low.contains(needle), "`{needle}` must be on the high arm only:\n{text}");
    }
    for needle in ["if gt(p_0, 65534) { revert(0, 0) }", "t_1 := add(p_0, 1)"] {
        assert!(low.contains(needle) && !high.contains(needle), "`{needle}` must be on the low arm only:\n{text}");
    }
    assert!(text.contains("let t_2 := lt(p_0, 10)\n") && text.contains("let t_1\n"), "{text}");
    assert!(text.contains("case 0x4e8df16d {"), "{text}");
}

#[test]
fn the_guard_crate_states_the_piecewise_contract() {
    let e = export::parse(&real("quote")).unwrap();
    let shapes: Vec<Shape> = e.functions.iter().map(|f| shape(f).unwrap()).collect();
    let g = guard_crate(&e, &shapes);
    let lib = &g.files.iter().find(|(p, _)| *p == "src/lib.rt").unwrap().1;
    for needle in [
        "pub fn admitted_quote(x: u16) -> u16",
        "requires { x ≤ 21855 }",
        "ensures { x < 10 → result ≡ x + 1 }",
        "ensures { x ≥ 10 → result ≡ (x - 10) * 3 }",
        "quote::quote(x)",
    ] {
        assert!(lib.contains(needle), "missing `{needle}` in\n{lib}");
    }
    let table = table_crate(&e, &shapes);
    let main = &table.files.iter().find(|(p, _)| *p == "src/main.rt").unwrap().1;
    assert!(main.contains("let mut x0: u16 = 0;") && main.contains("if x0 == 21855"), "{main}");
    let entry = manifest_entry(&e.functions[0], &shapes[0]);
    assert_eq!(entry["requires_max"], "21855");
    assert_eq!(entry["ensures_piecewise"]["multiplier"], "3");
    assert!(entry.get("ensures_offset").is_none());
}

/// A schema 3 export may also hold straight-line functions; each still declares its op lines.
#[test]
fn a_schema_3_export_carries_straight_line_functions() {
    let bump = format!(
        "function {} quote::bump\ngenerics 0 0\nentry start\nparams 1 u16\nresult u16\nlocals 2\nlocal 0 param u16\n\
         local 1 var u16\nops 2 2\nop 0 assign 1 binary add strict u16 copy 0 const u16 1\nop 1 return copy 1\nend\n",
        item_id(&["quote", "bump"])
    );
    let text = format!("{}{bump}", edited(&real("quote"), "functions 1", "functions 2"));
    let e = export::parse(&text).unwrap_or_else(|err| panic!("{err:#}"));
    assert_eq!(e.functions.len(), 2);
    let bump = &e.functions[1];
    validate(bump).unwrap();
    assert_eq!(shape(bump).unwrap(), Shape::Offset(Domain { max_input: 65534, offset: 1 }));
    // Schema 2's one-field `ops` line is not read inside a schema 3 export.
    let err = format!("{:#}", export::parse(&edited(&text, "ops 2 2", "ops 2")).unwrap_err());
    assert!(err.contains("`ops` takes 2 fields"), "{err}");
}

/// A u8 function stays in RFC 0001's subset: no other width may flow through a copy, constant or return.
#[test]
fn a_u8_function_keeps_its_width() {
    let counter =
        std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/counter.txt")).unwrap();
    assert!(rfc0001_subset(&export::parse(&counter).unwrap().functions[0]));
    let wide = edits(
        &counter,
        &[
            ("local 2 var u8", "local 2 var u16"),
            ("op 1 assign 2 operand copy 1", "op 1 assign 2 operand const u16 300"),
        ],
    );
    let f = &export::parse(&wide).unwrap().functions[0];
    let err = validate(f).unwrap_err().to_string();
    assert!(err.contains("op 1: constant of type u16; only u8"), "{err}");
    assert!(!rfc0001_subset(f));
}

/// A nested branch cannot be written in an export (the adapter prints it as `unsupported Cond`), but the
/// validator still refuses one built directly.
#[test]
fn a_nested_branch_is_rejected() {
    let mut f = export::parse(&real("quote")).unwrap().functions[0].clone();
    let Op::Cond { then_ops, .. } = &mut f.body[1] else { panic!("op 1 is the branch") };
    then_ops.insert(0, Op::Cond { test: Operand::Local(2), then_ops: vec![], else_ops: vec![] });
    let err = validate(&f).unwrap_err().to_string();
    assert!(err.contains("op 1.then.0: a nested branch"), "{err}");
}

/// Every strict multiplication bounds the input, including one whose result is not returned.
#[test]
fn an_unused_multiplication_still_bounds_the_input() {
    let text = edits(
        &real("quote"),
        &[
            ("ops 3 6", "ops 3 7"),
            ("then 1 else 2", "then 1 else 3"),
            ("local 4 var non-null", "local 4 var u16"),
            ("op 2 return", "op 1.else.2 assign 4 binary mul strict u16 copy 3 const u16 100\nop 2 return"),
        ],
    );
    let f = function(&text);
    let s = shape(&f).unwrap();
    assert_eq!(s.max_input(), 10 + 65535 / 100);
    for x in 0..=U16_MAX {
        assert_eq!(interpret(&f, &[x]).is_some(), x <= s.max_input(), "x = {x}");
    }
}

/// The build manifest's schema follows the export: 2 only for a pure build of a schema 2 export.
#[test]
fn the_manifest_schema_follows_the_export() {
    let quote = export::parse(&real("quote")).unwrap();
    let counter = export::parse(
        &std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/real-counter.txt"))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(artifacts::manifest_schema(&quote, false), artifacts::SCHEMA_WRAPPED);
    assert_eq!(artifacts::manifest_schema(&counter, false), artifacts::SCHEMA);
    assert_eq!(artifacts::manifest_schema(&counter, true), artifacts::SCHEMA_WRAPPED);
}
