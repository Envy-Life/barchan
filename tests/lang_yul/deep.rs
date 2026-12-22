//! Programs whose stack solc could not lay out, and items with more limbs than the stack holds.

use std::fmt::Write;

use num_bigint::BigUint;

use barchan::mir::export::{self, Export};
use barchan::mir::ir::item_id;

use crate::lang_common::Expect;
use crate::{Case, Suite, big, returns};

/// Each failed in one profile before lowering allowed for solc's layout. All but the first are random programs,
/// shortened until no line could go.
pub const PROGRAMS: [(&str, &str); 4] = [
    ("a function on a call cycle", include_str!("deep/cycle.barchan")),
    ("copies and literals beside deep operands", include_str!("deep/nested.barchan")),
    ("functions that solc inlines", include_str!("deep/inlined.barchan")),
    // This one failed only while such a function stayed whole.
    ("many pointers used twice", include_str!("deep/shared.barchan")),
];

/// The Rattle function `many`, which adds the low limbs of `words` words and their high limbs. Written by hand in the
/// format of the exporter, since no example has this many parameters.
fn wide_export(words: usize) -> Export {
    let limbs = 2 * words;
    let mut text = "barchan-mir 4\nadapter barchan-export 0.4.0\ncompiler 178810e5606b0129\n\
        limits max-type-depth 128\ncrate many\ntarget //examples/many:many\nfunctions 1\n"
        .to_owned();
    let id = |name: &str| item_id(&["many".to_owned(), name.to_owned()]);
    let mut function = |name: &str, locals: &[&str], ops: &[String]| {
        writeln!(text, "function {} many::{name}\ngenerics 0 2\nterms 2\nterm 0 type u128", id(name)).unwrap();
        writeln!(text, "term 1 tuple 2 0 0\nentry start\nparams {limbs}{}", " u128".repeat(limbs)).unwrap();
        writeln!(text, "result term.1\nlocals {}", limbs + locals.len()).unwrap();
        (0..limbs).for_each(|i| writeln!(text, "local {i} param u128").unwrap());
        locals.iter().enumerate().for_each(|(i, ty)| writeln!(text, "local {} var {ty}", limbs + i).unwrap());
        writeln!(text, "ops {} {}", ops.len(), ops.len()).unwrap();
        ops.iter().enumerate().for_each(|(i, op)| writeln!(text, "op {i} {op}").unwrap());
        writeln!(text, "end").unwrap();
    };

    // Local `limbs` is the result. Each later one adds limb `i` to the sum of the limbs like it before.
    let sum = |i: usize| if i < 2 { i } else { limbs + i - 1 };
    let mut ops: Vec<String> =
        (2..limbs).map(|i| format!("assign {} binary add strict u128 copy {} copy {i}", sum(i), sum(i - 2))).collect();
    ops.push(format!("assign {limbs} construct term.1 0 2 copy {} copy {}", sum(limbs - 2), sum(limbs - 1)));
    ops.push(format!("return copy {limbs}"));
    let mut locals = vec!["u128"; limbs - 1];
    locals[0] = "term.1";
    function("many", &locals, &ops);

    export::parse(&text).unwrap_or_else(|e| panic!("{e:#}\n{text}"))
}

/// Calls of an item with `words` words, and the export behind it.
pub fn wide_items(words: usize) -> (Suite, Export) {
    let types = vec!["uint256"; words].join(", ");
    let args: Vec<String> = (0..words).map(|i| format!("a + {i}")).collect();
    let args = args.join(", ");
    let source = format!(
        "item many({types}) -> (uint256);\ncontract Wide {{\n    \
         fn once(a: uint256) external pure -> uint256 {{ return many({args}); }}\n    \
         fn twice(a: uint256, b: uint256) external pure -> uint256 {{ return b - many({args}) + many({args}); }}\n}}\n"
    );
    let a = (BigUint::from(7u8) << 128u32) + 5u8;
    let sum = &a * words + words * (words - 1) / 2;
    let most = BigUint::from(1u8) << 255u32;
    let cases = vec![
        Case::new("once(uint256)", std::slice::from_ref(&a), returns(std::slice::from_ref(&sum))),
        // The high limbs do not fit one.
        Case::new("once(uint256)", std::slice::from_ref(&most), Expect::Rejects),
        // The first call stays below the subtraction.
        Case::new("twice(uint256,uint256)", &[a.clone(), &sum + big(9)], returns(&[&sum + big(9)])),
        Case::new("twice(uint256,uint256)", &[a, big(9)], Expect::Panics(0x11)),
    ];
    (Suite { source, cases }, wide_export(words))
}
