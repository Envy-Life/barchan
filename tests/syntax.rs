//! RFC 0031: the span-preserving Rattle reader, on every published example and on text it must survive.

use std::fs;
use std::path::Path;

use barchan::syntax::{BinaryOp, ClauseKind, Expr, ExprKind, FnItem, ItemKind, LineIndex, StmtKind, parse};

fn functions(text: &str) -> Vec<FnItem> {
    let items = parse(text);
    assert!(!items.iter().any(|i| matches!(i.kind, ItemKind::Other { .. })), "{text}");
    items
        .into_iter()
        .filter_map(|i| match i.kind {
            ItemKind::Fn(f) => Some(f),
            _ => None,
        })
        .collect()
}

fn tail(text: &str) -> Expr {
    let body = functions(text).remove(0).body.expect("a body");
    *body.tail.expect("a tail expression")
}

fn has_unknown(e: &Expr) -> bool {
    let block = |b: &barchan::syntax::Block| {
        b.tail.as_deref().is_some_and(has_unknown)
            || b.stmts.iter().any(|s| match &s.kind {
                StmtKind::Let { value, .. } => value.as_ref().is_some_and(has_unknown),
                StmtKind::Expr(e) => has_unknown(e),
                StmtKind::Macro { .. } => false,
            })
    };
    match &e.kind {
        ExprKind::Unknown => true,
        ExprKind::Binary { lhs, rhs, .. } => has_unknown(lhs) || has_unknown(rhs),
        ExprKind::Call { args, .. } | ExprKind::Tuple(args) => args.iter().any(has_unknown),
        ExprKind::If { test, then_block, else_branch } => {
            has_unknown(test) || block(then_block) || else_branch.as_deref().is_some_and(has_unknown)
        }
        ExprKind::Field { base, .. } => has_unknown(base),
        ExprKind::Block(b) => block(b),
        ExprKind::Return(v) => v.as_deref().is_some_and(has_unknown),
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Path(_) => false,
    }
}

#[test]
fn every_published_example_parses_completely() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("rattle/examples");
    let mut seen = 0;
    for entry in fs::read_dir(root).unwrap() {
        let path = entry.unwrap().path().join("src/lib.rt");
        let Ok(text) = fs::read_to_string(&path) else { continue };
        for f in functions(&text) {
            let body = f.body.expect("a body");
            let whole = Expr { span: body.span, kind: ExprKind::Block(body) };
            assert!(!has_unknown(&whole), "{}: {}", path.display(), f.name.text);
            seen += 1;
        }
    }
    assert!(seen > 30, "only {seen} functions");
}

#[test]
fn spans_name_the_exact_text() {
    let text = "/// Adds two.\n#[total]\npub fn step(x: u8) -> u8\n    requires { x < 254 }\n    ensures { result ≡ x + 1 }\n{\n    x + 2\n}\n";
    let items = parse(text);
    assert_eq!(items[0].docs, ["Adds two."]);
    assert!(items[0].public);
    let f = &functions(text)[0];
    assert_eq!(f.signature.text(text), "fn step(x: u8) -> u8");
    assert_eq!(f.params[0].ty.text(text), "u8");
    let clauses: Vec<_> = f.clauses.iter().map(|c| (c.kind, c.proposition.text(text))).collect();
    assert_eq!(clauses, [(ClauseKind::Requires, "x < 254"), (ClauseKind::Ensures, "result ≡ x + 1")]);
    assert_eq!(tail(text).span.text(text), "x + 2");
}

#[test]
fn operators_group_as_in_rust() {
    let text = "fn f(a: u8, b: u8) -> bool { (a + b * 2) % 7 < 3 | 1 }";
    let ExprKind::Binary { op, lhs, rhs, .. } = tail(text).kind else { panic!("a comparison") };
    assert_eq!((op, lhs.span.text(text), rhs.span.text(text)), (BinaryOp::Lt, "(a + b * 2) % 7", "3 | 1"));
    // Same level: left to right.
    let text = "fn f(a: u8) -> u8 { a - 1 - 2 }";
    let ExprKind::Binary { lhs, .. } = tail(text).kind else { panic!("a difference") };
    assert_eq!(lhs.span.text(text), "a - 1");
}

/// As in Rust, and Rattle reads the first as a division of `1 + x`.
#[test]
fn a_statement_ends_at_its_brace() {
    let text = "fn f(x: u8) -> u8 { if x < 3 { return 3; } (1 + x) / 2 }";
    assert_eq!(tail(text).span.text(text), "(1 + x) / 2");
    let text = "fn f(x: u8) -> u8 { { g(x); } (1 + x, 2).0 }";
    assert_eq!(tail(text).span.text(text), "(1 + x, 2).0");
    for loops in ["match x { 0 => {} _ => {} }", "while x < 1 { g(); }", "for i in 0..x { g(); }", "loop { break; }"] {
        for value in ["(x + 2)", "x + 1"] {
            let text = format!("fn f(x: u8) -> u8 {{ {loops} {value} }}");
            assert_eq!(tail(&text).span.text(&text), value);
        }
    }
    let text = "fn f(x: u8) -> u8 { { (x, 1) }.0 + 2 }";
    assert!(matches!(tail(text).kind, ExprKind::Binary { op: BinaryOp::Add, .. }));
    // Elsewhere the value goes on.
    let text = "fn f(x: u8) -> u8 { let y = if x < 3 { 1 } else { 2 } + 1; y }";
    let block = functions(text)[0].body.clone().unwrap();
    let StmtKind::Let { value: Some(value), .. } = &block.stmts[0].kind else { panic!("a let") };
    assert!(matches!(value.kind, ExprKind::Binary { op: BinaryOp::Add, .. }));
}

#[test]
fn modules_and_imports_are_items() {
    let text = "mod fees;\nuse fees::{scale, round as r};\nuse lib::math;\nmod inner { pub fn scale(x: u8) -> u8 { fees::scale(x) } }\n";
    let items = parse(text);
    let uses: Vec<(String, String)> = items
        .iter()
        .filter_map(|i| match &i.kind {
            ItemKind::Use { path, alias } => {
                let path: Vec<&str> = path.iter().map(|n| n.text.as_str()).collect();
                Some((path.join("::"), alias.text.clone()))
            }
            _ => None,
        })
        .collect();
    let expected = [("fees::scale", "scale"), ("fees::round", "r"), ("lib::math", "math")];
    assert_eq!(uses, expected.map(|(p, a)| (p.to_owned(), a.to_owned())));
    let ItemKind::Mod { items: Some(items), .. } = &items[4].kind else { panic!("an inline module") };
    assert!(matches!(&items[0].kind, ItemKind::Fn(f) if f.name.text == "scale"));
}

#[test]
fn a_broken_item_does_not_hide_the_next() {
    for broken in ["fn bad(x: u8 -> u8 { x }", "fn bad(x: u8) -> u8 { x + }", "}", ")", "fn"] {
        let items = parse(&format!("{broken}\n\npub fn good(x: u8) -> u8 {{ x }}\n"));
        assert!(matches!(items[0].kind, ItemKind::Other { .. }), "{broken}");
        let good = items.iter().any(|i| matches!(&i.kind, ItemKind::Fn(f) if f.name.text == "good"));
        assert!(good, "{broken}: {items:?}");
    }
}

#[test]
fn unmodelled_forms_are_unknown_and_deep_nesting_is_an_error() {
    for form in ["x as u16", "-x", "a[0]", "match x { _ => 1 }", "f(x)(y)", "x.m()", "S { a: 1 }", "'c'"] {
        assert!(has_unknown(&tail(&format!("fn f() {{ {form} }}"))), "{form}");
    }
    let deep = format!("fn f() {{ {}1{} }}", "(".repeat(100_000), ")".repeat(100_000));
    assert!(matches!(parse(&deep)[0].kind, ItemKind::Other { .. }));
}

/// A chain nests to the left although its text does not, so each link counts as a level. The stack is a test thread's.
#[test]
fn a_long_chain_is_an_error() {
    for (first, link) in [("1", " + 1"), ("x", ".y"), ("(x", " + 1) + (1")] {
        let chain = |links: usize| {
            let close = if first.starts_with('(') { ")" } else { "" };
            format!("fn f() {{ {first}{}{close} }}\nfn good() {{ 1 }}\n", link.repeat(links))
        };
        assert!(!has_unknown(&tail(&chain(200))), "{link}");
        let long = parse(&chain(150_000));
        assert!(matches!(long[0].kind, ItemKind::Other { .. }), "{link}");
        assert!(matches!(&long[1].kind, ItemKind::Fn(f) if f.name.text == "good"), "{link}");
    }
    // Chains inside chains add up.
    let deep = (0..100).fold("1".to_owned(), |inner, _| format!("({inner}{})", " + 1".repeat(400)));
    assert!(matches!(parse(&format!("fn f() {{ {deep} }}"))[0].kind, ItemKind::Other { .. }));
}

#[test]
fn columns_count_characters_or_utf16_units() {
    let text = "a\n≡𝟙b\n";
    let index = LineIndex::new(text);
    let b = text.find('b').unwrap();
    assert_eq!(index.line_column(b), (2, 3));
    assert_eq!(index.utf16_position(b), (1, 3));
    assert_eq!(index.offset(2, 3), Some(b));
    assert_eq!(index.offset_utf16(1, 3), Some(b));
    assert_eq!(index.offset(2, 99), Some(b + 1));
    assert_eq!(index.offset(9, 1), None);
}

#[test]
fn a_clause_may_have_a_name() {
    let text = "fn f(x: u8) -> u8\n    requires small { x < 9 }\n    requires { x < 8 }\n    ensures sum { result ≡ x }\n{\n    x\n}\n";
    let f = &functions(text)[0];
    let named: Vec<_> =
        f.clauses.iter().map(|c| (c.name.as_ref().map(|n| n.text.as_str()), c.proposition.text(text))).collect();
    assert_eq!(named, [(Some("small"), "x < 9"), (None, "x < 8"), (Some("sum"), "result ≡ x")]);
}
