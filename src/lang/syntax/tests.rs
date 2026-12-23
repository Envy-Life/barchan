use super::*;
use crate::lang::ast::*;
use crate::lang::source::{SourceFile, Sources};

const LANGUAGE: &str = include_str!("../../../docs/language.md");

fn parsed(text: &str) -> File {
    parse(0, text).unwrap_or_else(|diag| panic!("{text}\n{}", rendered(text, diag)))
}

fn rendered(text: &str, diag: Diag) -> String {
    let files = vec![SourceFile { path: "f".into(), text: text.into() }];
    Sources { files, ..Default::default() }.error(diag).to_string()
}

fn error(text: &str) -> String {
    match parse(0, text) {
        Ok(_) => panic!("this must not parse: {text}"),
        Err(diag) => rendered(text, diag),
    }
}

fn body(text: &str) -> Vec<Stmt> {
    let file = parsed(&format!("fn f() {{ {text} }}"));
    let Some(Decl::Fn(Function { body: Some(body), .. })) = file.decls.into_iter().next() else {
        panic!("no function body: {text}")
    };
    body.stmts
}

/// The error in a function body, with the column counted from the body's start.
fn body_error(text: &str) -> String {
    let error = error(&format!("fn f() {{\n{text}\n}}"));
    error.strip_prefix("f:2:").unwrap_or(&error).to_string()
}

fn expr(text: &str) -> Expr {
    let Some(Decl::Const(constant)) = parsed(&format!("const X: bool = {text};")).decls.pop() else {
        panic!("no constant: {text}")
    };
    constant.value
}

fn list(exprs: &[Expr]) -> String {
    exprs.iter().map(show).collect::<Vec<_>>().join(", ")
}

fn dotted(names: &[Name]) -> String {
    names.iter().map(|name| name.text.as_str()).collect::<Vec<_>>().join(".")
}

fn show_type(ty: &Type) -> String {
    match &ty.kind {
        TypeKind::Uint(n) => format!("u{n}"),
        TypeKind::Int(n) => format!("i{n}"),
        TypeKind::Bool => "bool".into(),
        TypeKind::Address => "address".into(),
        TypeKind::Bytes(n) => format!("b{n}"),
        TypeKind::Named(path) => dotted(path),
        TypeKind::Array(element, count) => format!("[{}; {}]", show_type(element), show(count)),
    }
}

/// The tree with every operator parenthesized.
fn show(expr: &Expr) -> String {
    match &expr.kind {
        ExprKind::Int { value, hex_digits: None } => value.to_string(),
        ExprKind::Int { value, hex_digits: Some(digits) } => format!("{value}#{digits}"),
        ExprKind::Bool(value) => value.to_string(),
        ExprKind::Name(name) => name.text.clone(),
        ExprKind::Caller => "caller".into(),
        ExprKind::This => "this".into(),
        ExprKind::Super => "super".into(),
        ExprKind::Unary(op, e) => format!("({op:?} {})", show(e)),
        ExprKind::Binary { op, lhs, rhs, .. } => format!("({} {op:?} {})", show(lhs), show(rhs)),
        ExprKind::Conditional(c, a, b) => format!("({} ? {} : {})", show(c), show(a), show(b)),
        ExprKind::Index(base, index) => format!("{}[{}]", show(base), show(index)),
        ExprKind::Member(base, name) => format!("{}.{}", show(base), name.text),
        ExprKind::Call(callee, args) => format!("{}({})", show(callee), list(args)),
        ExprKind::Type(ty) => show_type(ty),
        ExprKind::StructLit { path, fields } => {
            let fields: Vec<_> = fields.iter().map(|(name, e)| format!("{}: {}", name.text, show(e))).collect();
            format!("{}{{{}}}", dotted(path), fields.join(", "))
        }
        ExprKind::Array(elements) => format!("[{}]", list(elements)),
        ExprKind::Repeat(value, count) => format!("[{}; {}]", show(value), show(count)),
        ExprKind::Tuple(parts) => format!("tuple({})", list(parts)),
    }
}

/// The complete programs in the language definition.
fn documented() -> Vec<&'static str> {
    LANGUAGE.split("```text\n").skip(1).take(2).map(|rest| rest.split("```").next().unwrap()).collect()
}

#[test]
fn parses_the_documented_programs() {
    let programs = documented();
    let payroll = parsed(programs[0]);
    assert_eq!((payroll.imports.len(), payroll.decls.len()), (1, 3));
    assert_eq!(payroll.imports[0].path, "../policy/owned.barchan");
    let Decl::Contract(contract) = &payroll.decls[2] else { panic!("the third declaration is the contract") };
    assert_eq!(contract.bases[0].text, "Owned");
    assert_eq!(contract.storage[0].keys.len(), 1);
    assert_eq!(contract.events[0].fields.iter().map(|f| f.indexed).collect::<Vec<_>>(), [true, true, false]);
    assert_eq!(contract.constructor.as_ref().unwrap().bases[0].1.len(), 1);

    let names = parsed(programs[1]);
    assert_eq!(names.decls.len(), 6);
    assert_eq!(names.imports[0].names[1].alias.as_ref().unwrap().text, "P");
    let Decl::Item(item) = &names.decls[3] else { panic!("the fourth declaration is the item") };
    assert_eq!((item.params.len(), item.results.len()), (3, 2));
}

#[test]
fn groups_operators_as_defined() {
    for (text, tree) in [
        ("a - b - c", "((a Sub b) Sub c)"),
        ("a + b * c", "(a Add (b Mul c))"),
        ("a << b + c", "(a Shl (b Add c))"),
        ("a & b << c", "(a BitAnd (b Shl c))"),
        ("a | b ^ c & d", "(a BitOr (b BitXor (c BitAnd d)))"),
        ("a & b == c", "((a BitAnd b) Eq c)"),
        ("a == b < c", "(a Eq (b Lt c))"),
        ("a < b < c", "((a Lt b) Lt c)"),
        ("a || b && c != d", "(a Or (b And (c Ne d)))"),
        ("a ? b : c ? d : e", "(a ? b : (c ? d : e))"),
        ("a ? b ? c : d : e", "(a ? (b ? c : d) : e)"),
        ("a || b ? c : d", "((a Or b) ? c : d)"),
        ("a +% b *% c /% d -% e", "((a AddWrapping ((b MulWrapping c) DivWrapping d)) SubWrapping e)"),
        ("a % b >> c >= d <= e > f", "(((((a Rem b) Shr c) Ge d) Le e) Gt f)"),
        ("-a * b", "((Neg a) Mul b)"),
        ("a- -b", "(a Sub (Neg b))"),
        ("a-%-%b", "(a SubWrapping (NegWrapping b))"),
        ("!~-a.b[0](c)", "(Not (BitNot (Neg a.b[0](c))))"),
        ("(a + b) * c", "((a Add b) Mul c)"),
        ("super.f(this, caller)", "super.f(this, caller)"),
        ("uint8.max + int256(x)", "(u8.max Add i256(x))"),
        ("bytes32(true)", "b32(true)"),
        ("L.P { a: 1, b: Q { c: [2, 3] } }.b", "L.P{a: 1, b: Q{c: [2, 3]}}.b"),
        ("[[a; 2]; N + 1]", "[[a; 2]; (N Add 1)]"),
        ("[a]", "[a]"),
        ("((a), b)", "tuple(a, b)"),
    ] {
        assert_eq!(show(&expr(text)), tree, "{text}");
    }
}

#[test]
fn reads_integer_literals() {
    for (text, value) in [
        ("0", "0"),
        ("1_000", "1000"),
        ("007", "7"),
        ("10e18", "10000000000000000000"),
        ("1_0e1_0", "100000000000"),
        ("0x00fF", "255#4"),
        ("0x12_34", "4660#4"),
        ("0x1e2", "482#3"),
    ] {
        assert_eq!(show(&expr(text)), value);
    }
    for (text, message) in [
        ("1__0", "f:1:17: `1__0` is not a number; expected digits"),
        ("1_", "f:1:17: `1_` is not a number"),
        ("1e", "f:1:17: `1e` is not a number"),
        ("12ab", "f:1:17: `12ab` is not a number"),
        ("0x", "f:1:17: `0x` is not a number; expected hex digits"),
        ("0x_1", "f:1:17: `0x_1` is not a number"),
        ("1e1024", "f:1:17: this literal has more than 1024 digits"),
        ("1e99999999999999999999", "f:1:17: this literal has more than 1024 digits"),
        ("1.5", "f:1:17: fractional literals are not supported, such as `1.5`; write an integer"),
        ("2 * 1_0.5e18", "f:1:21: fractional literals are not supported, such as `1_0.5e18`"),
        (".5", "f:1:17: fractional literals are not supported, such as `.5`"),
        ("x.5", "f:1:19: expected a member's name after `.`, found `5`"),
    ] {
        let error = error(&format!("const X: bool = {text};"));
        assert!(error.starts_with(message), "{text}: {error}");
    }
}

#[test]
fn parses_statements() {
    let kinds: Vec<String> = body(
        "let mut x: uint8 = 1; let (a, _, mut b) = f(); x = 2; s.f[0] +%= 1; (a, _, s.f) = (b, 1, a);
         if a { } else if b { } else { } while c { break; continue; } for i in 0..n { } for p in batch { }
         return; return (a, b); require(c); assert(c); revert(); emit E(a, b); f(x); (a).f = 1;",
    )
    .iter()
    .map(|stmt| format!("{:?}", stmt.kind).split([' ', '(']).next().unwrap().to_string())
    .collect();
    assert_eq!(
        kinds.join(" "),
        "Let LetTuple Assign OpAssign AssignTuple If While ForRange ForEach Return Return Require Assert Revert Emit \
         Expr Assign"
    );
}

#[test]
fn a_tuple_target_may_hold_a_repeated_array() {
    for text in ["(a[[0; 2][0]], b) = (1, 2);", "(b, a[f([[0; 2]; 3], (1))]) = (1, 2);"] {
        assert!(matches!(body(text)[0].kind, StmtKind::AssignTuple { .. }), "{text}");
    }
}

#[test]
fn compound_assignment_takes_every_operator() {
    let ops = "+ - * / % +% -% *% /% << >> & | ^";
    for op in ops.split(' ') {
        let ExprKind::Binary { op: expected, .. } = expr(&format!("a {op} b")).kind else { panic!("{op}") };
        let StmtKind::OpAssign { op: found, .. } = body(&format!("a {op}= b;")).remove(0).kind else { panic!("{op}") };
        assert_eq!(found, expected, "{op}");
    }
}

#[test]
fn a_brace_after_a_head_starts_its_block() {
    for text in ["if c { }", "while a == c { }", "for x in a { }", "for i in a..b { }", "if c { } else if d { }"] {
        assert_eq!(body(text).len(), 1, "{text}");
    }
    for text in
        ["if (P { a: 1 }).a == c { }", "while f(P { a: 1 }) { }", "for x in [P { a: 1 }] { }", "if m[P { a: 1 }.a] { }"]
    {
        assert_eq!(body(text).len(), 1, "{text}");
    }
    let StmtKind::If { then_block, .. } = body("if c { x = P { a: 1 }; }").remove(0).kind else { panic!("an `if`") };
    assert_eq!(then_block.stmts.len(), 1, "the restriction ends with the head");
}

#[test]
fn spans_cover_the_source() {
    let text = "// é\r\nlibrary L { fn f() private pure -> (bool) { return (a + b) * c; } }\r\nabstract contract C { fn g() \
                external virtual; }";
    let file = parsed(text);
    let slice = |span: Span| &text[span.start as usize..span.end as usize];
    let (Decl::Library(library), Decl::Contract(contract)) = (&file.decls[0], &file.decls[1]) else {
        panic!("a library, then a contract")
    };
    let function = &library.functions[0];
    assert!(slice(library.span).starts_with("library") && slice(library.span).ends_with("} }"));
    assert_eq!(slice(function.span), "fn f() private pure -> (bool) { return (a + b) * c; }");
    assert_eq!(slice(function.visibility.unwrap().1), "private");
    assert_eq!(slice(contract.functions[0].span), "fn g() external virtual;");
    assert!(slice(contract.span).starts_with("abstract"));
    let stmt = &function.body.as_ref().unwrap().stmts[0];
    assert_eq!(slice(stmt.span), "return (a + b) * c;");
    let StmtKind::Return(Some(value)) = &stmt.kind else { panic!("a return") };
    let ExprKind::Binary { op_span, lhs, .. } = &value.kind else { panic!("a product") };
    assert_eq!((slice(value.span), slice(*op_span), slice(lhs.span)), ("(a + b) * c", "*", "(a + b)"));
}

#[test]
fn positions_count_characters_after_crlf_and_non_ascii_comments() {
    for (text, message) in [
        ("// ünïcode\r\n/* 漢字 */ fn 1", "f:2:13: expected a function's name, found `1`"),
        ("/* a\r\n b */\r\n  é", "f:3:3: `é` (U+00E9) may appear only in a comment"),
        ("/* 漢 */ import { a } from \"é\";", "f:1:28: `é` (U+00E9) may appear only in a comment"),
        ("\u{feff}fn", "f:1:1: the character U+FEFF may appear only in a comment"),
        ("const X: bool = \u{202e}1;", "f:1:17: the character U+202E may appear only in a comment"),
    ] {
        assert_eq!(error(text), message);
    }
}

#[test]
fn function_modifiers_have_one_order() {
    for text in [
        "fn f() pure;",
        "fn f() private view -> bool;",
        "fn f() external view virtual override(A, B) -> (bool, uint8);",
        "fn f() public override;",
    ] {
        parsed(text);
    }
    for (text, message) in [
        ("view view", "f:1:13: `view` appears twice\n  f:1:8: the first is here"),
        (
            "external public",
            "f:1:17: a function has one visibility, and this one is already `external`\n  f:1:8: the first is here",
        ),
        (
            "pure view",
            "f:1:13: a function has one mutability, and this one is already `pure`\n  f:1:8: the first is here",
        ),
        ("view external", "f:1:13: `external` goes before `view`"),
        ("override virtual", "f:1:17: `virtual` goes before `override`"),
        ("public view public", "f:1:20: `public` appears twice\n  f:1:8: the first is here"),
        ("-> bool view", "f:1:16: `view` goes before `->`"),
        ("override()", "f:1:16: `override()` names no contract"),
        (
            "payable",
            "f:1:8: expected a function modifier, `->`, `{` or `;`, found `payable`; payable functions are not supported",
        ),
        ("-> ()", "f:1:11: a function without results has no `->`"),
    ] {
        assert_eq!(error(&format!("fn f() {text};")), message, "{text}");
    }
}

#[test]
fn declaration_errors_name_the_offending_token() {
    for (text, message) in [
        ("contract", "f:1:9: expected a contract's name, found the end of the file"),
        (
            "contract C {",
            "f:1:13: expected `storage`, `event`, `constructor`, `fn`, `const`, `struct`, `enum` or `}` in \
          a contract, found the end of the file\n  f:1:12: this `{` is not closed",
        ),
        ("abstract interface I { }", "f:1:10: expected `contract`, found the keyword `interface`"),
        ("interface I { storage x: bool; }", "f:1:15: an interface has no storage"),
        ("interface I { constructor() { } }", "f:1:15: an interface has no constructor"),
        (
            "contract C { constructor() { } constructor() { } }",
            "f:1:32: a contract has one constructor\n  f:1:14: the first is here",
        ),
        ("contract C { constructor() public { } }", "f:1:28: a constructor has no visibility or other modifier"),
        (
            "contract C { constructor() payable { } }",
            "f:1:28: expected a base constructor call or `{`, found `payable`; payable functions are not supported",
        ),
        (
            "library L { storage x: bool; }",
            "f:1:13: expected `const`, `struct`, `enum`, `fn` or `}` in a library, found the keyword `storage`",
        ),
        ("contract C { storage x: address => bool }", "f:1:41: expected `=>` or `;`, found `}`"),
        (
            "contract C { storage x: mapping(address => bool); }",
            "f:1:25: expected a type, found `mapping`; write a mapping as `storage name: K => V;`",
        ),
        ("struct S { }", "f:1:10: a struct has at least one field"),
        ("struct S { a: bool, }", "f:1:19: remove this `,` before `}`"),
        ("struct S { a: bool; }", "f:1:19: expected `,` or `}`, found `;`"),
        ("struct item { a: bool }", "f:1:8: expected a struct's name, found the keyword `item`"),
        ("struct uint8 { a: bool }", "f:1:8: expected a struct's name, found the type `uint8`"),
        ("struct S { _: bool }", "f:1:12: expected a field's name, found the keyword `_`"),
        ("enum E { }", "f:1:8: an enum has at least one variant"),
        ("item f(uint256);", "f:1:16: expected `->`, found `;`"),
        ("import { } from \"a\";", "f:1:8: an import lists at least one name"),
        ("import { a } form \"a\";", "f:1:14: expected `from`, found `form`"),
        ("import { a } from 'a';", "f:1:19: a string is written with double quotes"),
        ("import { a } from b;", "f:1:19: expected the imported file's path in double quotes, found `b`"),
        ("const X: uint = 1;", "f:1:10: `uint` is not a type; write `uint256`"),
        ("const X: int = 1;", "f:1:10: `int` is not a type; write `int256`"),
        (
            "const X: uint7 = 1;",
            "f:1:10: `uint7` is not a type; a width is a multiple of 8 from 8 to 256, such as `uint256`",
        ),
        (
            "const X: int264 = 1;",
            "f:1:10: `int264` is not a type; a width is a multiple of 8 from 8 to 256, such as `int256`",
        ),
        (
            "const X: uint08 = 1;",
            "f:1:10: `uint08` is not a type; a width is a multiple of 8 from 8 to 256, such as `uint256`",
        ),
        ("const X: bytes33 = 1;", "f:1:10: `bytes33` is not a type; the byte types are `bytes1` to `bytes32`"),
    ] {
        assert_eq!(error(text), message, "{text}");
    }
    let stray = error("function f() { }");
    assert!(
        stray.starts_with("f:1:1: expected `import`") && stray.ends_with("found `function`; write `fn`"),
        "{stray}"
    );
}

#[test]
fn statement_errors_name_the_offending_token() {
    for (text, message) in [
        ("let x;", "6: a `let` needs a value: expected `=`, found `;`"),
        ("let x = 1", "f:3:1: expected `;`, found `}`"),
        ("let _ = f();", "5: `_` drops a value only inside a tuple, such as `let (a, _) = f();`"),
        ("_ = f();", "1: `_` drops a value only inside a tuple, such as `(a, _) = f();`"),
        ("let (a) = f();", "5: a tuple has at least two parts"),
        ("(_) = f();", "1: a tuple has at least two parts"),
        ("a + b;", "1: this value is not used; a statement is an assignment or a call"),
        ("a b;", "3: expected an assignment operator or `(`, found `b`"),
        ("uint256 x = 1;", "1: declare a variable as `let x: uint256 = …;`"),
        ("x++;", "2: there is no `++`; write `x += 1`"),
        ("x--;", "2: there is no `--`; write `x -= 1`, or `-(-x)` for two negations"),
        ("++x;", "1: there is no `++`; write `x += 1`"),
        ("y = ++x;", "5: there is no `++`; write `x += 1`"),
        ("--x;", "1: there is no `--`; write `x -= 1`, or `-(-x)` for two negations"),
        ("y = + +x;", "5: expected an expression, found `+`"),
        ("x **= 2;", "3: there is no `**`; multiply, or write a literal such as `10e18`"),
        ("x * *= 2;", "5: expected an expression, found `*=`"),
        ("y = --x;", "5: there is no `--`; write `x -= 1`, or `-(-x)` for two negations"),
        ("x = 2 ** 3;", "7: there is no `**`; multiply, or write a literal such as `10e18`"),
        ("x = ;", "5: expected an expression, found `;`"),
        ("x = ();", "6: expected an expression, found `)`"),
        ("x = [];", "5: an array has at least one element"),
        ("x = [a,];", "7: remove this `,` before `]`"),
        ("x = f(a,);", "8: remove this `,` before `)`"),
        ("x = P { };", "7: a struct has at least one field"),
        ("x = super;", "5: `super` needs a function, such as `super.f()`"),
        ("if (c) x = 1;", "8: expected `{`, found `x`"),
        ("if c { } else x = 1;", "15: expected `if` or `{` after `else`, found `x`"),
        ("for i in 0 { } }", "f:3:1: expected `import`"),
        ("for i in a, b { }", "11: expected `..` or `{`, found `,`"),
        ("for (a, b) in c { }", "5: expected a loop variable's name, found `(`"),
        ("require(c, \"no\");", "10: `require` takes only a condition; it carries no message"),
        ("revert(\"no\");", "8: `revert()` takes no argument; it reverts with empty data"),
        ("x = require(c);", "5: expected an expression, found the keyword `require`"),
        (
            "unchecked { x += 1; }",
            "1: expected a statement, found `unchecked`; write wrapping arithmetic as `+%`, `-%`, `*%`, `/%`",
        ),
        ("fn g() { }", "1: expected a statement, found the keyword `fn`"),
        ("x = \"text\";", "5: expected an expression, found the string \"text\""),
        ("x = \"text;", "5: this string has no closing `\"` on its line"),
        ("x = 1; /* open", "8: this comment has no closing `*/`"),
        ("/* a /* b */ */", "14: expected a statement, found `*`"),
        ("x = a @ b;", "7: unexpected character `@`"),
    ] {
        let error = body_error(text);
        assert!(error.starts_with(message), "{text}\n  found: {error}\n  expected: {message}");
    }
}

#[test]
fn reports_the_first_error_even_if_the_lexer_fails_later() {
    assert_eq!(error("fn 1 () { } /* open"), "f:1:4: expected a function's name, found `1`");
    assert_eq!(error("fn f() { } @"), "f:1:12: unexpected character `@`");
    assert_eq!(error("fn f() { x = @"), "f:1:14: unexpected character `@`");
}

#[test]
fn contextual_words_are_names() {
    parsed("struct S { from: address, to: address, length: uint8, max: uint8, msg: bool, uint256x: bool }");
    assert_eq!(show(&expr("msg.sender")), "msg.sender");
}

#[test]
fn nesting_is_limited() {
    type Shape = fn(usize) -> String;
    let shapes: [(&str, Shape); 10] = [
        ("parentheses", |n| format!("x = {}a{};", "(".repeat(n), ")".repeat(n))),
        ("unary", |n| format!("x = {}a;", "!".repeat(n))),
        ("sum", |n| format!("x = a{};", " + a".repeat(n))),
        ("index", |n| format!("x = a{};", "[0]".repeat(n))),
        ("member", |n| format!("x = a{};", ".b".repeat(n))),
        ("conditional", |n| format!("x = {}a;", "a ? a : ".repeat(n))),
        ("array", |n| format!("x = {}a{};", "[".repeat(n), "]".repeat(n))),
        ("type", |n| format!("let x: {}bool{} = a;", "[".repeat(n), "; 1]".repeat(n))),
        ("block", |n| format!("{}{}", "while a { ".repeat(n), "}".repeat(n))),
        ("else", |n| format!("if a {{ }}{}", " else if a { }".repeat(n))),
    ];
    for (name, shape) in shapes {
        assert!(!body(&shape(100)).is_empty(), "{name}");
        for n in [MAX_DEPTH + 1, 100_000] {
            let error = body_error(&shape(n));
            assert!(error.contains("nests more than 128 levels deep"), "{name} {n}: {error}");
        }
    }
    // Each parenthesis holds a sum that would hide its height from a count of open brackets.
    let mut sums = "a".to_string();
    for _ in 0..4 {
        sums = format!("({sums}){}", " + a".repeat(60));
    }
    assert!(body_error(&format!("x = {sums};")).contains("nests more than 128 levels deep"));
}

/// Broken text must give an error inside the text, never a panic.
#[test]
fn survives_damaged_programs() {
    for program in documented() {
        let check = |text: &str| {
            if let Err(diag) = parse(0, text) {
                rendered(text, diag);
            }
        };
        let cuts: Vec<usize> = program.char_indices().map(|(i, _)| i).collect();
        for pair in cuts.windows(2) {
            check(&program[..pair[0]]);
            check(&[&program[..pair[0]], &program[pair[1]..]].concat());
            for insert in ["{", ")", "_", "\"", "é", "0x", " super "] {
                check(&[&program[..pair[0]], insert, &program[pair[0]..]].concat());
            }
        }
    }
}
