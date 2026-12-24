use super::*;
use crate::lang::ast::*;
use crate::lang::on_deep_stack;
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
        TypeKind::DynBytes => "bytes".into(),
        TypeKind::String => "string".into(),
        TypeKind::Named(path) => dotted(path),
        TypeKind::Array(element, count) => format!("[{}; {}]", show_type(element), show(count)),
        TypeKind::List(element) => format!("[{}]", show_type(element)),
        TypeKind::Map(key, value) => format!("({} => {})", show_type(key), show_type(value)),
    }
}

/// The tree with every operator parenthesized.
fn show(expr: &Expr) -> String {
    match &expr.kind {
        ExprKind::Int { value, hex_digits: None } => value.to_string(),
        ExprKind::Int { value, hex_digits: Some(digits) } => format!("{value}#{digits}"),
        ExprKind::Bool(value) => value.to_string(),
        ExprKind::Str { bytes, hex: false } => format!("{:?}", str::from_utf8(bytes).unwrap()),
        ExprKind::Str { bytes, hex: true } => format!("hex{bytes:?}"),
        ExprKind::Slice(base, start, end) => {
            let bound = |e: &Option<Box<Expr>>| e.as_deref().map(show).unwrap_or_default();
            format!("{}[{}..{}]", show(base), bound(start), bound(end))
        }
        ExprKind::Name(name) => name.text.clone(),
        ExprKind::New(name) => format!("new {}", name.text),
        ExprKind::Options(base, options) => {
            let options: Vec<_> = options.iter().map(|(name, e)| format!("{}: {}", name.text, show(e))).collect();
            format!("{}{{{}}}", show(base), options.join(", "))
        }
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
    assert_eq!(names.decls.len(), 7);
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
            "view payable",
            "f:1:13: a function has one mutability, and this one is already `view`\n  f:1:8: the first is here",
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
            "f:1:13: expected `storage`, `immutable`, `event`, `error`, `constructor`, `receive`, `fallback`, `fn`, `const`, `struct`, `enum` or `}` in \
          a contract, found the end of the file\n  f:1:12: this `{` is not closed",
        ),
        ("abstract interface I { }", "f:1:10: expected `contract`, found the keyword `interface`"),
        ("interface I { storage x: bool; }", "f:1:15: an interface has no storage"),
        ("interface I { constructor() { } }", "f:1:15: an interface has no constructor"),
        (
            "contract C { constructor() { } constructor() { } }",
            "f:1:32: a contract has one constructor\n  f:1:14: the first is here",
        ),
        (
            "contract C { constructor() public { } }",
            "f:1:28: a constructor has no visibility, and its only modifier is `payable`",
        ),
        (
            "contract C { constructor() payable payable { } }",
            "f:1:36: `payable` goes right after a constructor's parameters",
        ),
        (
            "library L { storage x: bool; }",
            "f:1:13: expected `const`, `struct`, `enum`, `error`, `fn` or `}` in a library, found the keyword `storage`",
        ),
        ("contract C { storage x: address => bool }", "f:1:41: expected `=>`, `at` or `;`, found `}`"),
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
        ("require(c, \"no\", 1);", "16: expected `)`, found `,`"),
        ("revert(\"no\", 1);", "12: expected `)`, found `,`"),
        ("x = require(c);", "5: expected an expression, found the keyword `require`"),
        (
            "unchecked { x += 1; }",
            "1: expected a statement, found `unchecked`; write wrapping arithmetic as `+%`, `-%`, `*%`, `/%`",
        ),
        ("fn g() { }", "1: expected a statement, found the keyword `fn`"),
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
    for word in
        ["error", "receive", "fallback", "at", "msg", "tx", "block", "abi", "value", "gas", "salt", "Error", "Panic"]
    {
        let source = format!(
            "import {{ {word} as x }} from \"a.barchan\"; error {word}({word}: bool); struct {word} {{ {word}: bool }} fn \
             {word}({word}: bool) {{ let {word} = {word}; {word} = {word}({word}); {word}({word}); revert {word}({word}); }} \
             contract C is {word} {{ storage {word}: {word} at {word}; const {word}: bool = {word}; error {word}(); event \
             {word}({word}: bool); fn {word}() external; }}"
        );
        parsed(&source);
    }
}

#[test]
fn nesting_is_limited() {
    // As `load` does.
    on_deep_stack(check_nesting).unwrap();
}

fn check_nesting() {
    type Shape = fn(usize) -> String;
    // The options and the call are a level each, and so is the member in a chain.
    let shapes: [(&str, Shape); 17] = [
        ("parentheses", |n| format!("x = {}a{};", "(".repeat(n), ")".repeat(n))),
        ("unary", |n| format!("x = {}a;", "!".repeat(n))),
        ("sum", |n| format!("x = a{};", " + a".repeat(n))),
        ("index", |n| format!("x = a{};", "[0]".repeat(n))),
        ("member", |n| format!("x = a{};", ".b".repeat(n))),
        ("conditional", |n| format!("x = {}a;", "a ? a : ".repeat(n))),
        ("array", |n| format!("x = {}a{};", "[".repeat(n), "]".repeat(n))),
        ("type", |n| format!("let x: {}bool{} = a;", "[".repeat(n), "; 1]".repeat(n))),
        ("block", |n| format!("{}{}", "while a { ".repeat(n), "}".repeat(n))),
        ("call", |n| format!("x = {}a{};", "f(".repeat(n), ")".repeat(n))),
        ("creation", |n| format!("x = {}a{};", "new C(".repeat(n), ")".repeat(n))),
        ("option", |n| format!("x = {}a{};", "a.f{gas: ".repeat(n / 2), "}()".repeat(n / 2))),
        ("calls in a chain", |n| format!("x = a{};", ".f{gas: 1}()".repeat(n / 3))),
        ("try", |n| format!("{}{}", "try a.f() { ".repeat(n), "} catch { }".repeat(n))),
        ("catch", |n| format!("{}{}", "try a.f() { } catch { ".repeat(n), "}".repeat(n))),
        ("failure", |n| format!("require(a, {}a{});", "f(".repeat(n), ")".repeat(n))),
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
    let calls = "error E(a: uint256); contract C { storage s: address at 0x1; constructor() payable { } receive() external \
                 payable { } fallback(d: bytes) external -> bytes { try new C{salt: a, value: 1}(b) -> (c, _) { revert E(1); } \
                 catch Error(r) { require(a, \"no\"); } catch Panic(p) { revert(\"no\"); } catch (e) { a.f{gas: 1}(b); } } }";
    parsed(calls);
    for program in documented().into_iter().chain([calls]) {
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

/// The program's contract, which stands last.
fn contract(members: &str) -> Contract {
    let Some(Decl::Contract(contract)) = parsed(&format!("contract C {{ {members} }}")).decls.pop() else {
        panic!("no contract: {members}")
    };
    contract
}

#[test]
fn parses_calls_creations_and_texts() {
    for (text, tree) in [
        (r#""a text""#, r#""a text""#),
        (r#""""#, r#""""#),
        (r#"bytes("//").length"#, r#"bytes("//").length"#),
        (r#"string(b)"#, "string(b)"),
        ("new C(a, 1)", "new C(a, 1)"),
        ("new C{value: v, salt: s}()", "new C{value: v, salt: s}()"),
        ("new C(a).f()", "new C(a).f()"),
        ("I(a).f{value: v + 1, gas: g}(x)", "I(a).f{value: (v Add 1), gas: g}(x)"),
        ("a.call{gas: P { a: 1 }.a}(d)", "a.call{gas: P{a: 1}.a}(d)"),
        ("f(new C(), a)[0]", "f(new C(), a)[0]"),
        ("-a.f{gas: 1}(b).c", "(Neg a.f{gas: 1}(b).c)"),
        ("abi.decode(d, uint256, [bool; 2], I)", "abi.decode(d, u256, [bool; 2], I)"),
        ("a.b{c: 1}", "a.b{c: 1}"),
    ] {
        assert_eq!(show(&expr(text)), tree, "{text}");
    }
}

#[test]
fn a_call_with_options_can_stand_in_a_head() {
    for text in [
        "if p.get{gas: 1}(a) == 2 { }",
        "while a.f{gas: g}() { }",
        "for x in p.list{gas: 1}() { }",
        "for i in 0..p.f{gas: 1}() { }",
        "try p.f{gas: 1}() { } catch { }",
        "try new C{salt: s}() { } catch { }",
        "if new C{value: 1}() == c { }",
    ] {
        assert_eq!(body(text).len(), 1, "{text}");
    }
    // Without a `(` after the braces, they are the block.
    let StmtKind::If { cond, then_block, .. } = body("if a.f { g(); }").remove(0).kind else { panic!("an `if`") };
    assert_eq!((show(&cond), then_block.stmts.len()), ("a.f".to_string(), 1));
}

#[test]
fn parses_errors_and_failures() {
    let decls =
        parsed("error E(); error Two(a: uint256, b: string); library L { error E(); } interface I { error E(); }")
            .decls;
    let Decl::Error(two) = &decls[1] else { panic!("the second declaration is an error") };
    let fields: Vec<_> = two.fields.iter().map(|(name, ty)| format!("{}: {}", name.text, show_type(ty))).collect();
    assert_eq!((two.name.text.as_str(), fields.join(", ")), ("Two", "a: u256, b: string".to_string()));
    let (Decl::Library(library), Decl::Contract(interface)) = (&decls[2], &decls[3]) else { panic!("two owners") };
    assert_eq!((library.errors.len(), interface.errors.len()), (1, 1));

    let statements = body(
        r#"revert(); revert("no"); revert(d); revert E(1); revert L.E(1); require(c); require(c, "no"); require(c, E(1));"#,
    );
    let found: Vec<String> = statements
        .iter()
        .map(|s| match &s.kind {
            StmtKind::Revert => "revert".to_string(),
            StmtKind::RevertWith { failure, named: false } => format!("revert with {}", show(failure)),
            StmtKind::RevertWith { failure, named: true } => format!("revert {}", show(failure)),
            StmtKind::Require(c, None) => format!("require {}", show(c)),
            StmtKind::Require(c, Some(failure)) => format!("require {} or {}", show(c), show(failure)),
            other => panic!("{other:?}"),
        })
        .collect();
    assert_eq!(
        found,
        [
            "revert",
            r#"revert with "no""#,
            "revert with d",
            "revert E(1)",
            "revert L.E(1)",
            "require c",
            r#"require c or "no""#,
            "require c or E(1)"
        ]
    );
}

#[test]
fn parses_special_functions_payable_and_slots() {
    let found = contract(
        "storage a: address at 0x10; storage b: uint256 => bool at N + 1; constructor(a: address) payable Owned(a) { } \
         receive() external payable { } fallback(d: bytes) external payable virtual override(A, B) -> bytes { } fn f() \
         external payable { }",
    );
    let slots: Vec<_> = found.storage.iter().map(|s| s.slot.as_ref().map(show)).collect();
    assert_eq!(slots, [Some("16#2".to_string()), Some("(N Add 1)".to_string())]);
    let constructor = found.constructor.unwrap();
    assert!(constructor.payable && constructor.bases.len() == 1);
    let kinds: Vec<_> = found.functions.iter().map(|f| (f.kind, f.name.text.as_str(), f.mutability)).collect();
    assert_eq!(
        kinds,
        [
            (FnKind::Receive, "receive", Mutability::Payable),
            (FnKind::Fallback, "fallback", Mutability::Payable),
            (FnKind::Named, "f", Mutability::Payable),
        ]
    );
    let fallback = &found.functions[1];
    assert!(fallback.is_virtual.is_some() && fallback.params.len() == 1 && fallback.results.len() == 1);
    assert_eq!(fallback.overrides.as_ref().unwrap().bases.len(), 2);
}

#[test]
fn parses_try() {
    let attempt = |text: &str| {
        let StmtKind::Try(attempt) = body(text).remove(0).kind else { panic!("{text}") };
        let name = |name: &Option<Name>| name.as_ref().map_or("_".to_string(), |n| n.text.clone());
        let results = attempt.results.as_ref().map(|(names, _)| names.iter().map(name).collect::<Vec<_>>().join(","));
        let catches = attempt.catches.iter().map(|c| format!("{:?} {}", c.kind, name(&c.name))).collect::<Vec<_>>();
        (show(&attempt.call), results, catches.join("; "))
    };
    for (text, call, results, catches) in [
        ("try a.f() { } catch { }", "a.f()", None, "Any _"),
        ("try a.f(1) -> (x) { } catch (e) { }", "a.f(1)", Some("x"), "Any e"),
        (
            "try a.f() -> (x, _) { } catch Error(r) { } catch Panic(_) { } catch (_) { }",
            "a.f()",
            Some("x,_"),
            "Error r; Panic _; Any _",
        ),
        ("try new C{salt: s}(1) -> (c) { } catch Panic(c) { }", "new C{salt: s}(1)", Some("c"), "Panic c"),
    ] {
        assert_eq!(attempt(text), (call.to_string(), results.map(str::to_string), catches.to_string()), "{text}");
    }
}

/// Only the word itself makes a string an import's path, not a comment or a longer name that ends in it.
#[test]
fn a_string_after_from_is_a_path_and_any_other_has_escapes() {
    for (text, bytes) in [
        ("from \"a\\nb\"", &b"a\\nb"[..]),
        ("from /* here */ \"a\\nb\"", b"a\\nb"),
        ("return // where it came from\n \"a\\nb\"", b"a\nb"),
        ("return /* from*/ \"a\\nb\"", b"a\nb"),
        ("therefrom \"a\\nb\"", b"a\nb"),
    ] {
        let (tokens, failed) = super::token::lex(0, text);
        assert!(failed.is_none(), "{text}");
        let string = tokens.iter().find_map(|t| if let Tok::Str { bytes, .. } = &t.tok { Some(bytes) } else { None });
        assert_eq!(string.unwrap(), bytes, "{text}");
    }
}

#[test]
fn errors_in_calls_and_failures_name_the_offending_token() {
    for (text, message) in [
        ("x = new;", "8: expected the contract to create, found `;`"),
        ("x = new uint8();", "9: expected the contract to create, found the type `uint8`"),
        ("x = new C{}();", "10: a call's options are not empty"),
        ("x = a.f{}();", "8: a call's options are not empty"),
        ("x = a.f{value 1}();", "15: expected `:`, found `1`"),
        ("x = a.f{value: 1,}();", "17: remove this `,` before `}`"),
        ("a.call{value: 1};", "1: this value is not used; a statement is an assignment or a call"),
        ("x = 'no';", "5: a string is written with double quotes"),
        (
            "x = \"a\\qb\";",
            "7: a string has no such escape; it has `\\n`, `\\r`, `\\t`, `\\\\`, `\\\"`, `\\'`, `\\xNN` and `\\uNNNN`",
        ),
        (
            "x = \"é\";",
            "6: `é` (U+00E9) may not appear in this string; write `unicode\"…\"`, or an escape such as `\\x0a`",
        ),
        ("revert \"no\";", "8: expected `(`, found the string \"no\""),
        ("require();", "9: expected an expression, found `)`"),
        ("require(c, );", "12: expected an expression, found `)`"),
        ("try a.f() { }", "f:3:1: expected `catch`, found `}`"),
        ("try a.f() -> x { } catch { }", "14: expected `(`, found `x`"),
        ("try a.f() -> () { } catch { }", "14: leave out `->` to drop every result"),
        ("try a.f() -> (x: bool) { } catch { }", "16: expected `,` or `)`, found `:`"),
        ("try a.f() { } catch Other(e) { }", "21: expected `Error`, `Panic`, `(` or `{`, found `Other`"),
        ("try a.f() { } catch Error { }", "27: expected `(`, found `{`"),
        ("try a.f() { } catch Error() { }", "27: expected a name or `_`, found `)`"),
        ("try a.f() { } catch () { }", "22: expected a name or `_`, found `)`"),
        ("catch { }", "1: expected a statement, found the keyword `catch`"),
        ("try { } catch { }", "5: expected an expression, found `{`"),
        ("try a.f(); catch { }", "10: expected `{`, found `;`"),
        ("assembly { }", "1: expected a statement, found `assembly`; there is no inline assembly"),
        ("x = payable(a);", "5: expected an expression, found the keyword `payable`; any `address` can be sent value"),
        ("throw;", "1: this value is not used; a statement is an assignment or a call"),
    ] {
        assert_eq!(body_error(text), message, "{text}");
    }
    for (text, message) in [
        ("error E;", "f:1:8: expected `(`, found `;`"),
        ("error E(uint256);", "f:1:9: expected an error field's name, found the type `uint256`"),
        ("error E(a: uint256)", "f:1:20: expected `;`, found the end of the file"),
        (
            "error (a: bool);",
            "f:1:1: expected `import`, `const`, `struct`, `enum`, `fn`, `item`, `error`, `library`, `interface`, `abstract` or `contract`, found `error`",
        ),
        (
            "contract C { receive() external payable }",
            "f:1:41: expected a function modifier, `->`, `{` or `;`, found `}`",
        ),
        (
            "contract C { receive external payable { } }",
            "f:1:14: expected `storage`, `immutable`, `event`, `error`, `constructor`, `receive`, `fallback`, `fn`, `const`, `struct`, `enum` or `}` in a contract, found `receive`",
        ),
        ("contract C { fallback(d) external { } }", "f:1:24: expected `:`, found `)`"),
        ("contract C { storage a: address at; }", "f:1:35: expected an expression, found `;`"),
        ("contract C { storage a at 1; }", "f:1:24: expected `:`, found `at`"),
        ("contract C { event E(a: bytes at 1); }", "f:1:31: expected `,` or `)`, found `at`"),
        (
            "contract C { constructor() Owned(a) payable { } }",
            "f:1:37: `payable` goes right after a constructor's parameters",
        ),
        ("contract C { fn f() payable external { } }", "f:1:29: `external` goes before `payable`"),
        (
            "receive() external payable { }",
            "f:1:1: expected `import`, `const`, `struct`, `enum`, `fn`, `item`, `error`, `library`, `interface`, `abstract` or `contract`, found `receive`",
        ),
        ("interface I { error E }", "f:1:23: expected `(`, found `}`"),
        (
            "contract C { fn f(a: address payable) external { } }",
            "f:1:30: expected `,` or `)`, found the keyword `payable`; any `address` can be sent value",
        ),
        (
            "contract C { storage immutable a: bool; }",
            "f:1:22: an immutable is not in storage; write `immutable name: T;`",
        ),
        ("contract C { immutable a; }", "f:1:25: expected `:`, found `;`"),
        ("contract C { immutable a: bool at 1; }", "f:1:32: expected `;`, found `at`; an immutable has no slot"),
        (
            "contract C { immutable override a: bool; }",
            "f:1:24: only a `public` field has a getter, which can override a function",
        ),
        ("contract C { immutable transient a: bool; }", "f:1:34: expected `:`, found `a`"),
    ] {
        assert_eq!(error(text), message, "{text}");
    }
}
