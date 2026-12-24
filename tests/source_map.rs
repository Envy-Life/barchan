//! RFC 0031: source locations. Which expression each MIR operation comes from, that a source which does not fit is
//! refused, and that the checks in the bytecode point at the operators they guard.
//!
//! Expectations are read off the sources by hand. The ignored tests need the pinned solc (`BARCHAN_SOLC`).

mod common;

use std::path::Path;

use barchan::artifacts;
use barchan::lang::publish;
use barchan::mir::export::Export;
use barchan::mir::ir::{BinOp, Loc, Op};
use barchan::sourcemap::align::{Site, align};
use barchan::sourcemap::origin::Role;
use barchan::sourcemap::sources::{CrateRoot, Sources};
use barchan::sourcemap::{self, Instruction, Map};
use barchan::syntax::{self, ItemKind, Name};
use barchan::tools::solc::Profile;
use barchan::wrapper::Wrapper;
use common::{example_dir, load};

/// The committed real exports and the example each came from.
const EXPORTS: [(&str, &str); 11] = [
    ("real-counter", "counter"),
    ("arithmetic/real-quote", "quote"),
    ("arithmetic/real-quote_alt", "quote_alt"),
    ("contract/real-balance_math", "balance_math"),
    ("contract/real-balance_math_alt", "balance_math_alt"),
    ("token/real-token", "token"),
    ("managed/real-managed_token", "managed_token"),
    ("pool/real-pool", "pool"),
    ("word_div/real-word_div", "word_div"),
    ("word_div/real-word_div_alt", "word_div_alt"),
    ("word_math/real-word_math", "word_math"),
];

/// Every operation of `ops` and what it is, in order, at any depth.
fn walk<'m>(ops: &'m [Op], at: &dyn Fn(usize) -> Loc, out: &mut Vec<(Loc, &'m Op)>) {
    for (i, op) in ops.iter().enumerate() {
        let loc = at(i);
        out.push((loc.clone(), op));
        if let Op::Cond { then_ops, else_ops, .. } = op {
            walk(then_ops, &|j| loc.arm(true, j), out);
            walk(else_ops, &|j| loc.arm(false, j), out);
        }
    }
}

fn operations(ops: &[Op]) -> Vec<(Loc, &Op)> {
    let mut out = vec![];
    walk(ops, &Loc::top, &mut out);
    out
}

type Placed<'m> = Vec<(String, &'m Op, Site)>;

/// Aligns function `name` of `e` with `text`, whose calls name functions of the same module.
fn place<'m>(e: &'m Export, name: &str, text: &str) -> Result<Placed<'m>, String> {
    let f = e.functions.iter().find(|f| f.name() == name).unwrap();
    let items = syntax::parse(text);
    let item = items
        .iter()
        .find_map(|i| match &i.kind {
            ItemKind::Fn(item) if item.name.text == name => Some(item),
            _ => None,
        })
        .unwrap();
    let resolve = |callee: &[Name]| Some(vec![e.crate_name.clone(), callee[0].text.clone()]);
    let sites = align(f, &e.functions, item, text, &resolve).map_err(|e| format!("{e:#}"))?;
    let ops = operations(&f.body);
    assert_eq!(sites.len(), ops.len(), "{name}: every operation is placed");
    Ok(ops.into_iter().map(|(loc, op)| (loc.to_string(), op, sites[&loc].clone())).collect())
}

fn lowering() -> (Export, String) {
    let text = std::fs::read_to_string(common::fixture("source_map/lowering.rt")).unwrap();
    (load("source_map/real-lowering"), text)
}

/// What the real compiler made of each construct, and the text that a reader would point at for it.
#[test]
fn each_construct_lands_on_its_expression() {
    let (e, text) = lowering();
    let shown = |name: &str| -> Vec<(String, String)> {
        let placed = place(&e, name, &text).unwrap();
        placed.into_iter().map(|(loc, _, s)| (loc, s.span.text(&text).to_owned())).collect()
    };
    let check = |name: &str, want: &[(&str, &str)]| {
        let want: Vec<(String, String)> = want.iter().map(|(l, t)| ((*l).to_owned(), (*t).to_owned())).collect();
        assert_eq!(shown(name), want, "{name}");
    };
    check(
        "wild",
        &[
            ("op 0", "pair(a, b)"),
            ("op 1", "hi"),
            ("op 2", "(a, hi)"),
            ("op 3", "x"),
            ("op 4", "y"),
            ("op 5", "x"),
            ("op 6", "z & y"),
            ("op 7", "z & y"),
        ],
    );
    check(
        "consts",
        &[
            ("op 0", "340282366920938463463374607431768211455"),
            ("op 1", "5"),
            ("op 2", "5192296858534827628530496329220095"),
            ("op 3", "a < 5192296858534827628530496329220095"),
            ("op 4", "if a < 5192296858534827628530496329220095"),
            ("op 4.then.0", "7"),
            ("op 4.else.0", "5192296858534827628530496329220095"),
            ("op 4.else.1", "5192296858534827628530496329220095 & c"),
            ("op 4.else.2", "5192296858534827628530496329220095 & c | d"),
            (
                "op 5",
                "if a < 5192296858534827628530496329220095 { 7 } else { 5192296858534827628530496329220095 & c | d }",
            ),
        ],
    );
    check(
        "early_else",
        &[
            ("op 0", "a == 3"),
            ("op 1", "if a == 3"),
            ("op 1.then.0", "a & 1"),
            ("op 1.then.1", "return a & 1"),
            ("op 1.else.0", "a | 1"),
            ("op 1.else.1", "return a | 1"),
        ],
    );
    check(
        "blocks",
        &[
            ("op 0", "a & b"),
            ("op 1", "t | 1"),
            ("op 2", "q ^ (((a)))"),
            ("op 3", "a & 2"),
            ("op 4", "pair(a, b)"),
            ("op 5", "a == 1"),
            ("op 6", "if a == 1"),
            ("op 6.then.0", "1"),
            ("op 6.else.0", "a == 2"),
            ("op 6.else.1", "if a == 2"),
            ("op 6.else.1.then.0", "q"),
            ("op 6.else.1.else.0", "q & 7"),
            ("op 6.else.1.else.1", "w"),
            ("op 7", "s"),
            ("op 8", "s"),
        ],
    );
    check("direct", &[("op 0", "pair(a, b)"), ("op 1", "pair(a, b).1"), ("op 2", "pair(a, b).1")]);
    for f in &e.functions {
        place(&e, f.name(), &text).unwrap_or_else(|err| panic!("{}: {err}", f.name()));
    }
}

fn written(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::Lt => "<",
        BinOp::Gt => ">",
        BinOp::Le => "<=",
        BinOp::Ge => ">=",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        other => panic!("{other} is in no example"),
    }
}

/// Every function of every committed real export lines up with its example's source, and each binary operation
/// is placed on `<lhs> <operator> <rhs>` with the MIR's own operator between the operands.
#[test]
fn every_example_lines_up() {
    for (fixture, example) in EXPORTS {
        let e = load(fixture);
        let sources = Sources::load(&[CrateRoot::own(&e.crate_name, &example_dir(example))]).unwrap();
        for f in &e.functions {
            let found = sources.function(&f.path).unwrap();
            let text = &sources.files[found.file].text;
            for (loc, op, site) in place(&e, f.name(), text).unwrap_or_else(|err| panic!("{example}: {err}")) {
                if let Op::Binary { op, .. } = op {
                    let [a, b] = site.operands.as_slice() else { panic!("{loc}: two operands") };
                    let at = format!("{example} {} {loc}", f.name());
                    assert_eq!(text[a.end..b.start].trim(), written(*op), "{at}");
                    let around = [&text[site.span.start..a.start], &text[b.end..site.span.end]].concat();
                    assert!(around.chars().all(|c| "() ".contains(c)), "{at}: `{}`", site.span.text(text));
                }
            }
        }
    }
}

/// A source that differs from what was compiled, in any one way, is refused as a whole.
#[test]
fn a_source_that_does_not_fit_is_refused() {
    let (e, text) = lowering();
    let cases = [
        ("wild", "z & y", "z | y", "`z | y`"),
        ("wild", "z & y", "y & z", "`y & z`"),
        ("wild", "let (_, hi) = pair", "let (hi, _) = pair", "`hi`"),
        ("wild", "pair(a, b);\n    let (x", "pair(b, a);\n    let (x", "`pair(b, a)`"),
        ("consts", "let d = 5;", "let d = 6;", "`6`"),
        ("consts", "{ 7 } else", "{ 8 } else", "`8`"),
        ("direct", "pair(a, b).1", "pair(a, b).0", "`pair(a, b).0`"),
        ("direct", "    pair(a, b).1", "    wild(a, b).1", "`wild(a, b)`"),
        ("early", "        return 4;\n    }", "        return 4;\n    }\n    let k = a & 1;", "`a & 1`"),
        ("early_else", "{ return a & 1 } else { return a | 1 }", "{ return a | 1 } else { return a & 1 }", "`a | 1`"),
        ("blocks", "    a & 2;\n", "", "`pair(a, b)`"),
        ("blocks", "{ q } else {", "{ a } else {", "`a`"),
        ("unused", "(a < b) == true", "(a < b) == false", "== false"),
        ("tail_call", "a < b {", "a > b {", "`a > b`"),
        ("field", "p.0 ^ p.1", "p.0 ^ p.1 as u128", "does not read"),
    ];
    for (name, from, to, needle) in cases {
        assert!(place(&e, name, &text).is_ok());
        assert_eq!(text.matches(from).count(), 1, "{from}");
        let err = place(&e, name, &text.replace(from, to)).expect_err(to);
        assert!(err.contains(needle), "{from} -> {to}: {err}");
    }
    // The same source against edited MIR.
    let real = common::text("source_map/real-lowering");
    for (name, from, to) in [
        ("pair", "construct term.1 0 2 copy 0 copy 1", "construct term.1 0 2 copy 1 copy 0"),
        (
            "early",
            "op 0 assign 2 binary eq - u128 copy 0 const u128 3",
            "op 0 assign 2 binary ne - u128 copy 0 const u128 3",
        ),
        ("early", "op 1.then.0 return const u128 4", "op 1.then.0 return const u128 5"),
        (
            "tail_call",
            "op 1.then.0 call 4 5992024598013538863 2 copy 0 copy 1",
            "op 1.then.0 call 4 5992024598013538863 2 copy 0 copy 0",
        ),
    ] {
        assert!(real.contains(from), "{from}");
        let edited = barchan::mir::export::parse(&real.replacen(from, to, 1)).unwrap();
        assert!(place(&edited, name, &text).is_err(), "{to}");
    }
}

/// The map of `fixture` built with the sources of its example.
fn map(out: &Path, fixture: &str, example: &str, profile: Profile) -> Map {
    let solc = common::tools().0;
    let wrapper = Wrapper::load(&example_dir(example)).unwrap();
    let config = wrapper.map(|w| String::from_utf8(w.bytes).unwrap());
    let dir = common::publish_with(&out.join(profile.name()), &solc, fixture, config.as_deref(), profile);
    let published = artifacts::published(&dir).unwrap();
    let sources = Sources::load(&[CrateRoot::own(&published.export.crate_name, &example_dir(example))]).unwrap();
    // Without the `CONTRACT`, only the Rattle functions are placed.
    sourcemap::of_crate(&published, None, Some(&sources), &solc).unwrap()
}

/// The text and the preceding opcodes of every `JUMPI` of the runtime that `role` made.
fn guards(map: &Map, role: Role) -> Vec<(String, Vec<u8>)> {
    let code = &map.runtime.instructions;
    let ours = |i: &Instruction, origin| i.origin.is_none() || i.origin == Some(origin);
    let mut out = vec![];
    for (at, i) in code.iter().enumerate().filter(|(_, i)| i.op == 0x57) {
        let id = i.origin.unwrap_or_else(|| panic!("the jump at {} has no place", i.pc));
        let origin = map.origin(id);
        if let (true, Some(span)) = (origin.role == role, origin.span) {
            // The optimizer may compare for two guards at once, so its guards take all since the last jump.
            let own = code[..at].iter().rev().take_while(|n| match map.profile {
                Profile::Optimized => !matches!(n.op, 0x56 | 0x57 | 0x5b),
                Profile::Default => ours(n, id),
            });
            out.push((map.text(span).to_owned(), own.map(|n| n.op).collect()));
        }
    }
    out
}

/// In both profiles the checks of two contracts are exactly the operators that can fail, listed by hand.
#[test]
#[ignore = "needs BARCHAN_SOLC"]
fn the_guards_of_quote_and_token_are_exactly_these() {
    let tmp = tempfile::tempdir().unwrap();
    for profile in Profile::ALL {
        let texts = |m: &Map, within: Option<&str>| {
            let mut out: Vec<String> = guards(m, Role::Arithmetic).into_iter().map(|(text, _)| text).collect();
            if let Some(names) = within {
                out.retain(|t| t.contains(names));
            }
            out.sort();
            out
        };
        let quote = map(tmp.path(), "arithmetic/real-quote", "quote", profile);
        // The arm of `x - 10` runs only for `x ≥ 10`, so the optimizer drops its check.
        let kept: &[&str] = match profile {
            Profile::Default => &["(x - 10)", "(x - 10) * 3", "x + 1"],
            Profile::Optimized => &["(x - 10) * 3", "x + 1"],
        };
        assert_eq!(texts(&quote, None), kept, "{profile}");

        // `spend` alone names its operands `x`.
        let token = map(tmp.path(), "token/real-token", "token", profile);
        let max = "340282366920938463463374607431768211455";
        let mut want = vec![
            "xh - ah".to_owned(),
            "xh - ah".to_owned(),
            "xh - ah - 1".to_owned(),
            "xl - al".to_owned(),
            format!("xl + ({max} - al)"),
            format!("xl + ({max} - al) + 1"),
        ];
        if profile == Profile::Optimized {
            // The plan's calls are word arithmetic there, with one check for each call (RFC 0032).
            want.clear();
        }
        want.sort();
        let x = |t: &String| t.starts_with('x');
        assert_eq!(texts(&token, None).into_iter().filter(x).collect::<Vec<_>>(), want, "{profile}");
    }
}

/// The comparison before each check's jump is one that its operator needs. The opcodes come from the bytecode alone.
#[test]
#[ignore = "needs BARCHAN_SOLC"]
fn guards_point_at_the_operators_they_guard() {
    const LT: u8 = 0x10;
    const GT: u8 = 0x11;
    let tmp = tempfile::tempdir().unwrap();
    let (mut seen, mut reused) = (0, 0);
    for (fixture, example) in EXPORTS {
        for profile in Profile::ALL {
            let m = map(tmp.path(), fixture, example, profile);
            for (shown, ops) in guards(&m, Role::Arithmetic) {
                seen += 1;
                let at = format!("{example} {profile} `{shown}`: {ops:x?}");
                assert!(shown.contains(['+', '-', '*']), "{at}");
                match ops.contains(&LT) || ops.contains(&GT) {
                    true => {}
                    false if profile == Profile::Optimized => reused += 1,
                    false => panic!("{at}"),
                }
            }
        }
    }
    assert!(seen > 400 && reused * 10 < seen, "{seen} guards, {reused} on a value compared earlier");
}

/// `yul` without what a map adds to it.
fn unmarked(yul: &str) -> String {
    let mut out = String::new();
    for line in yul.lines().filter(|l| !l.trim_start().starts_with("/// @")) {
        let mut rest = line;
        while let Some(i) = rest.find("/** @src ") {
            out.push_str(&rest[..i]);
            let end = i + rest[i..].find("*/ ").expect("a mark ends with a space") + 3;
            rest = &rest[end..];
        }
        out.push_str(rest);
        out.push('\n');
    }
    out
}

/// What a map compiles is the published Yul and location comments, nothing else.
#[test]
#[ignore = "needs BARCHAN_SOLC"]
fn a_map_adds_only_comments_to_a_program() {
    let tmp = tempfile::tempdir().unwrap();
    let solc = common::tools().0;
    for (name, fixture) in [("batch", "lang/real-batch_lib")] {
        let program = publish::read(&example_dir(name)).unwrap();
        let text = common::text(fixture);
        let export = barchan::mir::export::parse(&text).unwrap();
        for profile in Profile::ALL {
            let options = publish::Options {
                program: &program,
                name,
                export: Some((&export, text.as_bytes())),
                out_root: &tmp.path().join(profile.name()),
                solc: &solc,
                profile,
                proof: publish::unchecked_proof(),
                inputs: publish::source_digests(&program.sources),
            };
            let dir = publish::build(&options).unwrap().dir;
            let map = sourcemap::of_program(&publish::published(&dir).unwrap(), None, &solc).unwrap();
            let yul = std::fs::read_to_string(dir.join(format!("{name}.yul"))).unwrap();
            let (header, yul) = yul.split_once('\n').unwrap();
            assert!(header.starts_with("// Generated by barchan"), "only the file has it: {header}");
            assert!(map.yul != yul && map.origins.len() > 100);
            assert_eq!(unmarked(&map.yul), yul);
            // Control: a mark that is not a comment would show.
            assert_ne!(unmarked(&map.yul.replacen("/** @src", "/* @src", 1)), yul);
        }
    }
}
