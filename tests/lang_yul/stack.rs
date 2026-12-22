//! Programs that need more words than the EVM stack can reach. Expected values are computed here in `u128`.

use std::fmt::Write;

use crate::lang_common::Expect;
use crate::{Case, Suite, big, int, returns};

/// `f` takes `params` parameters and binds `locals` locals, all of them alive until the end.
fn wide_function(params: usize, locals: usize) -> String {
    let mut out = String::new();
    let list: Vec<String> = (0..params).map(|i| format!("p{i}: uint256")).collect();
    writeln!(out, "    fn wide({}) internal -> uint256 {{", list.join(", ")).unwrap();
    for j in 0..locals {
        writeln!(out, "        let {}l{j} = p{} * {} + step(p{});", mutable(j), j % params, j + 1, (j + 3) % params)
            .unwrap();
    }
    writeln!(
        out,
        "        for i in uint256(0)..3 {{ l0 += i * p{}; if i == 1 {{ continue; }} l1 += l0; }}",
        params - 1
    )
    .unwrap();
    let terms: Vec<String> = (0..locals).map(|j| format!("l{j}")).chain((0..params).map(|i| format!("p{i}"))).collect();
    writeln!(out, "        return {};\n    }}", terms.join(" + ")).unwrap();
    out
}

fn mutable(j: usize) -> &'static str {
    if j < 2 { "mut " } else { "" }
}

fn wide_value(p: &[u128], locals: usize) -> u128 {
    let n = p.len();
    let mut l: Vec<u128> = (0..locals).map(|j| p[j % n] * (j as u128 + 1) + p[(j + 3) % n] + 1).collect();
    for i in 0..3 {
        l[0] += i * p[n - 1];
        if i != 1 {
            l[1] += l[0];
        }
    }
    l.iter().chain(p).sum()
}

pub fn suite() -> Suite {
    let mut source = String::from(
        "struct Pt { x: uint256, y: int64 }\ncontract Stack {\n    event Wide(a: uint256, b: uint256, c: uint256, d: uint256, e: uint256, f: uint256, g: uint256, h: uint256);\n",
    );
    source.push_str("    fn step(x: uint256) internal -> uint256 { return x + 1; }\n");
    source.push_str(&wide_function(24, 40));
    source.push_str("    fn call_wide(a: uint256) external -> uint256 { return wide(");
    source.push_str(&(0..24).map(|i| format!("a + {i}")).collect::<Vec<_>>().join(", "));
    source.push_str("); }\n");

    // An entry point with 17 parameters of mixed types and more results than fit on the stack.
    let params: Vec<String> =
        (0..17).map(|i| format!("a{i}: {}", if i % 2 == 0 { "uint256" } else { "int16" })).collect();
    let sum = (0..17).step_by(2).map(|i| format!("a{i}")).collect::<Vec<_>>().join(" + ");
    writeln!(
        source,
        "    fn seventeen({}) external pure -> (uint256, int16, int16, bool, uint256, int16) {{ return ({sum}, a1, a15, a3 < a5, a16, a1 - a15); }}",
        params.join(", ")
    )
    .unwrap();

    // An `else if` chain with one arm per code, in a function that already spills.
    let locals: String = (0..20).map(|i| format!("let k{i} = x + {i}; ")).collect();
    let arms: String = (0..30).map(|i| format!("if c == {i} {{ return k{} * {i}; }} else ", i % 20)).collect();
    writeln!(
        source,
        "    fn arms(c: uint256, x: uint256) external pure -> uint256 {{ {locals}{arms}{{ return x; }} }}"
    )
    .unwrap();

    // Operands that nest to the right, so each waits for the next.
    let nested = |f: &dyn Fn(usize) -> String| (0..40).fold("x".to_owned(), |acc, i| format!("({} - {acc})", f(i)));
    writeln!(
        source,
        "    fn deep(x: int256) external pure -> int256 {{ return {}; }}",
        nested(&|i| format!("(x + {i})"))
    )
    .unwrap();
    writeln!(
        source,
        "    fn deep_calls(x: uint256) external -> uint256 {{ return {}; }}",
        (0..30).fold("step(x)".to_owned(), |acc, i| format!("step(x + {i}) + ({acc})"))
    )
    .unwrap();

    // Recursion with a spilled frame, structs, arrays, tuples and every kind of operand.
    source.push_str(
        r#"
    fn many(n: uint256, p: Pt, xs: [uint256; 4], a: uint256, b: uint256, c: uint256, mut d: uint256, mut e: Pt, g: bool)
        internal -> (uint256, Pt, [uint256; 4], bool)
    {
        let q0 = a + 1; let q1 = b + 1; let q2 = c + 1; let q3 = d + 1; let q4 = q0 + q1; let q5 = q2 + q3;
        let q6 = q4 * 2; let q7 = q5 * 2; let q8 = q6 + q7;
        let mut ys = xs;
        for x in xs { ys[x % 4] += x; d += g && x > 2 || x == 1 ? step(x) : 0; }
        for i in uint256(0)..4 { ys[i] += i; }
        e.x += p.x;
        e.y -= p.y;
        if n == 0 { return (q8 + d, e, ys, !g); }
        let (r, pt, zs, h) = many(n - 1, e, [xs[3], xs[0], xs[1], xs[2]], b, c, d, a, p, !g);
        (ys, e) = (zs, pt);
        ys[n] += r;
        return (q8 + q0 + q1 + q2 + q3 + d, e, ys, h);
    }
    fn run_many(n: uint256) external -> (uint256, uint256, int64, uint256, uint256, bool) {
        let (r, e, ys, h) = many(n, Pt { x: 3, y: -4 }, [1, 2, 3, 4], 1, 2, 3, 4, Pt { x: 5, y: 6 }, true);
        return (r, e.x, e.y, ys[0], ys[n], h);
    }
    fn emits(x: uint256) external { emit Wide(step(x), x + 1, x + 2, x + 3, x + 4, x + 5, x + 6, step(x + 7)); }
}
"#,
    );

    let mut cases = vec![];
    for a in [0u128, 5] {
        let p: Vec<u128> = (0..24).map(|i| a + i).collect();
        cases.push(Case::new("call_wide(uint256)", &[big(a as usize)], returns(&[big(wide_value(&p, 40) as usize)])));
    }
    let types: Vec<&str> = (0..17).map(|i| if i % 2 == 0 { "uint256" } else { "int16" }).collect();
    let signature = format!("seventeen({})", types.join(","));
    let args: Vec<_> = (0..17i64).map(|i| int(if i % 2 == 0 { i } else { -i })).collect();
    let want = [int(72), int(-1), int(-15), int(0), int(16), int(14)];
    cases.push(Case::new(&signature, &args, returns(&want)));
    let mut dirty = args.clone();
    dirty[15] = big(40000);
    cases.push(Case::new(&signature, &dirty, Expect::Rejects));
    for c in [0usize, 7, 29, 30] {
        let want = if c < 30 { (100 + c % 20) * c } else { 100 };
        cases.push(Case::new("arms(uint256,uint256)", &[big(c), big(100)], returns(&[big(want)])));
    }
    let x = 7i64;
    cases.push(Case::new("deep(int256)", &[int(x)], returns(&[int((0..40).fold(x, |acc, i| (x + i) - acc))])));
    let steps = (0..30).fold(8, |acc, i| acc + 8 + i);
    cases.push(Case::new("deep_calls(uint256)", &[big(7)], returns(&[big(steps)])));
    for n in 0..4 {
        let start = Many { n, p: (3, -4), xs: [1, 2, 3, 4], a: 1, b: 2, c: 3, d: 4, e: (5, 6), g: true };
        let (r, e, ys, h) = start.run();
        let want = [r, e.0, e.1, ys[0], ys[n], i64::from(h)].map(int);
        cases.push(Case::new("run_many(uint256)", &[big(n)], returns(&want)));
    }
    Suite { source, cases }
}

/// Functions with `params` parameters and 0 to 17 locals, one of which must be the first that spills.
pub fn boundary(params: usize) -> Suite {
    let mut source = String::from("contract Edge {\n");
    let mut cases = vec![];
    let list = |f: &dyn Fn(usize) -> String| (0..params).map(f).collect::<Vec<_>>().join(", ");
    for locals in 0..18 {
        writeln!(
            source,
            "    fn f{locals}({}) internal pure -> (uint256, uint256) {{",
            list(&|i| format!("p{i}: uint256"))
        )
        .unwrap();
        for j in 0..locals {
            let last = if j > 0 { format!("l{} * 2", j - 1) } else { "1".to_owned() };
            let param = if params > 0 { format!("p{}", j % params) } else { "3".to_owned() };
            writeln!(source, "        let l{j}: uint256 = {last} + {param};").unwrap();
        }
        let all: Vec<String> =
            (0..params).map(|i| format!("p{i}")).chain((0..locals).map(|j| format!("l{j}"))).collect();
        let sum = if all.is_empty() { "0".to_owned() } else { all.join(" + ") };
        writeln!(source, "        return ({sum}, {});\n    }}", all.first().map_or("0", String::as_str)).unwrap();
        let args = list(&|i| format!("x + {i}"));
        writeln!(
            source,
            "    fn g{locals}(x: uint256) external pure -> uint256 {{ let (a, b) = f{locals}({args}); return a + b; }}"
        )
        .unwrap();

        let p: Vec<usize> = (0..params).map(|i| 5 + i).collect();
        let mut l: Vec<usize> = vec![];
        for j in 0..locals {
            l.push(l.last().map_or(1, |v| v * 2) + if params > 0 { p[j % params] } else { 3 });
        }
        let all = [p, l].concat();
        let want = all.iter().sum::<usize>() + all.first().unwrap_or(&0);
        cases.push(Case::new(&format!("g{locals}(uint256)"), &[big(5)], returns(&[big(want)])));
    }
    Suite { source: source + "}\n", cases }
}

/// Statements that read a local again after something may have changed it. Each starts with `x` and `n` as given and
/// `r = 0`, and returns `r`. The results are for `(x, n)` = `(true, 1)`, `(false, 1)`, `(true, 0)` and `(false, 0)`:
/// a condition, a bound and a copied array are evaluated once, and one arm of an `if` runs.
const REREADS: [(&str, &str, [usize; 4]); 16] = [
    ("word", "if x { x = false; r += 1; } else { r += 100; }", [1, 100, 1, 100]),
    ("chain", "if n == 0 { r = 7; } else if x { x = false; r += 1; } else { r += 100; }", [1, 100, 7, 7]),
    (
        "chain_head",
        "let mut y = false; if x { x = false; y = true; r += 1; } else if y { r += 10; } else { r += 100; }",
        [1, 100, 1, 100],
    ),
    ("element", "let mut a = [x, !x]; if a[0] { a[0] = false; r += 1; } else { r += 100; }", [1, 100, 1, 100]),
    (
        "field",
        "let mut s = Flag { on: x, at: n }; if s.on { s.on = false; r += 1; } else { r += 100; }",
        [1, 100, 1, 100],
    ),
    ("whole", "let mut a = [x, !x]; if a[0] { a = [false, false]; r += 1; } else { r += 100; }", [1, 100, 1, 100]),
    ("nested", "if x { if n == 1 { x = false; } r += 1; } else { r += 100; }", [1, 100, 1, 100]),
    ("parameter", "r = parameter(x, 1, 2, 3);", [1, 100, 1, 100]),
    ("short_circuit", "if x && n == 1 || !x { x = !x; r += 1; } else { r += 100; }", [1, 1, 100, 1]),
    ("ternary", "if x ? n == 1 : n == 0 { n = 5; x = !x; r += 1; } else { r += 100; }", [1, 100, 100, 1]),
    // Bounds of 4 and 3: the body changes the local each came from.
    ("range", "let mut m = n + 3; for i in n..m { m = 1; n = 9; r = r * 10 + i; }", [123, 123, 12, 12]),
    ("each", "let mut a = [n, 2, 3]; for v in a { a[2] = 9; r = r * 10 + v; }", [123, 123, 23, 23]),
    (
        "targets",
        "let mut a = [n, 5, 6]; let mut j: uint256 = 0; (j, a[j]) = (2, 7); r = a[0] * 100 + a[2] * 10 + j;",
        [172, 172, 72, 72],
    ),
    ("swap", "let mut m = n + 4; (n, m) = (m, n); r = n * 10 + m;", [51, 51, 40, 40]),
    // The value reads the index before the call, and the call's parameter is its own copy.
    ("compound", "let mut a = [1, n + 1]; a[n] += bump(n) + n; r = a[0] * 10 + a[1];", [15, 15, 21, 21]),
    ("call", "let q = pair(n, bump(n), n); n = 8; r = q;", [121, 121, 10, 10]),
];

/// `REREADS`, each in a function that fits the stack and in one that does not.
pub fn rereads() -> Suite {
    let mut source = String::from("struct Flag { on: bool, at: uint256 }\ncontract Rereads {\n");
    source.push_str("    fn bump(mut k: uint256) internal pure -> uint256 { k += 1; return k; }\n");
    source.push_str(
        "    fn pair(a: uint256, b: uint256, c: uint256) internal pure -> uint256 { return a * 100 + b * 10 + c; }\n",
    );
    let extra = |locals: usize| -> (String, String) {
        let lets = (0..locals).map(|i| format!("let k{i} = start + {i}; ")).collect();
        (lets, (0..locals).map(|i| format!(" + k{i}")).collect())
    };
    let (lets, sum) = extra(20);
    writeln!(
        source,
        "    fn parameter(mut x: bool, start: uint256, b: uint256, c: uint256) internal pure -> uint256 {{ {lets}let mut r: uint256 = 0; if x {{ x = false; r += 1; }} else {{ r += 100; }} require(b + c{sum} == 215); return r; }}",
    )
    .unwrap();
    let mut cases = vec![];
    for (name, body, wants) in REREADS {
        for locals in [0, 20] {
            let (lets, sum) = extra(locals);
            writeln!(
                source,
                "    fn {name}_{locals}(p: bool, start: uint256) external pure -> (uint256, uint256) {{ let mut x = p; let mut n = start; let mut r: uint256 = 0; {lets}{body} return (r, start{sum}); }}"
            )
            .unwrap();
            for ((x, n), want) in [(1, 1), (0, 1), (1, 0), (0, 0)].into_iter().zip(wants) {
                let sum = n + (0..locals).map(|i| n + i).sum::<usize>();
                let signature = format!("{name}_{locals}(bool,uint256)");
                cases.push(Case::new(&signature, &[big(x), big(n)], returns(&[big(want), big(sum)])));
            }
        }
    }
    Suite { source: source + "}\n", cases }
}

/// The function `many` in Rust, whose tuples and arrays are values too.
struct Many {
    n: usize,
    p: (i64, i64),
    xs: [i64; 4],
    a: i64,
    b: i64,
    c: i64,
    d: i64,
    e: (i64, i64),
    g: bool,
}

impl Many {
    fn run(self) -> (i64, (i64, i64), [i64; 4], bool) {
        let Many { n, p, xs, a, b, c, mut d, mut e, g } = self;
        let first = a + b + c + d + 4;
        let q8 = first * 2;
        let mut ys = xs;
        for x in xs {
            ys[x as usize % 4] += x;
            if (g && x > 2) || x == 1 {
                d += x + 1;
            }
        }
        for (i, y) in ys.iter_mut().enumerate() {
            *y += i as i64;
        }
        e = (e.0 + p.0, e.1 - p.1);
        if n == 0 {
            return (q8 + d, e, ys, !g);
        }
        let next = Many { n: n - 1, p: e, xs: [xs[3], xs[0], xs[1], xs[2]], a: b, b: c, c: d, d: a, e: p, g: !g };
        let (r, pt, mut zs, h) = next.run();
        zs[n] += r;
        (q8 + first + d, pt, zs, h)
    }
}
