//! RFC 0018: the pool's independent model, its multi-contract scenarios and the Solidity reference runs.
//!
//! The tools-free tests drive `oracle::world::World` through the rendered `rattle/examples/pool/SCENARIOS` and
//! compare RFC 0018's acceptance examples with hand-derived values, check that the seeded histories reach both
//! outcomes of every method with the accounting invariants intact, and keep the recorded file in step with its
//! sources. The ignored tests need the pinned solc and Anvil: they run the whole file on the hand-written
//! `ReferencePool.sol` with the reference token, then with the Rattle token plans, and show that a fee-less
//! pool and a pool that ignores a token's return data are rejected. Then they run it on the Rattle `pool` and
//! `pool_alt` plans over the real pool export with the Rattle token plans, and show that six mutants covering
//! creation and runtime are rejected at the step that exposes each. Those runs are not proved: use
//! `rattle-evm test rattle/examples/pool`, which builds and proves the pool and both tokens.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use num_bigint::BigUint;
use serde_json::Value;

use rattle_evm::address::Address;
use rattle_evm::artifacts;
use rattle_evm::codegen;
use rattle_evm::codegen::abi::keccak256;
use rattle_evm::evmtest::{self, ArtifactSet, Report};
use rattle_evm::oracle::pool::{self, CAP, Target};
use rattle_evm::oracle::world::{Kind, Outcome, World};
use rattle_evm::oracle::{ExpectedLog, Oracle};
use rattle_evm::scenarios::{Action, Deployments, LineKind};
use rattle_evm::tools::solc::{self, Profile};
use rattle_evm::word::to_word;

use common::{
    declared, edit_fn, example_dir, load, manifest, publish, publish_with, snapshot, swap_bytecode, tools, wrapper,
    write_manifest,
};

/// The SCENARIOS accounts. Alice is `a` and Bob `b`, which differ only above the low 128 bits; `e` holds no
/// code and stands in for a token that has none.
const ACCOUNTS: [(&str, &str); 5] = [
    ("a", "0x1111111111111111111111111111111111111111"),
    ("b", "0x2222222211111111111111111111111111111111"),
    ("c", "0x3333333333333333333333333333333333333333"),
    ("e", "0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0"),
    ("zero", "0x0000000000000000000000000000000000000000"),
];

/// The number of lines `seeded` writes before a section's own steps.
const SETUP: usize = 10;

/// The two pool crates, which run the same transactions at their own roots.
const POOLS: [&str; 2] = ["pool", "pool_alt"];

/// Each contract name and the artifact set it deploys, with the pool from the crate `pool`.
fn contracts(pool: &str) -> [(&str, &str); 4] {
    [("X", "token"), ("Y", "token_alt"), ("P", pool), ("D", "double")]
}

/// 2¹¹³, each token's supply: more than `CAP`, so the cap and not a balance rejects a deposit of `CAP + 1`.
const SUPPLY: &str = "10384593717069655257060992658440192";
/// 10³², seed 1's supply: below `CAP`, but enough to bring a reserve near it.
const HISTORY_SUPPLY: &str = "100000000000000000000000000000000";
/// 2⁸⁰.
const TWO_80: &str = "1208925819614629174706176";

fn n(v: &str) -> BigUint {
    v.parse().unwrap()
}

fn cap() -> String {
    CAP.to_string()
}

fn address(name: &str) -> Address {
    Address::parse(ACCOUNTS.iter().find(|(n, _)| *n == name).expect("a listed account").1).unwrap()
}

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn fixture(name: &str) -> PathBuf {
    root().join("tests/fixtures/pool").join(name)
}

fn oracle(path: &Path) -> Oracle {
    Oracle::parse(&std::fs::read_to_string(path).unwrap()).unwrap()
}

/// The ORACLE of each set: the token and pool examples' own, and the double's fixture.
fn oracles() -> BTreeMap<&'static str, Oracle> {
    let mut out: BTreeMap<&'static str, Oracle> = ["token", "token_alt", "pool", "pool_alt"]
        .into_iter()
        .map(|n| (n, oracle(&example_dir(n).join("ORACLE"))))
        .collect();
    out.insert("double", oracle(&fixture("double.ORACLE")));
    out
}

/// The deployment lines of a pool over `(tx, ty)`, created in that order, or `ty` first when `swapped`.
fn deploy_pool(tx: &str, ty: &str, swapped: bool) -> Vec<String> {
    let tokens = if swapped { [ty, tx] } else { [tx, ty] };
    let mut out: Vec<String> = tokens.iter().map(|t| format!("deploy {t} a a {SUPPLY}")).collect();
    out.push(format!("deploy P a {tx} {ty}"));
    out
}

/// D4's initial state: a pool over `(tx, ty)` seeded by Alice with `x` and `y`, Bob holding 2⁸¹ of each token,
/// and both approving the pool for `CAP` of each.
fn seeded(tx: &str, ty: &str, swapped: bool, x: &str, y: &str) -> Vec<String> {
    let mut out = deploy_pool(tx, ty, swapped);
    for t in [tx, ty] {
        out.push(format!("transfer {t} a b 2417851639229258349412352"));
    }
    for who in ["a", "b"] {
        for t in [tx, ty] {
            out.push(format!("approve {t} {who} P {}", cap()));
        }
    }
    out.push(format!("seed P a {x} {y}"));
    out
}

/// One `SCENARIOS` section: a title, which its comment line starts with, and its lines.
type Section = (String, Vec<String>);

/// How a section names its deployments: the pool's X created first with `token`'s layout, or second with
/// `token_alt`'s.
const IN_ORDER: &str = "X then Y";
const SWAPPED: &str = "Y as the pool's X, created second";

/// RFC 0018's acceptance examples and the cap boundaries, over the pool's tokens `tx` and `ty`, created in that
/// order unless `swapped`.
fn examples(tx: &str, ty: &str, swapped: bool) -> Vec<Section> {
    let variant = if swapped { SWAPPED } else { IN_ORDER };
    let s = |x: &str, y: &str| seeded(tx, ty, swapped, x, y);
    let with = |mut lines: Vec<String>, more: &[String]| {
        lines.extend(more.iter().cloned());
        lines
    };
    let two_80_less = (n(TWO_80) - 1u8).to_string();
    let c = cap();
    let minus = |k: u32| (&*CAP - k).to_string();
    vec![
        (
            format!("D4 row 1 ({variant}): swap 100 X with minimum 906 Y"),
            with(s("1000", "10000"), &["swap-x-for-y P a 100 906".into()]),
        ),
        (
            format!("D4 row 2 ({variant}): minimum 907 Y, or only 99 X approved"),
            with(
                s("1000", "10000"),
                &["swap-x-for-y P a 100 907".into(), format!("approve {tx} a P 99"), "swap-x-for-y P a 100 906".into()],
            ),
        ),
        (
            format!("D4 row 3 ({variant}): 1 Y rounds to zero, 100 Y pays 9 X"),
            with(s("1000", "10000"), &["swap-y-for-x P a 1 0".into(), "swap-y-for-x P a 100 0".into()]),
        ),
        (
            format!("D4 row 4a ({variant}): 2^80 X into 2^80 X and 1997 Y"),
            with(s(TWO_80, "1997"), &[format!("swap-x-for-y P b {TWO_80} 0")]),
        ),
        (
            format!("D4 row 4b ({variant}): 2^80 - 1 X into 2^80 X and 1997 Y"),
            with(s(TWO_80, "1997"), &[format!("swap-x-for-y P b {two_80_less} 0")]),
        ),
        (
            format!("D4 row 5 ({variant}): add and burn 10 shares after the 906 swap"),
            with(
                s("1000", "10000"),
                &[
                    "swap-x-for-y P a 100 906".into(),
                    "add-liquidity P b 10 10 91".into(),
                    "add-liquidity P b 10 11 90".into(),
                    "add-liquidity P b 10 11 91".into(),
                    "remove-liquidity P b 10 12 90".into(),
                    "remove-liquidity P b 10 11 91".into(),
                    "remove-liquidity P b 11 11 90".into(),
                    "remove-liquidity P b 10 11 90".into(),
                    "remove-liquidity P a 1000 1100 9095".into(),
                    "seed P b 1 1".into(),
                ],
            ),
        ),
        (format!("cap on deposits ({variant}): seed CAP + 1, then CAP"), {
            let mut lines = deploy_pool(tx, ty, swapped);
            lines.extend([format!("approve {tx} a P {c}"), format!("approve {ty} a P {c}")]);
            lines.extend([
                format!("seed P a {} 1", &*CAP + 1u8),
                format!("seed P a 1 {}", &*CAP + 1u8),
                format!("seed P a {c} {c}"),
                "swap-x-for-y P a 1 0".into(),
                "seed P a 1 1".into(),
            ]);
            lines
        }),
        (
            format!("cap on shares ({variant}): add up to CAP shares, then one more"),
            with(
                s("1000", "1000"),
                &[
                    format!("add-liquidity P a {} {c} {c}", minus(999)),
                    format!("add-liquidity P a {} {c} {c}", minus(1000)),
                    format!("add-liquidity P a 1 {c} {c}"),
                ],
            ),
        ),
        (
            format!("cap on swaps ({variant}): x + d up to CAP, then one more"),
            with(
                s("1000", "10000"),
                &[
                    format!("swap-x-for-y P a {} 0", minus(999)),
                    format!("swap-x-for-y P a {} 0", minus(1000)),
                    "swap-x-for-y P a 1 0 value 1".into(),
                    "swap-y-for-x P b 1 1 value 1".into(),
                ],
            ),
        ),
    ]
}

/// The misbehaving doubles of the table in `src/oracle/double.rs`, and a token without code.
fn failures() -> Vec<Section> {
    let c = cap();
    let pool_over_double = |mode: u32, nth: u32| -> Vec<String> {
        vec![
            format!("deploy D a a {SUPPLY} {mode} {nth}"),
            format!("deploy X a a {SUPPLY}"),
            "deploy P a X D".into(),
            "transfer X a b 1000000".into(),
            format!("approve X a P {c}"),
            format!("approve D a P {c}"),
            format!("approve X b P {c}"),
            format!("approve D b P {c}"),
        ]
    };
    let mut out = vec![
        ("constructor: two distinct tokens with code".to_owned(), {
            let mut lines = vec![format!("deploy X a a {SUPPLY}"), format!("deploy Y a a {SUPPLY}")];
            lines.extend(
                ["deploy P a X X", "deploy P a zero Y", "deploy P a X zero", "deploy P a X Y value 1"]
                    .map(String::from),
            );
            lines.push(format!("deploy-args P a 0x{}", "00".repeat(32)));
            lines.push(format!("deploy-args P a 0x01{}{}{}", "00".repeat(11), "11".repeat(20), "00".repeat(32)));
            lines.push("deploy P a X Y".into());
            lines
        }),
        ("a token without code".to_owned(), {
            let mut lines =
                vec![format!("deploy X a a {SUPPLY}"), "deploy P a X e".into(), format!("approve X a P {c}")];
            lines.extend(["seed P a 1000 10000", "deploy P a e X", "seed P a 1000 10000"].map(String::from));
            lines
        }),
        ("D4 row 6: false on the second transferFrom of a deposit".to_owned(), {
            let mut lines = pool_over_double(1, 1);
            lines.push("seed P a 1000 10000".into());
            lines
        }),
        ("false on a later deposit, until a direct call takes the count".to_owned(), {
            let mut lines = pool_over_double(1, 2);
            lines.extend(
                [
                    "seed P a 1000 10000",
                    "add-liquidity P a 10 100 1000",
                    "transfer D a b 1",
                    "add-liquidity P a 10 100 1000",
                ]
                .map(String::from),
            );
            lines
        }),
    ];
    for (mode, what) in [(2, "no data"), (3, "31 bytes"), (4, "64 bytes"), (5, "a dirty bool 2"), (6, "a revert")] {
        let mut lines = pool_over_double(mode, 2);
        lines.extend(
            [
                "seed P a 1000 10000",
                "swap-x-for-y P b 100 0",
                "swap-y-for-x P a 100 0",
                "remove-liquidity P a 10 0 0",
                "transfer D a b 1",
                "approve D b P 7",
                "swap-x-for-y P b 100 0",
            ]
            .map(String::from),
        );
        out.push((format!("mode {mode}, {what}, on the second call"), lines));
        let mut lines = pool_over_double(mode, 0);
        lines.extend(["seed P a 1000 10000", "transfer D a b 1", "transfer-from P a a b 0"].map(String::from));
        out.push((format!("mode {mode}, {what}, on every call"), lines));
    }
    out
}

/// The seeded histories: seed 1 with three providers over 10³² of each token, X created first; seed 2 with two
/// providers over 10²¹, Y created first and the pool's X.
fn histories() -> Vec<(u64, &'static str, &'static str, bool, Vec<pool::Step>)> {
    let providers = |names: &[&str]| names.iter().map(|x| address(x)).collect::<Vec<_>>();
    vec![
        (1, "X", "Y", false, pool::history(1, &providers(&["a", "b", "c"]), &n(HISTORY_SUPPLY), 240)),
        (2, "Y", "X", true, pool::history(2, &providers(&["a", "b"]), &n("1000000000000000000000"), 240)),
    ]
}

/// The name of `a` in a rendered history: an account, or the pool.
fn name(a: &Address) -> &'static str {
    if *a == Target::Pool.address() {
        return "P";
    }
    ACCOUNTS.iter().find(|(_, x)| Address::parse(x).unwrap() == *a).expect("a listed account").0
}

/// One history step as a `SCENARIOS` line, with X and Y named `tx` and `ty`.
fn line(step: &pool::Step, tx: &str, ty: &str) -> String {
    let token = match step.target {
        Target::X => tx,
        Target::Y => ty,
        Target::Pool => "P",
    };
    let who = name(&step.caller);
    let text = match &step.action {
        Action::Transfer { to, amount } => format!("transfer {token} {who} {} {amount}", name(to)),
        Action::Approve { spender, amount } => format!("approve {token} {who} {} {amount}", name(spender)),
        Action::Swap { x_for_y, amount_in, min_out } => {
            let op = if *x_for_y { "swap-x-for-y" } else { "swap-y-for-x" };
            format!("{op} P {who} {amount_in} {min_out}")
        }
        Action::Seed { amount_x, amount_y } => format!("seed P {who} {amount_x} {amount_y}"),
        Action::AddLiquidity { shares, max_x, max_y } => format!("add-liquidity P {who} {shares} {max_x} {max_y}"),
        Action::RemoveLiquidity { shares, min_x, min_y } => {
            format!("remove-liquidity P {who} {shares} {min_x} {min_y}")
        }
        other => panic!("a pool history has no {other:?}"),
    };
    if step.value == 0 { text } else { format!("{text} value {}", step.value) }
}

/// RFC 0024's halfway-failing deposit exercise, varied-provider opposite-swap exercise, and empty-pool
/// `seed(CAP, 1)` boundary, over the pool's tokens `tx` and `ty`, created in that order unless `swapped`.
fn lifecycle(tx: &str, ty: &str, swapped: bool) -> Vec<Section> {
    let variant = if swapped { SWAPPED } else { IN_ORDER };
    let c = cap();
    let over_cap = (&*CAP + 1u8).to_string();
    vec![
        (
            format!(
                "RFC 0024 halfway-failing deposit ({variant}): X pull succeeds, Y pull fails, retry, drain, re-seed"
            ),
            {
                let mut lines = deploy_pool(tx, ty, swapped);
                lines.extend([
                    format!("transfer {tx} a b 10000"),
                    format!("transfer {ty} a b 10000"),
                    format!("approve {tx} a P {c}"),
                    format!("approve {ty} a P {c}"),
                    "seed P a 1000 10000".into(),
                    "swap-x-for-y P a 100 906".into(),
                    format!("approve {tx} b P 11"),
                    format!("approve {ty} b P 90"),
                    "add-liquidity P b 10 11 91".into(),
                    format!("approve {ty} b P 91"),
                    "add-liquidity P b 10 11 91".into(),
                    "remove-liquidity P b 10 11 91".into(),
                    "remove-liquidity P b 10 11 90".into(),
                    "remove-liquidity P a 1000 1100 9095".into(),
                    format!("approve {tx} b P {c}"),
                    format!("approve {ty} b P {c}"),
                    "seed P b 1 1".into(),
                ]);
                lines
            },
        ),
        (
            format!(
                "RFC 0024 varied-provider Y-for-X lifecycle ({variant}): Bob seeds and swaps Y for X, Alice hits halfway-failing add, drain, re-seed"
            ),
            {
                let mut lines = deploy_pool(tx, ty, swapped);
                lines.extend([
                    format!("transfer {tx} a b 100000"),
                    format!("transfer {ty} a b 100000"),
                    format!("approve {tx} b P {c}"),
                    format!("approve {ty} b P {c}"),
                    "seed P b 10000 1000".into(),
                    "swap-y-for-x P b 100 906".into(),
                    format!("approve {tx} a P 91"),
                    format!("approve {ty} a P 10"),
                    "add-liquidity P a 100 91 11".into(),
                    format!("approve {ty} a P 11"),
                    "add-liquidity P a 100 91 11".into(),
                    "remove-liquidity P a 100 91 11".into(),
                    "remove-liquidity P a 100 90 11".into(),
                    "remove-liquidity P b 10000 9095 1100".into(),
                    format!("approve {tx} a P {c}"),
                    format!("approve {ty} a P {c}"),
                    "seed P a 1 1".into(),
                ]);
                lines
            },
        ),
        (format!("RFC 0024 empty-pool CAP seed boundary ({variant}): CAP + 1 X reverts, CAP X and 1 Y succeeds"), {
            let mut lines = deploy_pool(tx, ty, swapped);
            lines.extend([
                format!("approve {tx} a P {SUPPLY}"),
                format!("approve {ty} a P {SUPPLY}"),
                format!("seed P a {over_cap} 1"),
                format!("seed P a {c} 1"),
            ]);
            lines
        }),
    ]
}

/// Every section of the file, in order.
fn sections() -> Vec<Section> {
    let mut out = examples("X", "Y", false);
    out.extend(examples("Y", "X", true));
    out.extend(lifecycle("X", "Y", false));
    out.extend(lifecycle("Y", "X", true));
    out.extend(failures());
    for (seed, tx, ty, swapped, steps) in histories() {
        let supply = if seed == 1 { HISTORY_SUPPLY.to_owned() } else { "1000000000000000000000".to_owned() };
        let tokens = if swapped { [ty, tx] } else { [tx, ty] };
        let mut lines: Vec<String> = tokens.iter().map(|t| format!("deploy {t} a a {supply}")).collect();
        lines.push(format!("deploy P a {tx} {ty}"));
        lines.extend(steps.iter().map(|s| line(s, tx, ty)));
        let title = format!("Seeded history: SplitMix64 seed {seed}, {} calls (oracle::pool::history)", steps.len());
        out.push((title, lines));
    }
    out
}

/// Renders the `SCENARIOS` of the crate `pool`. The file is derived, never edited.
fn render(pool: &str) -> String {
    let mut out = vec![
        "# RFC 0018: the pool's transactions over two tokens, inputs only. The ORACLE models compute every result."
            .to_owned(),
        "# Generated by tests/pool.rs from D4's examples, the token doubles and the seeded histories; rerun with"
            .to_owned(),
        "# RATTLE_EVM_BLESS=1 to record. A contract name stands for its latest deployment's address.".to_owned(),
    ];
    out.extend(ACCOUNTS.iter().map(|(n, a)| format!("account {n} {a}")));
    out.extend(contracts(pool).iter().map(|(n, s)| format!("contract {n} {s}")));
    for (title, lines) in sections() {
        out.push(String::new());
        out.push(format!("# {title}."));
        out.extend(lines);
    }
    out.join("\n") + "\n"
}

/// One step as the model ran it: its section, its text, what it did (`None` for a revert) and the world and
/// deployments after it.
struct Row {
    section: String,
    text: String,
    outcome: Option<Outcome>,
    world: World,
    current: BTreeMap<String, Address>,
}

impl Row {
    fn bal(&self, token: Address, who: Address) -> BigUint {
        self.world.ledger(&token).unwrap().balance_of(who)
    }

    fn allow(&self, token: Address, owner: Address, spender: Address) -> BigUint {
        self.world.ledger(&token).unwrap().allowance(owner, spender)
    }

    fn total_shares(&self) -> BigUint {
        self.world.pool(&self.current["P"]).unwrap().total_shares()
    }

    fn shares(&self, who: Address) -> BigUint {
        self.world.pool(&self.current["P"]).unwrap().shares_of(who)
    }
}

/// Runs the rendered `pool` `SCENARIOS` through the world model once per test binary and caches the rows.
fn model_rows() -> &'static [Row] {
    static ROWS: OnceLock<Vec<Row>> = OnceLock::new();
    ROWS.get_or_init(|| drive(&render("pool")))
}

/// Runs `text` through the world model alone, placing the k-th successful deployment at an address made of
/// the byte `0x40 + k`. Every step must keep the accounting invariants.
fn drive(text: &str) -> Vec<Row> {
    let d = Deployments::parse(text).unwrap();
    let kinds: BTreeMap<&str, Kind> = oracles().iter().map(|(s, o)| (*s, Kind::of(o).unwrap())).collect();
    let titles: Vec<&str> = text.lines().collect();
    let (mut world, mut current) = (World::default(), BTreeMap::<String, Address>::new());
    let mut rows = vec![];
    let mut created = 0u8;
    for line in &d.steps {
        let section = titles[..line.line].iter().rev().find(|l| l.starts_with("# ")).unwrap().to_string();
        let lookup = |name: &str| current.get(name).copied();
        let outcome = match &line.kind {
            LineKind::Deploy(creation) => {
                let kind = kinds[d.set(&line.contract).unwrap()];
                let args = d.creation_args(creation, kind.constructor(), &lookup).unwrap();
                let at = Address([0x40 + created; 20]);
                world.deploy(kind, at, &args, line.value).map(|(next, out)| {
                    created += 1;
                    world = next;
                    current.insert(line.contract.clone(), at);
                    out
                })
            }
            LineKind::Call(words) => {
                let action = d.action(words, &lookup).unwrap();
                let to = current[&line.contract];
                world.call(to, line.sender, &action, line.value).unwrap().map(|(next, out)| {
                    world = next;
                    out
                })
            }
        };
        world.invariant().unwrap_or_else(|e| panic!("after `{}`: {e}", line.text));
        rows.push(Row { section, text: line.text.clone(), outcome, world: world.clone(), current: current.clone() });
    }
    rows
}

/// The rows of the section whose comment starts with `# {title}`.
fn section<'a>(rows: &'a [Row], title: &str) -> Vec<&'a Row> {
    let found: Vec<&Row> = rows.iter().filter(|r| r.section.starts_with(&format!("# {title}"))).collect();
    assert!(!found.is_empty(), "no section `{title}`");
    found
}

/// The one row with `text` in the section `title`.
fn row<'a>(rows: &'a [Row], title: &str, text: &str) -> &'a Row {
    let found: Vec<&Row> = section(rows, title).into_iter().filter(|r| r.text == text).collect();
    assert_eq!(found.len(), 1, "`{text}` in `{title}`");
    found[0]
}

/// Walks a `SCENARIOS` section forward by exact step text, eliminating brittle step indices.
struct Cursor<'a> {
    title: String,
    rows: Vec<&'a Row>,
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn new(rows: &'a [Row], title: &str) -> Self {
        Self { title: title.to_owned(), rows: section(rows, title), pos: 0 }
    }

    fn next_at(&mut self, text: &str) -> (usize, &'a Row) {
        let offset = self.rows[self.pos..]
            .iter()
            .position(|r| r.text == text)
            .unwrap_or_else(|| panic!("`{text}` not found after step {} in `{}`", self.pos, self.title));
        let idx = self.pos + offset;
        self.pos = idx + 1;
        (idx, self.rows[idx])
    }

    fn next(&mut self, text: &str) -> &'a Row {
        self.next_at(text).1
    }

    fn ok(&mut self, text: &str) -> (&'a Row, &'a Outcome) {
        let r = self.next(text);
        let out = r.outcome.as_ref().unwrap_or_else(|| panic!("expected `{text}` to succeed in `{}`", self.title));
        (r, out)
    }

    fn revert(&mut self, text: &str) -> &'a Row {
        let (idx, r) = self.next_at(text);
        assert!(r.outcome.is_none(), "expected `{text}` to revert in `{}`", self.title);
        assert!(idx > 0, "revert `{text}` has no preceding step in `{}`", self.title);
        assert_eq!(
            r.world,
            self.rows[idx - 1].world,
            "revert `{text}` must roll back every state change in `{}`",
            self.title
        );
        r
    }
}

fn words(values: &[u64]) -> Vec<u8> {
    values.iter().flat_map(|v| to_word(&BigUint::from(*v))).collect()
}

fn reserves(r: &Row) -> (BigUint, BigUint) {
    r.world.pool(&r.current["P"]).unwrap().reserves()
}

/// A token's `Transfer` log, encoded by hand from the ERC-20 event signature.
fn transfer(emitter: Address, from: Address, to: Address, value: impl Into<BigUint>) -> (Address, ExpectedLog) {
    let topics = vec![keccak256(b"Transfer(address,address,uint256)"), from.word(), to.word()];
    (emitter, ExpectedLog { topics, data: to_word(&value.into()).to_vec() })
}

fn deposit_log(
    pool: Address,
    provider: Address,
    shares: impl Into<BigUint>,
    amount_x: impl Into<BigUint>,
    amount_y: impl Into<BigUint>,
) -> (Address, ExpectedLog) {
    let topics = vec![keccak256(b"Deposit(address,uint256,uint256,uint256)"), provider.word()];
    let data = [shares.into(), amount_x.into(), amount_y.into()].iter().flat_map(to_word).collect();
    (pool, ExpectedLog { topics, data })
}

fn withdraw_log(pool: Address, provider: Address, shares: u64, amount_x: u64, amount_y: u64) -> (Address, ExpectedLog) {
    let topics = vec![keccak256(b"Withdraw(address,uint256,uint256,uint256)"), provider.word()];
    (pool, ExpectedLog { topics, data: words(&[shares, amount_x, amount_y]) })
}

fn swap_log(pool: Address, trader: Address, amount_in: u64, amount_out: u64, x_for_y: bool) -> (Address, ExpectedLog) {
    let topics = vec![keccak256(b"Swap(address,uint256,uint256,bool)"), trader.word()];
    (pool, ExpectedLog { topics, data: words(&[amount_in, amount_out, u64::from(x_for_y)]) })
}

/// D4 row 1, in both deployment orders and layouts: 906 Y for 100 X, exactly 100 X of allowance spent, reserves
/// (1100, 9094), and the product rising from 10,000,000 to 10,003,400. The logs are X's pull, Y's payout and
/// then the pool's `Swap`, each from its own contract.
#[test]
fn row_1_pays_906() {
    let rows = model_rows();
    for (variant, tx, ty) in [(IN_ORDER, "X", "Y"), (SWAPPED, "Y", "X")] {
        let title = format!("D4 row 1 ({variant})");
        let r = row(rows, &title, "swap-x-for-y P a 100 906");
        let out = r.outcome.as_ref().expect("the swap succeeds");
        assert_eq!(out.output, words(&[906]));
        let (a, p, x, y) = (address("a"), r.current["P"], r.current[tx], r.current[ty]);
        assert_eq!(
            out.logs,
            vec![transfer(x, a, p, 100u64), transfer(y, p, a, 906u64), swap_log(p, a, 100, 906, true)]
        );
        assert_eq!(reserves(r), (BigUint::from(1100u32), BigUint::from(9094u32)));
        let (rx, ry) = reserves(r);
        assert_eq!(rx * ry, BigUint::from(10_003_400u32));
        let before = row(rows, &title, "seed P a 1000 10000").allow(x, a, p);
        assert_eq!(r.allow(x, a, p), before - 100u8, "exactly 100 X of allowance");
        assert_eq!(r.bal(x, p), BigUint::from(1100u32));
        assert_eq!(out.writes.len(), 3, "X, Y and the pool write");
    }
}

/// D4 rows 2 and 3: a minimum of 907, an allowance of 99 and an output that rounds to zero each revert and
/// change nothing; 100 Y pays 9 X.
#[test]
fn rows_2_and_3_revert_or_pay_9() {
    let rows = model_rows();
    for variant in [IN_ORDER, SWAPPED] {
        let title = format!("D4 row 2 ({variant})");
        let reverted: Vec<&str> =
            section(rows, &title).iter().filter(|r| r.outcome.is_none()).map(|r| r.text.as_str()).collect();
        assert_eq!(reverted, ["swap-x-for-y P a 100 907", "swap-x-for-y P a 100 906"]);
        let rows2 = section(rows, &title);
        let last = rows2.last().unwrap();
        assert_eq!(reserves(last), (BigUint::from(1000u32), BigUint::from(10_000u32)));
        let title = format!("D4 row 3 ({variant})");
        assert!(row(rows, &title, "swap-y-for-x P a 1 0").outcome.is_none());
        assert_eq!(row(rows, &title, "swap-y-for-x P a 100 0").outcome.as_ref().unwrap().output, words(&[9]));
    }
}

/// D4 row 4: with reserves of 2⁸⁰ X and 1,997 Y, 2⁸⁰ X pays 997 Y and one unit less pays 996.
#[test]
fn row_4_pays_997_and_996() {
    let rows = model_rows();
    for variant in [IN_ORDER, SWAPPED] {
        let a = row(rows, &format!("D4 row 4a ({variant})"), &format!("swap-x-for-y P b {TWO_80} 0"));
        assert_eq!(a.outcome.as_ref().unwrap().output, words(&[997]));
        let less = format!("swap-x-for-y P b {} 0", n(TWO_80) - 1u8);
        let b = row(rows, &format!("D4 row 4b ({variant})"), &less);
        assert_eq!(b.outcome.as_ref().unwrap().output, words(&[996]));
    }
}

/// D4 row 5: after the 906 swap Bob adds 10 shares for (11, 91) and burns them for (11, 90); each bound one
/// unit tighter reverts. Alice then burns all 1,000 shares for (1100, 9095), which empties the pool, and Bob
/// can seed it again.
#[test]
fn row_5_adds_and_burns_10_shares() {
    let rows = model_rows();
    for variant in [IN_ORDER, SWAPPED] {
        let title = format!("D4 row 5 ({variant})");
        let rows5 = section(rows, &title);
        let got: Vec<(&str, Option<Vec<u8>>)> =
            rows5.iter().skip(SETUP).map(|r| (r.text.as_str(), r.outcome.as_ref().map(|o| o.output.clone()))).collect();
        let want = vec![
            ("swap-x-for-y P a 100 906", Some(words(&[906]))),
            ("add-liquidity P b 10 10 91", None),
            ("add-liquidity P b 10 11 90", None),
            ("add-liquidity P b 10 11 91", Some(words(&[11, 91]))),
            ("remove-liquidity P b 10 12 90", None),
            ("remove-liquidity P b 10 11 91", None),
            ("remove-liquidity P b 11 11 90", None),
            ("remove-liquidity P b 10 11 90", Some(words(&[11, 90]))),
            ("remove-liquidity P a 1000 1100 9095", Some(words(&[1100, 9095]))),
            ("seed P b 1 1", Some(words(&[1]))),
        ];
        assert_eq!(got, want, "{variant}");
        let drained = rows5[rows5.len() - 2];
        assert_eq!((reserves(drained), drained.total_shares()), ((BigUint::ZERO, BigUint::ZERO), BigUint::ZERO));
    }
}

/// D4 row 6: a double that returns false on the deposit's second `transferFrom` reverts the seed, so X's
/// pull, its allowance debit and its log are undone and no share is minted. A later deposit fails the same way,
/// since the revert also undoes the double's count, until a direct call takes the second count.
#[test]
fn row_6_a_false_return_reverts_the_deposit() {
    let rows = model_rows();
    let first = row(rows, "D4 row 6", "seed P a 1000 10000");
    assert!(first.outcome.is_none());
    let (x, p, a) = (first.current["X"], first.current["P"], address("a"));
    assert_eq!(first.allow(x, a, p), *CAP, "the allowance debit is undone");
    assert_eq!(first.bal(x, p), BigUint::ZERO);
    assert_eq!(first.total_shares(), BigUint::ZERO);
    let later = "false on a later deposit";
    let adds: Vec<bool> = section(rows, later)
        .iter()
        .filter(|r| r.text.starts_with("add-liquidity"))
        .map(|r| r.outcome.is_some())
        .collect();
    assert_eq!(adds, [false, true]);
    let direct = row(rows, later, "transfer D a b 1").outcome.as_ref().unwrap();
    assert_eq!((direct.output.clone(), direct.logs.len()), (vec![0; 32], 0), "false, and nothing moves");
}

/// Each malformed return reverts the pool call that receives it, on a pull and on a payout, but not a direct
/// call; a reverting double reverts both. A token without code makes every deposit revert.
#[test]
fn malformed_returns_and_missing_code_revert_the_pool_call() {
    let rows = model_rows();
    for mode in 2..=6 {
        let rows_m = section(rows, &format!("mode {mode}, "));
        let ok = |text: &str| -> Vec<bool> {
            rows_m.iter().filter(|r| r.text == text).map(|r| r.outcome.is_some()).collect()
        };
        assert_eq!(ok("seed P a 1000 10000"), [true, false], "mode {mode}: honest first call, then every call");
        assert_eq!(ok("swap-y-for-x P a 100 0"), [false], "mode {mode}: the pull");
        assert_eq!(ok("remove-liquidity P a 10 0 0"), [false], "mode {mode}: the payout");
        let direct = mode != 6;
        assert_eq!(ok("transfer D a b 1"), [direct, direct], "mode {mode}: a direct call");
        assert_eq!(ok("swap-x-for-y P b 100 0"), [false, direct], "mode {mode}: after the direct call");
    }
    let seeds: Vec<bool> = section(rows, "a token without code")
        .iter()
        .filter(|r| r.text.starts_with("seed"))
        .map(|r| r.outcome.is_some())
        .collect();
    assert_eq!(seeds, [false, false]);
}

/// Deposits and swaps reach exactly `CAP` and no further, and the constructor rejects equal, zero and
/// malformed arguments.
#[test]
fn the_caps_and_the_constructor_hold() {
    let rows = model_rows();
    let c = cap();
    for variant in [IN_ORDER, SWAPPED] {
        let ok = |title: &str, setup: usize| -> Vec<bool> {
            let rows = section(rows, &format!("{title} ({variant})"));
            rows.iter().skip(setup).map(|r| r.outcome.is_some()).collect()
        };
        assert_eq!(ok("cap on deposits", 5), [false, false, true, false, false]);
        let p = row(rows, &format!("cap on deposits ({variant})"), &format!("seed P a {c} {c}"));
        assert_eq!(reserves(p), (CAP.clone(), CAP.clone()));
        assert_eq!(ok("cap on shares", SETUP), [false, true, false]);
        assert_eq!(ok("cap on swaps", SETUP), [false, true, false, false]);
    }
    let deploys: Vec<bool> = section(rows, "constructor").iter().skip(2).map(|r| r.outcome.is_some()).collect();
    assert_eq!(deploys, [false, false, false, false, false, false, true]);
}

/// Each history is reproducible, keeps the invariants, and makes every method both succeed and fail.
#[test]
fn the_histories_reach_both_outcomes_of_every_method() {
    let steps = |h: Vec<(u64, &str, &str, bool, Vec<pool::Step>)>| h.into_iter().map(|h| h.4).collect::<Vec<_>>();
    let all = steps(histories());
    assert_eq!(all, steps(histories()), "the generator is deterministic");
    assert_ne!(all[0], all[1], "the seeds differ");
    let rows = model_rows();
    for (seed, ..) in histories() {
        let rows_h = section(rows, &format!("Seeded history: SplitMix64 seed {seed}"));
        let mut outcomes: BTreeMap<&str, [usize; 2]> = BTreeMap::new();
        for r in &rows_h[3..] {
            let method = r.text.split(' ').next().unwrap();
            outcomes.entry(method).or_default()[usize::from(r.outcome.is_some())] += 1;
        }
        println!("seed {seed}: method → [failed, succeeded] = {outcomes:?}");
        for method in ["approve", "swap-x-for-y", "swap-y-for-x", "seed", "add-liquidity", "remove-liquidity"] {
            let [failed, succeeded] = outcomes.get(method).copied().unwrap_or_default();
            assert!(failed > 0 && succeeded > 0, "seed {seed}: {method} failed {failed} and succeeded {succeeded}");
        }
        assert!(rows_h.len() > 200, "seed {seed}: at least 200 calls");
    }
}

/// Hand-derived expectations for an RFC 0024 full-lifecycle scenario (seed, swap, halfway-failing add,
/// successful retry, tight failing remove, successful remove, full drain, re-seed).
struct LifecycleExpected {
    section_prefix: &'static str,
    seeder: &'static str,
    joiner: &'static str,
    seed_cmd: &'static str,
    seed_shares: u64,
    seed_x: u64,
    seed_y: u64,
    swap_cmd: &'static str,
    swap_x_for_y: bool,
    swap_in: u64,
    swap_out: u64,
    reserves_after_swap: (u64, u64),
    add_cmd: &'static str,
    fail_add_allow: (u64, u64),
    joiner_bal_before_add: (BigUint, BigUint),
    add_shares: u64,
    add_x: u64,
    add_y: u64,
    reserves_after_add: (u64, u64),
    total_shares_after_add: u64,
    joiner_bal_after_add: (BigUint, BigUint),
    fail_rem_cmd: &'static str,
    ok_rem_cmd: &'static str,
    rem_shares: u64,
    rem_x: u64,
    rem_y: u64,
    reserves_after_rem: (u64, u64),
    joiner_bal_after_rem: (BigUint, BigUint),
    drain_cmd: &'static str,
    drain_shares: u64,
    drain_x: u64,
    drain_y: u64,
    seeder_bal_after_drain: (BigUint, BigUint),
    reseed_cmd: &'static str,
}

fn assert_lifecycle(rows: &[Row], case: &LifecycleExpected) {
    let u = BigUint::from;
    let pair = |(a, b): (u64, u64)| (u(a), u(b));
    let (seeder, joiner) = (address(case.seeder), address(case.joiner));

    for (variant, tx, ty) in [(IN_ORDER, "X", "Y"), (SWAPPED, "Y", "X")] {
        let mut c = Cursor::new(rows, &format!("{} ({variant})", case.section_prefix));

        // Seed and swap.
        let (seed, out) = c.ok(case.seed_cmd);
        let (p, x, y) = (seed.current["P"], seed.current[tx], seed.current[ty]);
        assert_eq!(out.output, words(&[case.seed_shares]));
        assert_eq!(
            out.logs,
            vec![
                transfer(x, seeder, p, case.seed_x),
                transfer(y, seeder, p, case.seed_y),
                deposit_log(p, seeder, case.seed_shares, case.seed_x, case.seed_y),
            ]
        );

        let (swap, out) = c.ok(case.swap_cmd);
        assert_eq!(out.output, words(&[case.swap_out]));
        let (in_tok, out_tok) = if case.swap_x_for_y { (x, y) } else { (y, x) };
        assert_eq!(
            out.logs,
            vec![
                transfer(in_tok, seeder, p, case.swap_in),
                transfer(out_tok, p, seeder, case.swap_out),
                swap_log(p, seeder, case.swap_in, case.swap_out, case.swap_x_for_y),
            ]
        );
        assert_eq!(reserves(swap), pair(case.reserves_after_swap));
        assert_eq!((swap.total_shares(), swap.shares(seeder)), (u(case.seed_shares), u(case.seed_shares)));
        assert_eq!((swap.bal(x, p), swap.bal(y, p)), pair(case.reserves_after_swap));

        // Halfway-failing addLiquidity reverts without effects.
        let fail_add = c.revert(case.add_cmd);
        assert_eq!((fail_add.allow(x, joiner, p), fail_add.allow(y, joiner, p)), pair(case.fail_add_allow));
        assert_eq!((fail_add.bal(x, joiner), fail_add.bal(y, joiner)), case.joiner_bal_before_add);
        assert_eq!(reserves(fail_add), pair(case.reserves_after_swap));
        assert_eq!((fail_add.total_shares(), fail_add.shares(joiner)), (u(case.seed_shares), BigUint::ZERO));

        // Retry addLiquidity after raising Y approval succeeds.
        let (ok_add, out) = c.ok(case.add_cmd);
        assert_eq!(out.output, words(&[case.add_x, case.add_y]));
        assert_eq!(
            out.logs,
            vec![
                transfer(x, joiner, p, case.add_x),
                transfer(y, joiner, p, case.add_y),
                deposit_log(p, joiner, case.add_shares, case.add_x, case.add_y),
            ]
        );
        assert_eq!(reserves(ok_add), pair(case.reserves_after_add));
        assert_eq!(
            (ok_add.total_shares(), ok_add.shares(joiner)),
            (u(case.total_shares_after_add), u(case.add_shares))
        );
        assert_eq!((ok_add.allow(x, joiner, p), ok_add.allow(y, joiner, p)), (BigUint::ZERO, BigUint::ZERO));
        assert_eq!((ok_add.bal(x, joiner), ok_add.bal(y, joiner)), case.joiner_bal_after_add);

        // Tight removeLiquidity reverts without effects; rounded-down bound succeeds.
        let _ = c.revert(case.fail_rem_cmd);
        let (ok_rem, out) = c.ok(case.ok_rem_cmd);
        assert_eq!(out.output, words(&[case.rem_x, case.rem_y]));
        assert_eq!(
            out.logs,
            vec![
                transfer(x, p, joiner, case.rem_x),
                transfer(y, p, joiner, case.rem_y),
                withdraw_log(p, joiner, case.rem_shares, case.rem_x, case.rem_y),
            ]
        );
        assert_eq!(reserves(ok_rem), pair(case.reserves_after_rem));
        assert_eq!((ok_rem.total_shares(), ok_rem.shares(joiner)), (u(case.seed_shares), BigUint::ZERO));
        assert_eq!((ok_rem.bal(x, joiner), ok_rem.bal(y, joiner)), case.joiner_bal_after_rem);

        // Seeder drains all remaining shares to zero.
        let (drain, out) = c.ok(case.drain_cmd);
        assert_eq!(out.output, words(&[case.drain_x, case.drain_y]));
        assert_eq!(
            out.logs,
            vec![
                transfer(x, p, seeder, case.drain_x),
                transfer(y, p, seeder, case.drain_y),
                withdraw_log(p, seeder, case.drain_shares, case.drain_x, case.drain_y),
            ]
        );
        assert_eq!(reserves(drain), (BigUint::ZERO, BigUint::ZERO));
        assert_eq!((drain.bal(x, p), drain.bal(y, p)), (BigUint::ZERO, BigUint::ZERO));
        assert_eq!(
            (drain.total_shares(), drain.shares(seeder), drain.shares(joiner)),
            (BigUint::ZERO, BigUint::ZERO, BigUint::ZERO)
        );
        assert_eq!((drain.bal(x, seeder), drain.bal(y, seeder)), case.seeder_bal_after_drain);

        // Joiner re-seeds the emptied pool with 1 X and 1 Y for 1 share.
        let (reseed, out) = c.ok(case.reseed_cmd);
        assert_eq!(out.output, words(&[1]));
        assert_eq!(
            out.logs,
            vec![transfer(x, joiner, p, 1u64), transfer(y, joiner, p, 1u64), deposit_log(p, joiner, 1u64, 1u64, 1u64)]
        );
        assert_eq!(reserves(reseed), (u(1u64), u(1u64)));
        assert_eq!((reseed.bal(x, p), reseed.bal(y, p)), (u(1u64), u(1u64)));
        assert_eq!(
            (reseed.total_shares(), reseed.shares(joiner), reseed.shares(seeder)),
            (u(1u64), u(1u64), BigUint::ZERO)
        );
    }
}

/// RFC 0024 halfway-failing deposit and full lifecycle exercise, in both token orders: Alice seeds and swaps,
/// Bob hits a halfway-failing `addLiquidity` (X pull succeeds inside the call, Y pull fails) and keeps his
/// approvals, balances, shares and reserves unchanged with no logs; Bob raises Y approval and succeeds, fails
/// a tight withdrawal and succeeds at the rounded-down payout; Alice burns all remaining shares to zero; Bob
/// re-seeds 1 X and 1 Y for 1 share.
#[test]
fn rfc_0024_halfway_failing_deposit_and_full_lifecycle() {
    let supply = n(SUPPLY);
    let u = BigUint::from;
    assert_lifecycle(
        model_rows(),
        &LifecycleExpected {
            section_prefix: "RFC 0024 halfway-failing deposit",
            seeder: "a",
            joiner: "b",
            seed_cmd: "seed P a 1000 10000",
            seed_shares: 1000,
            seed_x: 1000,
            seed_y: 10_000,
            swap_cmd: "swap-x-for-y P a 100 906",
            swap_x_for_y: true,
            swap_in: 100,
            swap_out: 906,
            reserves_after_swap: (1100, 9094),
            add_cmd: "add-liquidity P b 10 11 91",
            fail_add_allow: (11, 90),
            joiner_bal_before_add: (u(10_000u64), u(10_000u64)),
            add_shares: 10,
            add_x: 11,
            add_y: 91,
            reserves_after_add: (1111, 9185),
            total_shares_after_add: 1010,
            joiner_bal_after_add: (u(9989u64), u(9909u64)),
            fail_rem_cmd: "remove-liquidity P b 10 11 91",
            ok_rem_cmd: "remove-liquidity P b 10 11 90",
            rem_shares: 10,
            rem_x: 11,
            rem_y: 90,
            reserves_after_rem: (1100, 9095),
            joiner_bal_after_rem: (u(10_000u64), u(9999u64)),
            drain_cmd: "remove-liquidity P a 1000 1100 9095",
            drain_shares: 1000,
            drain_x: 1100,
            drain_y: 9095,
            seeder_bal_after_drain: (&supply - 10_000u64, &supply - 9999u64),
            reseed_cmd: "seed P b 1 1",
        },
    );
}

/// RFC 0024 varied-provider and opposite-swap-direction lifecycle, in both token orders: Bob seeds 10,000 X
/// and 1,000 Y and swaps 100 Y for 906 X; Alice hits a halfway-failing `addLiquidity(100, 91, 11)` with
/// approvals (91, 10), retries at (91, 11), hits X-side rounding down on removal (90 X, 11 Y); Bob drains
/// all 10,000 shares to zero; Alice re-seeds 1 X and 1 Y.
#[test]
fn rfc_0024_varied_provider_and_swap_direction() {
    let supply = n(SUPPLY);
    let u = BigUint::from;
    assert_lifecycle(
        model_rows(),
        &LifecycleExpected {
            section_prefix: "RFC 0024 varied-provider Y-for-X lifecycle",
            seeder: "b",
            joiner: "a",
            seed_cmd: "seed P b 10000 1000",
            seed_shares: 10_000,
            seed_x: 10_000,
            seed_y: 1000,
            swap_cmd: "swap-y-for-x P b 100 906",
            swap_x_for_y: false,
            swap_in: 100,
            swap_out: 906,
            reserves_after_swap: (9094, 1100),
            add_cmd: "add-liquidity P a 100 91 11",
            fail_add_allow: (91, 10),
            joiner_bal_before_add: (&supply - 100_000u64, &supply - 100_000u64),
            add_shares: 100,
            add_x: 91,
            add_y: 11,
            reserves_after_add: (9185, 1111),
            total_shares_after_add: 10_100,
            joiner_bal_after_add: (&supply - 100_091u64, &supply - 100_011u64),
            fail_rem_cmd: "remove-liquidity P a 100 91 11",
            ok_rem_cmd: "remove-liquidity P a 100 90 11",
            rem_shares: 100,
            rem_x: 90,
            rem_y: 11,
            reserves_after_rem: (9095, 1100),
            joiner_bal_after_rem: (&supply - 100_001u64, &supply - 100_000u64),
            drain_cmd: "remove-liquidity P b 10000 9095 1100",
            drain_shares: 10_000,
            drain_x: 9095,
            drain_y: 1100,
            seeder_bal_after_drain: (u(100_001u64), u(100_000u64)),
            reseed_cmd: "seed P a 1 1",
        },
    );
}

/// RFC 0024 empty-pool seed boundary, in both token orders: with funds and approvals of `2¹¹³ > CAP + 1`,
/// `seed(CAP + 1, 1)` reverts without effects, then `seed(CAP, 1)` succeeds with reserves `(CAP, 1)`, `CAP`
/// shares and pool balances `(CAP, 1)`.
#[test]
fn rfc_0024_empty_pool_cap_seed_boundary() {
    let rows = model_rows();
    let supply = n(SUPPLY);
    let one = BigUint::from(1u8);
    let a = address("a");
    for (variant, tx, ty) in [(IN_ORDER, "X", "Y"), (SWAPPED, "Y", "X")] {
        let mut c = Cursor::new(rows, &format!("RFC 0024 empty-pool CAP seed boundary ({variant})"));
        let over = c.revert(&format!("seed P a {} 1", &*CAP + 1u8));
        let (p, x, y) = (over.current["P"], over.current[tx], over.current[ty]);
        assert_eq!((over.allow(x, a, p), over.allow(y, a, p)), (supply.clone(), supply.clone()));
        assert_eq!((over.bal(x, a), over.bal(y, a)), (supply.clone(), supply.clone()));
        assert_eq!((over.bal(x, p), over.bal(y, p)), (BigUint::ZERO, BigUint::ZERO));
        assert_eq!(reserves(over), (BigUint::ZERO, BigUint::ZERO));
        assert_eq!(over.total_shares(), BigUint::ZERO);

        let (exact, out) = c.ok(&format!("seed P a {} 1", *CAP));
        assert_eq!(out.output, to_word(&CAP).to_vec());
        assert_eq!(
            out.logs,
            vec![
                transfer(x, a, p, CAP.clone()),
                transfer(y, a, p, 1u64),
                deposit_log(p, a, CAP.clone(), CAP.clone(), 1u64),
            ]
        );
        assert_eq!(reserves(exact), (CAP.clone(), one.clone()));
        assert_eq!((exact.total_shares(), exact.shares(a)), (CAP.clone(), CAP.clone()));
        assert_eq!((exact.bal(x, p), exact.bal(y, p)), (CAP.clone(), one.clone()));
        assert_eq!((exact.bal(x, a), exact.bal(y, a)), (&supply - &*CAP, &supply - &one));
        assert_eq!((exact.allow(x, a, p), exact.allow(y, a, p)), (&supply - &*CAP, &supply - &one));
    }
}

/// Each pool crate's recorded file matches its sources, and differs from the other's only in its pool's set.
#[test]
fn the_pool_scenarios_are_rendered_from_their_sources() {
    for pool in POOLS {
        let text = render(pool);
        let d = Deployments::parse(&text).unwrap();
        assert_eq!((d.accounts.len(), d.contracts.len()), (ACCOUNTS.len(), contracts(pool).len()));
        snapshot(&format!("rattle/examples/{pool}/SCENARIOS"), &text);
    }
    assert_eq!(render("pool").replace("contract P pool\n", "contract P pool_alt\n"), render("pool_alt"));
}

/// Creation and runtime code of the one contract in the Solidity `source`, compiled as `rattle-evm test` compiles
/// a `SETS` file's `solidity` set.
fn solidity(solc: &Path, source: &Path) -> (Vec<u8>, Vec<u8>) {
    let compiled = solc::compile_solidity(solc, source, Profile::Default).unwrap();
    (compiled.creation, compiled.runtime)
}

/// The artifact sets of a reference run: `pool` from the Solidity `pool_source`, `double` from
/// `TokenDouble.sol`, and `token` and `token_alt` from `tokens`.
fn sets(solc: &Path, pool_source: &Path, tokens: [(&str, ArtifactSet); 2]) -> BTreeMap<String, ArtifactSet> {
    let o = oracles();
    let (pc, pr) = solidity(solc, pool_source);
    let (dc, dr) = solidity(solc, &fixture("TokenDouble.sol"));
    let mut out = BTreeMap::from([
        ("pool".to_owned(), ArtifactSet::bytecode(pc, pr, &o["pool"], Profile::Default).unwrap()),
        ("double".to_owned(), ArtifactSet::bytecode(dc, dr, &o["double"], Profile::Default).unwrap()),
    ]);
    for (name, set) in tokens {
        out.insert(name.to_owned(), set);
    }
    out
}

/// The Solidity reference token for both token sets, at RFC 0007's `token` roots.
fn reference_tokens(solc: &Path) -> [(&'static str, ArtifactSet); 2] {
    let o = oracles();
    let (c, r) = solidity(solc, &root().join("tests/fixtures/token/ReferenceToken.sol"));
    let token = ArtifactSet::bytecode(c, r, &o["token"], Profile::Default).unwrap();
    [("token", token.clone()), ("token_alt", token)]
}

fn run(sets: &BTreeMap<String, ArtifactSet>, anvil: &Path) -> Report {
    run_file("pool", sets, anvil)
}

/// Parses the `SCENARIOS` of the crate `pool`.
fn parse_scenarios(pool: &str) -> Deployments {
    Deployments::parse(&std::fs::read_to_string(example_dir(pool).join("SCENARIOS")).unwrap()).unwrap()
}

/// Runs the `SCENARIOS` of the crate `pool` on `sets`.
fn run_file(pool: &str, sets: &BTreeMap<String, ArtifactSet>, anvil: &Path) -> Report {
    evmtest::run_deployments_report(sets, anvil, &parse_scenarios(pool)).unwrap()
}

/// Runs `d` up to and including `target_line` on `sets`.
fn run_until(d: &Deployments, sets: &BTreeMap<String, ArtifactSet>, anvil: &Path, target_line: usize) -> Report {
    let mut prefix = d.clone();
    let end = prefix.steps.iter().position(|s| s.line == target_line).expect("target line in SCENARIOS");
    prefix.steps.truncate(end + 1);
    evmtest::run_deployments_report(sets, anvil, &prefix).unwrap()
}

/// The 1-based line number and label of the step `text` in the section whose comment starts with `# {title}`.
fn line_of(title: &str, text: &str) -> (usize, String) {
    let file = std::fs::read_to_string(example_dir("pool").join("SCENARIOS")).unwrap();
    let lines: Vec<&str> = file.lines().collect();
    let start = lines.iter().position(|l| l.starts_with(&format!("# {title}"))).expect("the section");
    let end = lines[start + 1..].iter().position(|l| l.starts_with("# ")).map_or(lines.len(), |n| start + 1 + n);
    let line = start + lines[start..end].iter().position(|l| *l == text).expect("the step in the section") + 1;
    (line, format!("SCENARIOS line {line} `{text}`"))
}

/// The hand-written reference pool, the reference token and the doubles pass every step of the file: the D4
/// examples in both deployment orders, the failure fixtures and both seeded histories.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_reference_pool_agrees_with_the_model() {
    let (solc, anvil) = tools();
    let report = run(&sets(&solc, &fixture("ReferencePool.sol"), reference_tokens(&solc)), &anvil);
    assert!(report.failed.is_empty(), "{:#?}", &report.failed[..report.failed.len().min(20)]);
    println!("reference pool: {} checks passed", report.passed.len());
}

/// The reference pool over the Rattle token plans, `token` and `token_alt`, published over the real token
/// export: the pool settles against both layouts, and the token plans get their malformed and unknown calls.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_reference_pool_trades_the_rattle_tokens() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let o = oracles();
    let plan = |name: &'static str| {
        let dir = publish(&tmp.path().join(name), &solc, "token/real-token", Some(&declared(name)));
        (name, ArtifactSet::published(&dir, &o[name], Profile::Default).unwrap())
    };
    let report = run(&sets(&solc, &fixture("ReferencePool.sol"), [plan("token"), plan("token_alt")]), &anvil);
    assert!(report.failed.is_empty(), "{:#?}", &report.failed[..report.failed.len().min(20)]);
    println!("reference pool over the Rattle tokens: {} checks passed", report.passed.len());
}

/// Negative controls: a pool without the fee pays 909 Y in D4's first case, and one that ignores a token's
/// return data accepts the false deposit. The model must report each at the named step.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_runner_rejects_pool_mutants() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let source = std::fs::read_to_string(fixture("ReferencePool.sol")).unwrap();
    let o = oracles();
    let (dc, dr) = solidity(&solc, &fixture("TokenDouble.sol"));
    let mut base_sets =
        BTreeMap::from([("double".to_owned(), ArtifactSet::bytecode(dc, dr, &o["double"], Profile::Default).unwrap())]);
    for (name, set) in reference_tokens(&solc) {
        base_sets.insert(name.to_owned(), set);
    }
    let scenarios = parse_scenarios("pool");
    let mutants = [
        (
            "fee-less",
            "out = 997 * d * y / (1000 * x + 997 * d);",
            "out = d * y / (x + d);",
            line_of("D4 row 1 (X then Y)", "swap-x-for-y P a 100 906"),
            "returns the model's data: 0x000000000000000000000000000000000000000000000000000000000000038d",
        ),
        (
            "return data unchecked",
            "require(ok && ret.length == 32 && abi.decode(ret, (uint256)) == 1);",
            "require(ok);",
            line_of("D4 row 6", "seed P a 1000 10000"),
            "reverts with empty data and no logs",
        ),
    ];
    for (what, from, to, (target_line, step), needle) in mutants {
        assert_eq!(source.matches(from).count(), 1, "{what}: `{from}` must occur once");
        let path = tmp.path().join(format!("{}.sol", what.replace(' ', "_")));
        std::fs::write(&path, source.replacen(from, to, 1)).unwrap();
        let (pc, pr) = solidity(&solc, &path);
        base_sets.insert("pool".to_owned(), ArtifactSet::bytecode(pc, pr, &o["pool"], Profile::Default).unwrap());
        let report = run_until(&scenarios, &base_sets, &anvil, target_line);
        let first = report.failed.first().cloned().unwrap_or_default();
        assert!(first.starts_with(&step), "{what}: the first failure is not at {step}: {first}");
        assert!(
            report.failed.iter().any(|f| f.starts_with(&step) && f.contains(needle)),
            "{what}: {step} does not report `{needle}`: {:#?}",
            report.failed.iter().take(5).collect::<Vec<_>>()
        );
        println!("{what}: first rejected at {step}; {} failures", report.failed.len());
    }
}

// ---------------------------------------------------------------------------------------------------------
// The Rattle pool plans over the real export of `rattle/examples/pool`.

/// The real export of the pool's items.
const POOL_EXPORT: &str = "pool/real-pool";

/// Both pool plans lower over the real export to D3's interface, and differ in their roots and endpoint order.
#[test]
fn the_pool_plans_lower_to_d3s_abi() {
    let lower = |name: &str| codegen::contract(&load(POOL_EXPORT), Some(&wrapper(&declared(name)))).unwrap();
    let ((abi, yul), (alt_abi, alt_yul)) = (lower("pool"), lower("pool_alt"));
    let signatures = |abi: &codegen::abi::Abi| {
        let mut s: Vec<String> = abi.functions.iter().map(|f| f.signature()).collect();
        s.sort();
        s
    };
    let mut want: Vec<String> = pool::SIGNATURES.iter().map(|s| (*s).to_owned()).collect();
    want.sort();
    assert_eq!(signatures(&abi), want);
    assert_eq!(signatures(&alt_abi), want);
    let order = |abi: &codegen::abi::Abi| abi.functions.iter().map(|f| f.signature()).collect::<Vec<_>>();
    assert_ne!(order(&abi), order(&alt_abi), "another endpoint order");
    assert_ne!(yul, alt_yul, "other roots");
    let events: Vec<String> = abi
        .json()
        .as_array()
        .unwrap()
        .iter()
        .filter(|e| e["type"] == "event")
        .map(|e| e["name"].as_str().unwrap().to_owned())
        .collect();
    assert_eq!(events, ["Swap", "Deposit", "Withdraw"]);
}

/// The sets shared across Rattle pool runs: `double` from `TokenDouble.sol` and both Rattle token plans.
fn base_rattle_sets(tmp: &Path, solc: &Path) -> BTreeMap<String, ArtifactSet> {
    let o = oracles();
    let (dc, dr) = solidity(solc, &fixture("TokenDouble.sol"));
    let mut out =
        BTreeMap::from([("double".to_owned(), ArtifactSet::bytecode(dc, dr, &o["double"], Profile::Default).unwrap())]);
    for name in ["token", "token_alt"] {
        let dir = publish(&tmp.join(name), solc, "token/real-token", Some(&declared(name)));
        out.insert(name.to_owned(), ArtifactSet::published(&dir, &o[name], Profile::Default).unwrap());
    }
    out
}

/// Publishes the Rattle pool plan `name` (`pool` or `pool_alt`) into `tmp` and returns its directory and set.
fn publish_pool(tmp: &Path, solc: &Path, name: &str) -> (PathBuf, ArtifactSet) {
    let o = oracles();
    let dir = publish(&tmp.join(name), solc, POOL_EXPORT, Some(&declared(name)));
    let set = ArtifactSet::published(&dir, &o[name], Profile::Default).unwrap();
    (dir, set)
}

/// The Rattle pool sets of a run: `pool` (or `pool_alt`) and both tokens published over their real exports,
/// and the hand-written double. Not proved.
fn rattle_sets(tmp: &Path, solc: &Path, pool: &str) -> BTreeMap<String, ArtifactSet> {
    let mut out = base_rattle_sets(tmp, solc);
    let (_, set) = publish_pool(tmp, solc, pool);
    out.insert(pool.to_owned(), set);
    out
}

/// Both Rattle pool plans pass every step of their file against the Rattle tokens and the doubles: D4's examples
/// in both deployment orders and token layouts, the caps, the constructor, the doubles and both seeded
/// histories. `pool_alt`'s runtime under `pool`'s model fails only where the layout shows.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_rattle_pools_agree_with_the_model() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let base_sets = base_rattle_sets(tmp.path(), &solc);
    let mut pools = BTreeMap::new();
    for pool in POOLS {
        let (_, set) = publish_pool(tmp.path(), &solc, pool);
        let mut sets = base_sets.clone();
        sets.insert(pool.to_owned(), set.clone());
        let report = run_file(pool, &sets, &anvil);
        assert!(report.failed.is_empty(), "{pool}: {:#?}", &report.failed[..report.failed.len().min(20)]);
        println!("{pool}: {} checks passed", report.passed.len());
        pools.insert(pool, set);
    }
    let mut cross = base_sets;
    let alt = pools.remove("pool_alt").unwrap();
    let kind = Kind::of(&oracles()["pool"]).unwrap();
    cross.insert("pool".to_owned(), ArtifactSet { kind, ..alt });
    let report = run_file("pool", &cross, &anvil);
    let layout = |f: &String| f.contains(" slot: ") || f.contains(": writes exactly the model's positions: ");
    let other: Vec<&String> =
        report.failed.iter().filter(|f| !layout(f) && !f.contains(": agrees with the model: ")).collect();
    assert!(report.failed.iter().any(layout), "the pool model must reject pool_alt's layout");
    assert!(other.is_empty(), "pool_alt differs from pool beyond its layout: {:#?}", &other[..other.len().min(20)]);
}

/// `rattle-evm test-deployments` runs the pool's whole file with the published pool and token directories as
/// `--set`s and the double as a `--solidity-set`, and refuses a record inside any directory, not only the last.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn test_deployments_runs_the_pool_scenarios_with_the_double() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let dirs: Vec<(&str, PathBuf)> =
        [("pool", POOL_EXPORT), ("token", "token/real-token"), ("token_alt", "token/real-token")]
            .into_iter()
            .map(|(name, fixture)| (name, publish(&tmp.path().join(name), &solc, fixture, Some(&declared(name)))))
            .collect();
    let cli = |record: &Path| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_rattle-evm"));
        cmd.arg("test-deployments").arg(example_dir("pool").join("SCENARIOS"));
        for (name, dir) in &dirs {
            cmd.arg("--set").arg(name).arg(dir).arg(example_dir(name).join("ORACLE"));
        }
        cmd.arg("--solidity-set").arg("double").arg(fixture("TokenDouble.sol")).arg(fixture("double.ORACLE"));
        cmd.arg("--record").arg(record).arg("--solc").arg(&solc).arg("--anvil").arg(&anvil);
        cmd.output().unwrap()
    };
    let inside = cli(&dirs[0].1.join("record.json"));
    let stderr = String::from_utf8_lossy(&inside.stderr);
    assert!(!inside.status.success() && stderr.contains("is inside the artifact directory"), "{stderr}");
    assert!(!dirs[0].1.join("record.json").exists());
    let record = tmp.path().join("record.json");
    let out = cli(&record);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{}\n{}", stdout, String::from_utf8_lossy(&out.stderr));
    assert!(stdout.contains("set double: compiling") && stdout.contains(", 0 failed"), "{stdout}");
    let record: Value = serde_json::from_slice(&std::fs::read(&record).unwrap()).unwrap();
    let sets = record["sets"].as_object().unwrap();
    assert_eq!(sets.keys().collect::<Vec<_>>(), ["double", "pool", "token", "token_alt"]);
    for (name, entry) in sets {
        assert!(entry["creation_bytes"].as_u64().unwrap_or(0) > 0, "{name} missing creation_bytes");
        assert!(entry["runtime_bytes"].as_u64().unwrap_or(0) > 0, "{name} missing runtime_bytes");
    }
    let steps = record["steps"].as_array().unwrap();
    assert!(!steps.is_empty());
    assert!(steps.iter().all(|s| s["gas_used"].as_u64().unwrap_or(0) > 0), "every step records gas_used");
}

/// RFC 0025: `rattle-evm test-deployments --profile optimized` verifies reproduction, records
/// `"profile": "optimized"` on every set in `--record`, rejects mixed profiles, and rejects relabelled `evm`.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn test_deployments_enforces_profile_and_reproduction() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let scenario = tmp.path().join("short.SCENARIOS");
    let (a_addr, b_addr) = (address("a"), address("b"));
    std::fs::write(
        &scenario,
        format!(
            "account a {a_addr}\n\
             account b {b_addr}\n\
             contract X token\n\
             contract Y token_alt\n\
             contract P pool\n\
             contract D double\n\
             deploy X a a {SUPPLY}\n\
             deploy Y a a {SUPPLY}\n\
             deploy P a X Y\n\
             approve X a P 10000\n\
             approve Y a P 10000\n\
             seed P a 1000 10000\n\
             swap-x-for-y P a 100 906\n\
             deploy D a a {SUPPLY} 1 1\n\
             deploy P a X D\n\
             approve X a P 10000\n\
             approve D a P 10000\n\
             seed P a 1000 10000\n"
        ),
    )
    .unwrap();

    let publish_set = |root: &str, name: &str, fixture_name: &str, profile: Profile| {
        publish_with(&tmp.path().join(root).join(name), &solc, fixture_name, Some(&declared(name)), profile)
    };
    let opt_pool = publish_set("opt", "pool", POOL_EXPORT, Profile::Optimized);
    let opt_token = publish_set("opt", "token", "token/real-token", Profile::Optimized);
    let opt_token_alt = publish_set("opt", "token_alt", "token/real-token", Profile::Optimized);
    let def_token = publish_set("def", "token", "token/real-token", Profile::Default);

    let run_cli = |pool_dir: &Path, token_dir: &Path, profile: Profile, record: &Path| {
        Command::new(env!("CARGO_BIN_EXE_rattle-evm"))
            .arg("test-deployments")
            .arg(&scenario)
            .arg("--set")
            .arg("pool")
            .arg(pool_dir)
            .arg(example_dir("pool").join("ORACLE"))
            .arg("--set")
            .arg("token")
            .arg(token_dir)
            .arg(example_dir("token").join("ORACLE"))
            .arg("--set")
            .arg("token_alt")
            .arg(&opt_token_alt)
            .arg(example_dir("token_alt").join("ORACLE"))
            .arg("--solidity-set")
            .arg("double")
            .arg(fixture("TokenDouble.sol"))
            .arg(fixture("double.ORACLE"))
            .args(["--profile", profile.name()])
            .arg("--record")
            .arg(record)
            .arg("--solc")
            .arg(&solc)
            .arg("--anvil")
            .arg(&anvil)
            .output()
            .unwrap()
    };

    // Happy path under --profile optimized.
    let ok_record = tmp.path().join("opt-record.json");
    let out = run_cli(&opt_pool, &opt_token, Profile::Optimized, &ok_record);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{stdout}\n{}", String::from_utf8_lossy(&out.stderr));
    assert!(stdout.contains("profile:      optimized (solc optimizer {\"enabled\":true,\"runs\":200})"), "{stdout}");
    assert!(stdout.contains(", 0 failed"), "{stdout}");
    let record: Value = serde_json::from_slice(&std::fs::read(&ok_record).unwrap()).unwrap();
    let sets = record["sets"].as_object().unwrap();
    assert_eq!(sets.keys().collect::<Vec<_>>(), ["double", "pool", "token", "token_alt"]);
    for (name, entry) in sets {
        assert_eq!(entry["profile"], "optimized", "{name} must record optimized profile");
    }

    // Mixed-profile rejection: default token passed to --profile optimized.
    let mixed_record = tmp.path().join("mixed-record.json");
    let out = run_cli(&opt_pool, &def_token, Profile::Optimized, &mixed_record);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("built with the default profile"), "{stderr}");
    assert!(!mixed_record.exists());

    // Relabelled-evm rejection: default token whose `evm` is relabelled as optimized.
    let mut m = manifest(&def_token);
    m["evm"] = artifacts::evm(Profile::Optimized);
    write_manifest(&def_token, &m);
    let relabelled_record = tmp.path().join("relabelled-record.json");
    let out = run_cli(&opt_pool, &def_token, Profile::Optimized, &relabelled_record);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && stderr.contains("does not reproduce creation.hex and runtime.hex from token.yul"),
        "{stderr}"
    );
    assert!(!relabelled_record.exists());
}

/// RFC 0025: `rattle-evm test-artifacts` supports `--profile`, verifies solc reproduction before running
/// Anvil, rejects profile mismatches and relabelled `evm`, and records `"profile": "optimized"` on `--record`.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn test_artifacts_enforces_profile_reproduction_and_records_profile() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let opt_token =
        publish_with(&tmp.path().join("opt"), &solc, "token/real-token", Some(&declared("token")), Profile::Optimized);
    let def_token =
        publish_with(&tmp.path().join("def"), &solc, "token/real-token", Some(&declared("token")), Profile::Default);
    let scenarios = tmp.path().join("token.SCENARIOS");
    let (a_addr, b_addr) = (address("a"), address("b"));
    std::fs::write(&scenarios, format!("account a {a_addr}\naccount b {b_addr}\ndeploy a a 100\ntransfer a b 25\n"))
        .unwrap();

    let run_cli = |dir: &Path, profile: Option<Profile>, record: &Path| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_rattle-evm"));
        cmd.arg("test-artifacts")
            .arg(dir)
            .arg("--oracle")
            .arg(example_dir("token").join("ORACLE"))
            .arg("--scenarios")
            .arg(&scenarios)
            .arg("--record")
            .arg(record)
            .arg("--solc")
            .arg(&solc)
            .arg("--anvil")
            .arg(&anvil);
        if let Some(p) = profile {
            cmd.args(["--profile", p.name()]);
        }
        cmd.output().unwrap()
    };

    // Matching --profile optimized writes "profile": "optimized" in --record.
    let opt_record = tmp.path().join("opt-token-record.json");
    let out = run_cli(&opt_token, Some(Profile::Optimized), &opt_record);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{stdout}\n{}", String::from_utf8_lossy(&out.stderr));
    assert!(stdout.contains("profile:      optimized (solc optimizer {\"enabled\":true,\"runs\":200})"), "{stdout}");
    let record: Value = serde_json::from_slice(&std::fs::read(&opt_record).unwrap()).unwrap();
    assert_eq!(record["artifacts"]["profile"], "optimized");

    // Matching --profile default omits "profile" in --record.
    let def_record = tmp.path().join("def-token-record.json");
    let out = run_cli(&def_token, Some(Profile::Default), &def_record);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let record: Value = serde_json::from_slice(&std::fs::read(&def_record).unwrap()).unwrap();
    assert!(record["artifacts"].get("profile").is_none());

    // Mismatching --profile default against an optimized directory fails before Anvil and writes no record.
    let mismatch_record = tmp.path().join("mismatch-record.json");
    let out = run_cli(&opt_token, Some(Profile::Default), &mismatch_record);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("built with the optimized profile"), "{stderr}");
    assert!(!mismatch_record.exists());

    // Relabelled `evm` fails reproduction even when --profile is omitted, and writes no record.
    let mut m = manifest(&def_token);
    m["evm"] = artifacts::evm(Profile::Optimized);
    write_manifest(&def_token, &m);
    let relabelled_record = tmp.path().join("relabelled-token-record.json");
    let out = run_cli(&def_token, None, &relabelled_record);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && stderr.contains("does not reproduce creation.hex and runtime.hex from token.yul"),
        "{stderr}"
    );
    assert!(!relabelled_record.exists());
}

/// The dispatcher case of `signature`, as a range of `yul`.
fn case(yul: &str, signature: &str) -> std::ops::Range<usize> {
    let selector = hex::encode(&keccak256(signature.as_bytes())[..4]);
    let start = yul.find(&format!("case 0x{selector} {{")).unwrap_or_else(|| panic!("no case for {signature}"));
    let end = start + yul[start..].find("\n            }\n").expect("the case ends");
    start..end
}

/// The pool's fee dropped from both swap items, so that the quote is `⌊d·y / (x + d)⌋`: 909 in D4's first case.
fn feeless(yul: &str) -> String {
    let mut yul = yul.to_owned();
    for item in ["fn_swap_quote", "fn_swap_settle"] {
        yul = edit_fn(&yul, item, "mul(997, p_4)", "p_4", 2);
        yul = edit_fn(&yul, item, "mul(1000, p_0)", "p_0", 2);
    }
    yul
}

/// Every `require ok == true` after a token call dropped: the call still needs code, success and one canonical
/// bool, but `false` passes.
fn ignores_returns(yul: &str) -> String {
    let checks = |l: &str| {
        let l = l.trim();
        l.starts_with("if iszero(eq(x") && l.ends_with("_0, 1)) { revert(0, 0) }")
    };
    assert_eq!(yul.lines().filter(|l| checks(l)).count(), 10, "two token calls in each of five endpoints");
    yul.lines().filter(|l| !checks(l)).map(|l| format!("{l}\n")).collect()
}

/// `swapXForY` pays Y out before it pulls X in: the two token calls change places.
fn pays_first(yul: &str) -> String {
    let range = case(yul, "swapXForY(uint256,uint256)");
    let body = &yul[range.clone()];
    let line_of = |needle: &str| {
        let at = body.find(needle).unwrap_or_else(|| panic!("no `{needle}` in swapXForY"));
        body[..at].rfind('\n').unwrap() + 1
    };
    let (pull, pay, event) = (line_of(":= sload(0)"), line_of(":= sload(1)"), line_of("mstore(0, a_0)"));
    assert!(pull < pay && pay < event);
    let swapped = format!("{}{}{}{}", &body[..pull], &body[pay..event], &body[pull..pay], &body[event..]);
    format!("{}{swapped}{}", &yul[..range.start], &yul[range.end..])
}

/// `addLiquidity`'s cost rounds down: both cost items drop the `S − 1` that makes their quotient a ceiling.
fn rounds_down(yul: &str) -> String {
    let yul = edit_fn(yul, "fn_join_terms", "fn_mul_add(p_2, p_4, t_14)", "fn_mul_add(p_2, p_4, 0)", 1);
    edit_fn(&yul, "fn_join_cost", "fn_mul_add(p_2, p_4, t_23)", "fn_mul_add(p_2, p_4, 0)", 1)
}

/// Constructor's `require x != y` check dropped: deploying a pool with duplicate token addresses succeeds.
fn allows_duplicate_tokens(yul: &str) -> String {
    let (ctor, rest) = yul.split_once("object \"Runtime\"").expect("pool has creation and runtime objects");
    let check = "        if iszero(iszero(eq(a_0, a_1))) { revert(0, 0) }\n";
    assert_eq!(ctor.matches(check).count(), 1, "constructor must check x != y once");
    format!("{}object \"Runtime\"{rest}", ctor.replacen(check, "", 1))
}

/// `removeLiquidity`'s share debit dropped for the provider: `fn_debit_shares` still checks `owned >= shares`
/// and debits `totalShares`, but leaves `owned` unchanged.
fn skips_share_debit(yul: &str) -> String {
    edit_fn(yul, "fn_debit_shares", "let t_13 := sub(p_2, p_4)", "let t_13 := p_2", 1)
}

/// RFC 0018 and RFC 0024 negative controls on the Rattle pool: each mutant of its generated creation/runtime
/// Yul (recompiled with refreshed artifact hashes) must first fail at the step that exposes it, with the named
/// check. A fee-less pool pays 909 in D4's first case, a pool that ignores a token's return accepts the
/// double's `false`, a pool that pays before it pulls emits the token logs in the wrong order, a cost that
/// rounds down admits a deposit one unit short, a changed constructor admits duplicate token addresses, and a
/// changed share debit leaves the provider's shares undebited on withdrawal.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn the_runner_rejects_rattle_pool_mutants() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let o = oracles();
    let mut base_sets = base_rattle_sets(tmp.path(), &solc);
    let (pool_dir, _) = publish_pool(tmp.path(), &solc, "pool");
    let base_yul = std::fs::read_to_string(pool_dir.join("pool.yul")).unwrap();
    let scenarios = parse_scenarios("pool");
    type Mutate = fn(&str) -> String;
    let mutants: [(&str, Mutate, (usize, String), &str); 6] = [
        (
            "fee-less",
            feeless,
            line_of("D4 row 1 (X then Y)", "swap-x-for-y P a 100 906"),
            "returns the model's data: 0x000000000000000000000000000000000000000000000000000000000000038d",
        ),
        (
            "token return ignored",
            ignores_returns,
            line_of("D4 row 6", "seed P a 1000 10000"),
            "reverts with empty data and no logs",
        ),
        (
            "pays out before pulling in",
            pays_first,
            line_of("D4 row 1 (X then Y)", "swap-x-for-y P a 100 906"),
            "emits exactly the model's logs",
        ),
        (
            "addLiquidity rounds down",
            rounds_down,
            line_of("D4 row 5 (X then Y)", "add-liquidity P b 10 11 90"),
            "reverts with empty data and no logs",
        ),
        (
            "constructor allows duplicate tokens",
            allows_duplicate_tokens,
            line_of("constructor: two distinct tokens with code", "deploy P a X X"),
            "creation status: model expects success false, receipt success true",
        ),
        (
            "removeLiquidity skips share debit",
            skips_share_debit,
            line_of("D4 row 5 (X then Y)", "remove-liquidity P b 10 11 90"),
            "P.shares of b slot: 0x000000000000000000000000000000000000000000000000000000000000000a",
        ),
    ];
    for (what, mutate, (target_line, step), needle) in mutants {
        let mutated = mutate(&base_yul);
        assert_ne!(mutated, base_yul, "{what}: the edit changed nothing");
        swap_bytecode(&pool_dir, &solc, &mutated);
        base_sets.insert("pool".to_owned(), ArtifactSet::published(&pool_dir, &o["pool"], Profile::Default).unwrap());
        let report = run_until(&scenarios, &base_sets, &anvil, target_line);
        let first = report.failed.first().cloned().unwrap_or_default();
        assert!(first.starts_with(&step), "{what}: the first failure is not at {step}: {first}");
        assert!(
            report.failed.iter().any(|f| f.starts_with(&step) && f.contains(needle)),
            "{what}: {step} does not report `{needle}`: {:#?}",
            report.failed.iter().take(5).collect::<Vec<_>>()
        );
        println!("{what}: first rejected at {step}; {} failures", report.failed.len());
    }
}

/// RFC 0021 regression check: the pool plan's Yul keeps factored external-call helpers, direct uint256 limb
/// forwarding, single-evaluated divmod operands, cached sharesOf slots, and a constructor free of dead helpers.
#[test]
fn pool_yul_keeps_rfc_0021_codegen_optimizations() {
    let (_, yul) = codegen::contract(&load(POOL_EXPORT), Some(&wrapper(&declared("pool")))).unwrap();
    let (ctor, runtime) = yul.split_once("object \"Runtime\"").expect("pool has creation and runtime objects");
    assert!(!ctor.contains("function map_slot("), "pool constructor must not emit dead map_slot");
    assert_eq!(runtime.matches("function ext_transferFrom(").count(), 1);
    assert_eq!(runtime.matches("function ext_transfer(").count(), 1);
    assert_eq!(
        runtime.matches("extcodesize(").count(),
        2,
        "external calls share helpers rather than inlining 10 copies"
    );
    assert!(
        !runtime.contains("and(or("),
        "chained uint256 item calls must forward limbs directly without pack-then-unpack"
    );
    assert!(
        runtime.contains("let d3_a := or(") && runtime.contains("let d3_b := or("),
        "divmod binds compound operands once"
    );
    assert_eq!(
        runtime.matches("map_slot(caller(), 5)").count(),
        3,
        "seed, addLiquidity and removeLiquidity each compute sharesOf[caller] once"
    );
}

/// RFC 0020 rollback check on Anvil using `TokenDouble.sol`, explicitly OUTSIDE the proved `(pool, token,
/// token_alt)` pair. Exercises both swap directions with an honest `mode 0` control proving the exact pre-swap
/// state executes transfer 1 and reaches call #2 on `TokenDouble`, followed by `mode 1` (returns `false`) and
/// `mode 6` (reverts) on that exact call #2. Verifies revert status, empty revert data, zero logs, zero
/// committed writes, unchanged trader balance, restored exact 100-unit allowance, unchanged pool balances and
/// reserves, and full independent-model agreement.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn swap_rollback_on_failing_second_transfer_outside_proved_pair() {
    use rattle_evm::layout::{nested, root};

    const POOL_RESERVE_X_ROOT: u64 = 2;
    const POOL_RESERVE_Y_ROOT: u64 = 3;
    const TOKEN_BALANCES_ROOT: u64 = 1;
    const TOKEN_ALLOWANCES_ROOT: u64 = 2;
    const TOKEN_ALT_BALANCES_ROOT: u64 = 3;
    const TOKEN_ALT_ALLOWANCES_ROOT: u64 = 5;
    const DOUBLE_BALANCES_ROOT: u64 = 1;
    const DOUBLE_CALLS_ROOT: u64 = 5;

    struct RollbackCase {
        name: &'static str,
        swap_op: &'static str,
        x_for_y: bool,
        in_contract: &'static str,
        in_set: &'static str,
        in_bal_root: u64,
        in_allow_root: u64,
        pool_in_balance: u64,
        pool_out_balance: u64,
        expected_out: u64,
    }

    impl RollbackCase {
        fn scenario(&self, mode: u32) -> String {
            let (tx, ty) = if self.x_for_y { ("X", "D") } else { ("D", "Y") };
            let (header_tokens, deploy_tokens) = if self.x_for_y {
                (
                    format!("contract {} {}\ncontract D double", self.in_contract, self.in_set),
                    format!("deploy {} a a {SUPPLY}\ndeploy D a a {SUPPLY} {mode} 2", self.in_contract),
                )
            } else {
                (
                    format!("contract D double\ncontract {} {}", self.in_contract, self.in_set),
                    format!("deploy D a a {SUPPLY} {mode} 2\ndeploy {} a a {SUPPLY}", self.in_contract),
                )
            };
            let (a_addr, b_addr) = (address("a"), address("b"));
            format!(
                "# OUTSIDE PROVED PAIR: Rattle pool over ({tx}, {ty}; TokenDouble mode {mode}).\n\
                 account a {a_addr}\n\
                 account b {b_addr}\n\
                 {header_tokens}\n\
                 contract P pool\n\
                 {deploy_tokens}\n\
                 deploy P a {tx} {ty}\n\
                 transfer {} a b 10000\n\
                 approve {tx} a P 1000\n\
                 approve {ty} a P 10000\n\
                 seed P a 1000 10000\n\
                 approve {} b P 100\n\
                 {} P b 100 {}\n",
                self.in_contract, self.in_contract, self.swap_op, self.expected_out,
            )
        }
    }

    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let sets = rattle_sets(tmp.path(), &solc, "pool");
    let b_addr = address("b");
    let hex_word = |w: [u8; 32]| format!("0x{}", hex::encode(w));
    let u64_word = |v: u64| hex_word(to_word(&BigUint::from(v)));

    let cases = [
        RollbackCase {
            name: "swapXForY with TokenDouble(Y)",
            swap_op: "swap-x-for-y",
            x_for_y: true,
            in_contract: "X",
            in_set: "token",
            in_bal_root: TOKEN_BALANCES_ROOT,
            in_allow_root: TOKEN_ALLOWANCES_ROOT,
            pool_in_balance: 1000,
            pool_out_balance: 10000,
            expected_out: 906,
        },
        RollbackCase {
            name: "swapYForX with TokenDouble(X)",
            swap_op: "swap-y-for-x",
            x_for_y: false,
            in_contract: "Y",
            in_set: "token_alt",
            in_bal_root: TOKEN_ALT_BALANCES_ROOT,
            in_allow_root: TOKEN_ALT_ALLOWANCES_ROOT,
            pool_in_balance: 10000,
            pool_out_balance: 1000,
            expected_out: 9,
        },
    ];

    // In every case, `seed` is call #1 on `TokenDouble` (honest), and the swap's 2nd transfer (payout) is
    // call #2 (`nth = 2`): mode 0 is the honest control proving transfer 1 succeeds and call #2 on `D` runs;
    // mode 1 (`returns false`) and mode 6 (`reverts`) diverge on that exact call #2 and trigger rollback.
    let modes = [(0u32, "honest control"), (1u32, "returns false"), (6u32, "reverts")];

    for case in &cases {
        for &(mode, mode_desc) in &modes {
            let label = format!("OUTSIDE PROVED PAIR: {} mode {mode} ({mode_desc})", case.name);
            let deployments = Deployments::parse(&case.scenario(mode)).unwrap();
            let (report, record) = evmtest::run_deployments(&sets, &anvil, &deployments).unwrap();
            assert!(report.failed.is_empty(), "{label}: {:#?}", report.failed);

            let steps = record["steps"].as_array().unwrap();
            let approve_step = &steps[steps.len() - 2];
            let swap_step = &steps[steps.len() - 1];
            let pool_addr = Address::parse(swap_step["storage_after"]["P"]["address"].as_str().unwrap()).unwrap();
            let in_words = &swap_step["storage_after"][case.in_contract]["words"];
            let double_words = &swap_step["storage_after"]["D"]["words"];

            assert!(swap_step["gas_used"].as_u64().unwrap() > 0, "{label}: gas_used must be recorded");

            if mode == 0 {
                assert_eq!(swap_step["status"], 1, "{label}: honest control swap must succeed");
                assert_eq!(
                    swap_step["output"],
                    u64_word(case.expected_out),
                    "{label}: honest control must return {}",
                    case.expected_out
                );
                assert_eq!(
                    in_words[&hex_word(nested(case.in_allow_root, &[b_addr, pool_addr]))],
                    u64_word(0),
                    "{label}: honest control must exhaust the 100-unit allowance"
                );
                assert_eq!(
                    double_words[&hex_word(root(DOUBLE_CALLS_ROOT))],
                    u64_word(2),
                    "{label}: honest control must reach call #2 on TokenDouble"
                );
                println!("{label}: honest control verified ({} model checks passed)", report.passed.len());
                continue;
            }

            // Receipt reverted, empty revert data, zero logs, zero committed writes.
            assert_eq!(swap_step["status"], 0, "{label}: swap must revert");
            assert_eq!(swap_step["output"], "0x", "{label}: revert data must be empty");
            assert!(swap_step["logs"].as_array().unwrap().is_empty(), "{label}: no logs may survive rollback");
            assert!(swap_step["writes"].as_array().unwrap().is_empty(), "{label}: no storage writes may commit");

            // All three contracts retain exact pre-swap storage, including trader balance and exact 100-unit allowance.
            assert_eq!(
                swap_step["storage_after"], approve_step["storage_after"],
                "{label}: all three contracts must retain exact pre-swap storage"
            );

            let p_words = &swap_step["storage_after"]["P"]["words"];
            assert_eq!(p_words[&hex_word(root(POOL_RESERVE_X_ROOT))], u64_word(1000), "{label}: reserveX stays 1000");
            assert_eq!(p_words[&hex_word(root(POOL_RESERVE_Y_ROOT))], u64_word(10000), "{label}: reserveY stays 10000");

            assert_eq!(
                in_words[&hex_word(nested(case.in_bal_root, &[b_addr]))],
                u64_word(10000),
                "{label}: trader input balance restored to 10000"
            );
            assert_eq!(
                in_words[&hex_word(nested(case.in_bal_root, &[pool_addr]))],
                u64_word(case.pool_in_balance),
                "{label}: pool input balance unchanged"
            );
            assert_eq!(
                in_words[&hex_word(nested(case.in_allow_root, &[b_addr, pool_addr]))],
                u64_word(100),
                "{label}: trader exact 100-unit allowance restored"
            );

            assert_eq!(
                double_words[&hex_word(nested(DOUBLE_BALANCES_ROOT, &[pool_addr]))],
                u64_word(case.pool_out_balance),
                "{label}: pool double balance unchanged"
            );
            assert_eq!(
                double_words[&hex_word(nested(DOUBLE_BALANCES_ROOT, &[b_addr]))],
                u64_word(0),
                "{label}: trader received no payout from double"
            );
            assert_eq!(
                double_words[&hex_word(root(DOUBLE_CALLS_ROOT))],
                u64_word(1),
                "{label}: TokenDouble call counter rolled back to 1 (seed only)"
            );
            println!("{label}: rollback verified ({} model checks passed)", report.passed.len());
        }
    }
}
