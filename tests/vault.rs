//! RFC 0033: the vault's independent model, its multi-contract scenarios and the runs that compare them.
//!
//! The tools-free tests drive `oracle::world::World` through the rendered `rattle/examples/vault/SCENARIOS` and
//! compare the milestone's cases with hand-derived values: the first deposit, four assets for two shares at a
//! rate of three for two, the last redemption, and calls that fail after or because of a token transfer. The
//! ignored tests need the pinned solc and Anvil. They run the whole file on the hand-written
//! `ReferenceVault.sol` and on the Rattle `vault` and `vault_alt` plans over the real export, and show that each
//! mutant, among them a vault that rounds up, is rejected at the step that exposes it. Those runs are not
//! proved: `barchan test rattle/examples/vault` builds and proves the vault and its tokens.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use num_bigint::BigUint;

use barchan::address::Address;
use barchan::codegen;
use barchan::codegen::abi::keccak256;
use barchan::evmtest::{self, ArtifactSet, Report};
use barchan::oracle::pool::CAP;
use barchan::oracle::vault;
use barchan::oracle::world::{Kind, Outcome, World};
use barchan::oracle::{ExpectedLog, Oracle};
use barchan::scenarios::{Deployments, LineKind};
use barchan::tools::solc::{self, Profile};
use barchan::word::to_word;

use common::{declared, edit_fn, example_dir, fixture, load, publish, snapshot, swap_bytecode, tools, wrapper};

/// The SCENARIOS accounts. Alice is `a` and Bob `b`, which differ only above the low 128 bits; `e` holds no
/// code and stands in for a token that has none.
const ACCOUNTS: [(&str, &str); 5] = [
    ("a", "0x1111111111111111111111111111111111111111"),
    ("b", "0x2222222211111111111111111111111111111111"),
    ("c", "0x3333333333333333333333333333333333333333"),
    ("e", "0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0"),
    ("zero", "0x0000000000000000000000000000000000000000"),
];

/// The two vault crates, which run the same transactions at their own roots.
const VAULTS: [&str; 2] = ["vault", "vault_alt"];

/// The real export of the vault's items.
const EXPORT: &str = "vault/real-vault";

/// 2¹¹³, each token's supply: more than `CAP`, so the cap and not a balance rejects a deposit of `CAP + 1`.
const SUPPLY: &str = "10384593717069655257060992658440192";

fn address(name: &str) -> Address {
    Address::parse(ACCOUNTS.iter().find(|(n, _)| *n == name).expect("a listed account").1).unwrap()
}

fn oracle(path: &Path) -> Oracle {
    Oracle::parse(&std::fs::read_to_string(path).unwrap()).unwrap()
}

fn oracles() -> BTreeMap<&'static str, Oracle> {
    let own = |n| (n, oracle(&example_dir(n).join("ORACLE")));
    let mut out = BTreeMap::from(["token", "token_alt", "vault", "vault_alt"].map(own));
    out.insert("double", oracle(&fixture("pool/double.ORACLE")));
    out
}

/// One `SCENARIOS` section: a title, which its comment line starts with, and its lines.
type Section = (String, Vec<String>);

fn section_of(title: &str, setup: Vec<String>, steps: &[&str]) -> Section {
    (title.to_owned(), setup.into_iter().chain(steps.iter().map(|s| (*s).to_owned())).collect())
}

/// An empty vault over token `t`: Bob holds 2¹¹² of it, and both he and Alice approve the vault for all of it.
fn empty(t: &str) -> Vec<String> {
    vec![
        format!("deploy {t} a a {SUPPLY}"),
        format!("deploy V a {t}"),
        format!("transfer {t} a b 5192296858534827628530496329220096"),
        format!("approve {t} a V {SUPPLY}"),
        format!("approve {t} b V {SUPPLY}"),
    ]
}

/// Alice's first deposit mints two shares for two assets, and Bob donates one: three assets for two shares.
fn three_for_two(t: &str) -> Vec<String> {
    let mut lines = empty(t);
    lines.extend(["deposit V a 2 a".into(), "donate V b 1".into()]);
    lines
}

/// The milestone's cases over the token `t`.
fn cases(t: &str) -> Vec<Section> {
    let cap = CAP.to_string();
    let over = (&*CAP + 1u8).to_string();
    let less = (&*CAP - 1u8).to_string();
    vec![
        section_of(
            &format!("Initialization ({t}): an empty vault is one for one"),
            empty(t),
            &[
                "donate V a 1",
                "deposit V a 0 a",
                "deposit V a 5 zero",
                "redeem V a 1 a a",
                "deposit V a 5 b",
                "redeem V b 5 c b",
            ],
        ),
        section_of(
            &format!("Three assets for two shares ({t}): four assets buy two"),
            three_for_two(t),
            &["deposit V b 4 b", "redeem V b 2 b b", "deposit V b 4 b value 1"],
        ),
        section_of(
            &format!("Failure after the pull ({t}): one asset is worth no share"),
            three_for_two(t),
            &["deposit V b 1 b", "deposit V b 2 b"],
        ),
        section_of(
            &format!("The last redemption ({t}): it takes every counted asset"),
            three_for_two(t),
            &[
                "deposit V b 4 c",
                "redeem V a 3 a a",
                "redeem V b 1 b a",
                "redeem V a 0 a a",
                "redeem V a 1 a a",
                "redeem V a 1 b a",
                "redeem V c 2 zero c",
                "redeem V c 2 c c",
                "donate V a 1",
                "deposit V a 7 a",
            ],
        ),
        section_of(
            &format!("Assets sent straight to the vault ({t}): not counted, owned by nobody"),
            three_for_two(t),
            &[
                &format!("transfer {t} b V 100"),
                "deposit V b 4 b",
                "redeem V b 1 V b",
                "redeem V b 1 b b",
                "redeem V a 2 a a",
                "deposit V b 1 b",
            ],
        ),
        section_of(
            &format!("The asset's own failures ({t}): allowance and balance"),
            three_for_two(t),
            &[
                &format!("approve {t} b V 3"),
                "deposit V b 4 b",
                "donate V b 4",
                "deposit V b 3 b",
                "deposit V c 3 c",
                "donate V c 0",
            ],
        ),
        section_of(
            &format!("Caps ({t}): counted assets reach CAP"),
            empty(t),
            &[
                &format!("deposit V a {over} a"),
                &format!("deposit V a {less} a"),
                "deposit V b 2 b",
                "donate V b 2",
                "donate V b 1",
                "deposit V b 1 b",
                "donate V b 1",
                &format!("redeem V a {less} a a"),
                &format!("deposit V b {cap} b"),
            ],
        ),
    ]
}

/// The constructor's rejections, an asset without code, and the misbehaving doubles of `src/oracle/double.rs`.
fn failures() -> Vec<Section> {
    let over_double = |mode: u32, nth: u32| {
        vec![format!("deploy D a a {SUPPLY} {mode} {nth}"), "deploy V a D".into(), format!("approve D a V {SUPPLY}")]
    };
    let mut out = vec![
        section_of(
            "The constructor takes one nonzero address",
            vec![format!("deploy X a a {SUPPLY}")],
            &[
                "deploy V a zero",
                "deploy V a X value 1",
                &format!("deploy-args V a 0x01{}{}", "00".repeat(11), "11".repeat(20)),
                "deploy V a X",
            ],
        ),
        section_of("An asset without code", vec!["deploy V a e".into()], &["deposit V a 1 a", "redeem V a 0 a a"]),
    ];
    let modes =
        [(1, "false"), (2, "no data"), (3, "31 bytes"), (4, "64 bytes"), (5, "a dirty bool 2"), (6, "a revert")];
    for (mode, what) in modes {
        out.push(section_of(
            &format!("Asset mode {mode}: {what} on the second call"),
            over_double(mode, 2),
            &["deposit V a 2 a", "redeem V a 1 a a", "donate V a 1", "deposit V a 4 a", "transfer D a b 1"],
        ));
        out.push(section_of(
            &format!("Asset mode {mode}: {what} on every call"),
            over_double(mode, 0),
            &["deposit V a 2 a"],
        ));
    }
    out
}

/// `len` seeded steps by three holders over small amounts, where rounding and exhausted balances are common.
fn history(seed: u64, len: usize) -> Vec<String> {
    let mut state = seed;
    let mut pick = |n: u64| {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (state ^ (state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (z ^ (z >> 31)) % n
    };
    let holders = ["a", "b", "c"];
    let mut out = vec![];
    for _ in 0..len {
        let (who, to) = (holders[pick(3) as usize], holders[pick(3) as usize]);
        out.push(match pick(8) {
            0..=2 => format!("deposit V {who} {} {to}", pick(40)),
            3..=5 => format!("redeem V {who} {} {to} {who}", pick(25)),
            6 => format!("donate V {who} {}", pick(12)),
            _ => format!("transfer X {who} V {}", pick(4)),
        });
    }
    out
}

fn sections() -> Vec<Section> {
    let mut out = cases("X");
    out.extend(cases("Y"));
    out.extend(failures());
    let mut setup = empty("X");
    setup.extend(["transfer X a c 1000".into(), "approve X c V 60".into()]);
    setup.extend(history(33, 160));
    out.push(("Seeded history: SplitMix64 seed 33, 160 calls".into(), setup));
    out
}

/// Renders the `SCENARIOS` of the crate `vault`. The file is derived, never edited.
fn render(vault: &str) -> String {
    let mut out: Vec<String> = [
        "# RFC 0033: the vault's transactions over its asset, inputs only. The ORACLE models compute every result.",
        "# Generated by tests/vault.rs from the milestone's cases, the token doubles and a seeded history; rerun with",
        "# BARCHAN_BLESS=1 to record. A contract name stands for its latest deployment's address.",
    ]
    .map(String::from)
    .into();
    out.extend(ACCOUNTS.iter().map(|(n, a)| format!("account {n} {a}")));
    out.extend(
        [("X", "token"), ("Y", "token_alt"), ("V", vault), ("D", "double")].map(|(n, s)| format!("contract {n} {s}")),
    );
    for (title, lines) in sections() {
        out.push(String::new());
        out.push(format!("# {title}."));
        out.extend(lines);
    }
    out.join("\n") + "\n"
}

/// One step as the model ran it: its section, its text, what it did (`None` for a revert), and the world and
/// deployments after it.
struct Row {
    section: String,
    text: String,
    outcome: Option<Outcome>,
    world: World,
    current: BTreeMap<String, Address>,
}

impl Row {
    fn vault(&self) -> &vault::Vault {
        self.world.vault(&self.current["V"]).unwrap()
    }

    /// `(totalAssets, totalSupply, the vault's asset balance)`.
    fn totals(&self) -> (BigUint, BigUint, BigUint) {
        let v = self.vault();
        let held = self.world.ledger(&v.asset()).unwrap().balance_of(self.current["V"]);
        (v.total_assets().clone(), v.total_supply().clone(), held)
    }
}

/// Runs `text` through the world model alone, placing the k-th successful deployment at an address made of the
/// byte `0x40 + k`. Every step must keep the accounting invariants.
fn drive(text: &str) -> Vec<Row> {
    let d = Deployments::parse(text).unwrap();
    let kinds: BTreeMap<&str, Kind> = oracles().iter().map(|(s, o)| (*s, Kind::of(o).unwrap())).collect();
    let lines: Vec<&str> = text.lines().collect();
    let (mut world, mut current, mut rows) = (World::default(), BTreeMap::<String, Address>::new(), vec![]);
    let mut created = 0u8;
    for line in &d.steps {
        let section = lines[..line.line].iter().rev().find(|l| l.starts_with("# ")).unwrap().to_string();
        let lookup = |name: &str| current.get(name).copied();
        let result = match &line.kind {
            LineKind::Deploy(creation) => {
                let kind = kinds[d.set(&line.contract).unwrap()];
                let args = d.creation_args(creation, kind.constructor(), &lookup).unwrap();
                let at = Address([0x40 + created; 20]);
                let deployed = world.deploy(kind, at, &args, line.value);
                if deployed.is_some() {
                    created += 1;
                    current.insert(line.contract.clone(), at);
                }
                deployed
            }
            LineKind::Call(words) => {
                let action = d.action(words, &lookup).unwrap();
                world.call(current[&line.contract], line.sender, &action, line.value).unwrap()
            }
        };
        let outcome = result.map(|(next, out)| {
            world = next;
            out
        });
        world.invariant().unwrap_or_else(|e| panic!("after `{}`: {e}", line.text));
        rows.push(Row { section, text: line.text.clone(), outcome, world: world.clone(), current: current.clone() });
    }
    rows
}

/// The one row with `text` in the section whose comment starts with `# {title}`, and the row before it.
fn row<'a>(rows: &'a [Row], title: &str, text: &str) -> (&'a Row, &'a Row) {
    let found: Vec<usize> = (0..rows.len())
        .filter(|i| rows[*i].section.starts_with(&format!("# {title}")) && rows[*i].text == text)
        .collect();
    assert_eq!(found.len(), 1, "`{text}` in `{title}`");
    (&rows[found[0] - 1], &rows[found[0]])
}

fn words(values: &[u64]) -> Vec<u8> {
    values.iter().flat_map(|v| to_word(&BigUint::from(*v))).collect()
}

fn nums(a: u64, b: u64, c: u64) -> (BigUint, BigUint, BigUint) {
    (a.into(), b.into(), c.into())
}

fn log(at: Address, signature: &str, indexed: &[Address], data: &[u64]) -> (Address, ExpectedLog) {
    let mut topics = vec![keccak256(signature.as_bytes())];
    topics.extend(indexed.iter().map(Address::word));
    (at, ExpectedLog { topics, data: words(data) })
}

/// The milestone's example, over both token layouts: at three assets for two shares, four assets buy two shares.
/// The logs are the asset's transfer and then the vault's deposit.
#[test]
fn four_assets_buy_two_shares() {
    let rows = drive(&render("vault"));
    for t in ["X", "Y"] {
        let (before, after) = row(&rows, &format!("Three assets for two shares ({t})"), "deposit V b 4 b");
        assert_eq!((before.totals(), after.totals()), (nums(3, 2, 3), nums(7, 4, 7)));
        let out = after.outcome.as_ref().unwrap();
        assert_eq!(out.output, words(&[2]));
        let (b, v) = (address("b"), after.current["V"]);
        let want = [
            log(after.current[t], "Transfer(address,address,uint256)", &[b, v], &[4]),
            log(v, "Deposit(address,address,uint256,uint256)", &[b, b], &[4, 2]),
        ];
        assert_eq!(out.logs, want);
        let (_, back) = row(&rows, &format!("Three assets for two shares ({t})"), "redeem V b 2 b b");
        assert_eq!(back.outcome.as_ref().unwrap().output, words(&[3]), "⌊2·7/4⌋, less than the 4 paid in");
        let want = log(v, "Withdraw(address,address,address,uint256,uint256)", &[b, b, b], &[3, 2]);
        assert_eq!(back.outcome.as_ref().unwrap().logs[1], want);
    }
}

/// The first deposit mints one share per asset, and nothing is donated to a vault without shares.
#[test]
fn an_empty_vault_is_one_for_one() {
    let rows = drive(&render("vault"));
    let title = "Initialization (X)";
    for text in ["donate V a 1", "deposit V a 0 a", "deposit V a 5 zero", "redeem V a 1 a a"] {
        assert!(row(&rows, title, text).1.outcome.is_none(), "{text}");
    }
    let (_, first) = row(&rows, title, "deposit V a 5 b");
    assert_eq!((first.outcome.as_ref().unwrap().output.clone(), first.totals()), (words(&[5]), nums(5, 5, 5)));
    assert_eq!(first.vault().shares_of(address("b")), 5u8.into());
}

/// The last redemption pays every counted asset and returns the vault to its initial rate. Assets sent straight
/// to the vault stay there, uncounted.
#[test]
fn the_last_redemption_leaves_nothing_counted() {
    let rows = drive(&render("vault"));
    let title = "The last redemption (X)";
    for text in ["redeem V a 3 a a", "redeem V b 1 b a", "redeem V c 2 zero c", "donate V a 1"] {
        assert!(row(&rows, title, text).1.outcome.is_none(), "{text}");
    }
    let (before, last) = row(&rows, title, "redeem V c 2 c c");
    assert_eq!((before.totals(), last.totals()), (nums(4, 2, 4), nums(0, 0, 0)));
    assert_eq!(last.outcome.as_ref().unwrap().output, words(&[4]));
    assert_eq!(row(&rows, title, "deposit V a 7 a").1.totals(), nums(7, 7, 7));
    let title = "Assets sent straight to the vault (X)";
    assert_eq!(row(&rows, title, "redeem V a 2 a a").1.totals(), nums(0, 0, 101));
    assert_eq!(row(&rows, title, "deposit V b 1 b").1.totals(), nums(1, 1, 102));
}

/// Calls that fail with the token call done or failing leave the whole world as it was.
#[test]
fn failed_calls_roll_the_world_back() {
    let rows = drive(&render("vault"));
    let failing = [
        ("Failure after the pull (X)", "deposit V b 1 b"),
        ("The asset's own failures (X)", "deposit V b 4 b"),
        ("The asset's own failures (X)", "deposit V c 3 c"),
        ("Asset mode 1: false on the second call", "redeem V a 1 a a"),
        ("Asset mode 6: a revert on the second call", "redeem V a 1 a a"),
        ("Caps (X)", "deposit V b 2 b"),
    ];
    for (title, text) in failing {
        let (before, after) = row(&rows, title, text);
        assert!(after.outcome.is_none(), "{text} in {title}");
        assert_eq!(after.world, before.world, "{text} in {title}");
    }
}

/// The seeded history reaches both outcomes of each method, and a rate that does not divide evenly.
#[test]
fn the_history_reaches_both_outcomes() {
    let rows = drive(&render("vault"));
    let history: Vec<&Row> = rows.iter().filter(|r| r.section.starts_with("# Seeded")).collect();
    for verb in ["deposit", "redeem", "donate"] {
        for ok in [true, false] {
            let n = history.iter().filter(|r| r.text.starts_with(verb) && r.outcome.is_some() == ok).count();
            assert!(n > 0, "no {verb} with success {ok}");
        }
    }
    assert!(history.iter().filter(|r| r.current.contains_key("V")).any(|r| {
        let (managed, supply, held) = r.totals();
        supply != BigUint::ZERO && &managed % &supply != BigUint::ZERO && held > managed
    }));
}

#[test]
fn the_vault_scenarios_are_rendered_from_their_sources() {
    for vault in VAULTS {
        snapshot(&format!("rattle/examples/{vault}/SCENARIOS"), &render(vault));
    }
}

/// Both plans lower over the real export to the model's ABI, and differ in their roots and endpoint order.
#[test]
fn the_vault_plans_lower_to_the_models_abi() {
    let lower =
        |name: &str| codegen::contract(&load(EXPORT), Some(&wrapper(&declared(name))), Profile::Default).unwrap();
    let signatures = |abi: &codegen::abi::Abi| abi.functions.iter().map(|f| f.signature()).collect::<Vec<_>>();
    let ((abi, yul), (alt_abi, alt_yul)) = (lower("vault"), lower("vault_alt"));
    assert_eq!(signatures(&abi), vault::SIGNATURES);
    let mut alt = signatures(&alt_abi);
    assert_ne!(alt, vault::SIGNATURES, "another endpoint order");
    alt.sort();
    let mut want = vault::SIGNATURES.to_vec();
    want.sort_unstable();
    assert_eq!(alt, want);
    assert_ne!(yul, alt_yul, "other roots");
}

fn solidity(solc: &Path, source: &Path, oracle: &Oracle) -> ArtifactSet {
    let c = solc::compile_solidity(solc, source, Profile::Default).unwrap();
    ArtifactSet::bytecode(c.creation, c.runtime, oracle, Profile::Default).unwrap()
}

fn publish_vault(tmp: &Path, solc: &Path, name: &str) -> (PathBuf, ArtifactSet) {
    let dir = publish(&tmp.join(name), solc, EXPORT, Some(&declared(name)));
    let set = ArtifactSet::published(&dir, &oracles()[name], Profile::Default).unwrap();
    (dir, set)
}

/// The double and both Rattle token plans over the real token export.
fn assets(tmp: &Path, solc: &Path) -> BTreeMap<String, ArtifactSet> {
    let o = oracles();
    let mut out =
        BTreeMap::from([("double".to_owned(), solidity(solc, &fixture("pool/TokenDouble.sol"), &o["double"]))]);
    for name in ["token", "token_alt"] {
        let dir = publish(&tmp.join(name), solc, "token/real-token", Some(&declared(name)));
        out.insert(name.to_owned(), ArtifactSet::published(&dir, &o[name], Profile::Default).unwrap());
    }
    out
}

fn run(vault: &str, sets: &BTreeMap<String, ArtifactSet>, anvil: &Path) -> Report {
    evmtest::run_deployments_report(sets, anvil, &Deployments::parse(&render(vault)).unwrap()).unwrap()
}

fn assert_passes(what: &str, report: &Report) {
    assert!(report.failed.is_empty(), "{what}: {:#?}", &report.failed[..report.failed.len().min(20)]);
    println!("{what}: {} checks passed", report.passed.len());
}

/// The hand-written reference vault and both Rattle plans pass every step of the file, against both Rattle token
/// layouts and the doubles.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_vaults_agree_with_the_model() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let assets = assets(tmp.path(), &solc);
    let reference = solidity(&solc, &fixture("vault/ReferenceVault.sol"), &oracles()["vault"]);
    let plans = VAULTS.map(|vault| (vault, vault, publish_vault(tmp.path(), &solc, vault).1));
    // Each vault runs on its own node.
    std::thread::scope(|s| {
        for (what, vault, set) in [("reference vault", "vault", reference)].into_iter().chain(plans) {
            let mut sets = assets.clone();
            sets.insert(vault.into(), set);
            let anvil = &anvil;
            s.spawn(move || assert_passes(what, &run(vault, &sets, anvil)));
        }
    });
}

/// `floor` returns the quotient rounded up: a remainder adds one share or one asset.
fn rounds_up(yul: &str) -> String {
    let start = yul.rfind("function fn_floor(").expect("the runtime's floor");
    let (head, body) = yul.split_at(start);
    let exit = body.find("leave").expect("its exit");
    // p_6 is the remainder's low limb and r_0 the result's.
    format!("{head}{}r_0 := add(r_0, iszero(iszero(p_6)))\n                {}", &body[..exit], &body[exit..])
}

/// Every `require ok == true` after a token call dropped: `false` passes.
fn ignores_returns(yul: &str) -> String {
    let check = |l: &str| l.trim().starts_with("if iszero(eq(x") && l.trim().ends_with("_0, 1)) { revert(0, 0) }");
    assert_eq!(yul.lines().filter(|l| check(l)).count(), 3, "one token call in each of three endpoints");
    yul.lines().filter(|l| !check(l)).map(|l| format!("{l}\n")).collect()
}

/// `redeem` checks the owner's shares but does not debit them.
fn skips_debits(yul: &str) -> String {
    edit_fn(yul, "fn_decrease", "sub(p_0, p_2)", "p_0", 1)
}

/// Negative controls on the Rattle vault: each mutant of its generated Yul must first fail at the step that
/// exposes it, with the named check. The vault that rounds up mints three shares for four assets.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_runner_rejects_vault_mutants() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let mut sets = assets(tmp.path(), &solc);
    let (dir, _) = publish_vault(tmp.path(), &solc, "vault");
    let yul = std::fs::read_to_string(dir.join("vault.yul")).unwrap();
    type Mutate = fn(&str) -> String;
    let mutants: [(&str, Mutate, &str, &str, &str); 3] = [
        (
            "rounds up",
            rounds_up,
            "Three assets for two shares (X)",
            "deposit V b 4 b",
            "returns the model's data: 0x0000000000000000000000000000000000000000000000000000000000000003",
        ),
        (
            "token return ignored",
            ignores_returns,
            "Asset mode 1: false on the second call",
            "redeem V a 1 a a",
            "reverts with empty data and no logs",
        ),
        ("debits skipped", skips_debits, "Initialization (X)", "redeem V b 5 c b", "totalSupply slot: 0x"),
    ];
    let text = render("vault");
    let lines: Vec<&str> = text.lines().collect();
    for (what, mutate, title, step, needle) in mutants {
        let mutated = mutate(&yul);
        assert_ne!(mutated, yul, "{what}: the edit changed nothing");
        swap_bytecode(&dir, &solc, &mutated);
        sets.insert("vault".into(), ArtifactSet::published(&dir, &oracles()["vault"], Profile::Default).unwrap());
        // The section runs alone: rounding up also changes the views of the sections before it.
        let start = lines.iter().position(|l| l.starts_with(&format!("# {title}"))).unwrap();
        let line = start + lines[start..].iter().position(|l| *l == step).unwrap() + 1;
        let mut d = Deployments::parse(&text).unwrap();
        d.steps.retain(|s| s.line > start && s.line <= line);
        let report = evmtest::run_deployments_report(&sets, &anvil, &d).unwrap();
        let label = format!("SCENARIOS line {line} `{step}`");
        assert!(
            report.failed.iter().any(|f| f.starts_with(&label) && f.contains(needle)),
            "{what}: {label} does not report `{needle}`: {:#?}",
            report.failed.iter().take(8).collect::<Vec<_>>()
        );
        println!("{what}: rejected at {label}; {} failures", report.failed.len());
    }
}
