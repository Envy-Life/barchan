//! RFC 0030: the batch transfer of `rattle/examples/batch` and `batch_alt`, against hand-written Solidity peers and
//! an independent model.
//!
//! Every scenario runs on the Barchan build and the Solidity build under both profiles. After each transaction the
//! return or revert data, the logs and every storage word must be exactly what the model gives, so the builds also
//! agree with each other. The tests that need solc and Anvil read them from `BARCHAN_SOLC` and
//! `BARCHAN_ANVIL` and are ignored by default.

mod common;
#[path = "common/lang.rs"]
mod lang_support;
#[path = "lang_batch/model.rs"]
mod model;
#[path = "lang_batch/scenarios.rs"]
mod scenarios;

use std::path::{Path, PathBuf};

use num_bigint::BigUint;

use barchan::address::Address;
use barchan::tools::anvil::{Node, Outcome, ReadAnswer, ReadQuery};
use barchan::tools::solc::Profile;
use barchan::word::to_word;

use common::{example_dir, fixture, load, tools};
use lang_support::{Expect, Rng, compile_barchan, compile_solidity, copy_examples, edit, show};
use model::{Kind, Log, Model, Step, calldata};
use scenarios::{ACCOUNTS, ANN, BOB, OWNER, STRANGER, Scenario, n, pay};

/// The real export of `rattle/examples/batch_lib`, whose items the ledger calls.
const EXPORT: &str = "lang/real-batch_lib";
const KINDS: [Kind; 2] = [Kind::Payroll, Kind::Treasury];
const EXAMPLES: [&str; 3] = ["batch_lib", "batch", "batch_alt"];

/// One compiler's build of one contract.
struct Build {
    name: String,
    creation: Vec<u8>,
}

/// The directory of the kind's project beside `batch_lib`.
fn project(kind: Kind) -> &'static str {
    if kind == Kind::Payroll { "batch" } else { "batch_alt" }
}

/// Compiles `kind`'s project under `examples`.
fn barchan(solc: &Path, examples: &Path, kind: Kind, profile: Profile) -> Build {
    let root = examples.join(project(kind)).join(barchan::lang::FILE);
    let built = compile_barchan(solc, &root, Some(&load(EXPORT)), profile).unwrap_or_else(|e| panic!("{e}"));
    Build { name: format!("Barchan {kind:?} {profile}"), creation: built.creation }
}

fn solidity(solc: &Path, kind: Kind, profile: Profile) -> Build {
    let name = format!("{kind:?}");
    let file = format!("{name}.sol");
    let sources: Vec<(String, String)> = ["Shared.sol", &file]
        .map(|f| (f.to_owned(), std::fs::read_to_string(fixture(&format!("lang/{f}"))).unwrap()))
        .into();
    let built = compile_solidity(solc, &sources, &[(&file, &name)], profile).unwrap_or_else(|e| panic!("{e}"));
    Build { name: format!("Solidity {kind:?} {profile}"), creation: built.into_iter().next().unwrap().creation }
}

fn examples() -> PathBuf {
    example_dir("batch").parent().unwrap().to_owned()
}

/// Runs `scenario` on `build` and lists every difference from the model.
fn run(node: &Node, build: &Build, scenario: &Scenario, admitted: Option<Address>) -> Vec<String> {
    let mut differences = vec![];
    let mut differ = |at: &str, what: &str, got: String, want: String| {
        if got != want {
            differences.push(format!("{} on {}, {at}: {what} is {got}, not {want}", scenario.name, build.name));
        }
    };
    let creation = [build.creation.clone(), scenario.setup.args()].concat();
    let created = node.create_from(&OWNER, &creation, 0).unwrap();
    let (model, want) = Model::create(&scenario.setup);
    differ("creation", "success", created.mined.success.to_string(), model.is_some().to_string());
    differ("creation", "the logs", model::show_logs(&logs(&created.mined.logs)), model::show_logs(&want.logs));
    let (Some(address), Some(mut model)) = (created.address, model) else {
        if !created.mined.success {
            let end = Outcome::Reverted(node.trace(&created.mined.hash).unwrap().output);
            differ("creation", "the revert", show(&end), show(&want.end.outcome()));
        }
        return differences;
    };
    model.admitted = admitted;
    compare_state(node, &address, &model, |what, got, want| differ("creation", what, got, want));
    for (i, (from, call)) in scenario.steps.iter().enumerate() {
        let at = format!("step {i}, {call} from {from}");
        let data = call.data();
        // The simulation shows the exact return or revert data. The transaction shows what survives.
        let end = node.call_from(from, &address, &data, 0).unwrap();
        let mined = node.transact_from(from, &address, &data, 0).unwrap();
        let Step { end: want, logs: want_logs } = model.apply(*from, call);
        differ(&at, "the result", show(&end), show(&want.outcome()));
        differ(&at, "success", mined.success.to_string(), matches!(want, Expect::Returns(_)).to_string());
        for log in &mined.logs {
            differ(&at, "the emitter", log.address.to_string(), address.to_ascii_lowercase());
        }
        differ(&at, "the log list", model::show_logs(&logs(&mined.logs)), model::show_logs(&want_logs));
        compare_state(node, &address, &model, |what, got, want| differ(&at, what, got, want));
    }
    differences
}

fn logs(logs: &[barchan::tools::anvil::Log]) -> Vec<Log> {
    logs.iter().map(|l| (l.topics.clone(), l.data.clone())).collect()
}

/// Reads every storage word and view of the contract at `address`.
fn compare_state(node: &Node, address: &str, model: &Model, mut differ: impl FnMut(&str, String, String)) {
    let storage = model.storage(&ACCOUNTS);
    let views = model.views(&ACCOUNTS);
    let calls: Vec<Vec<u8>> = views.iter().map(|(signature, args, _)| calldata(signature, args)).collect();
    let reads = storage.iter().map(|(_, slot, _)| ReadQuery::Storage { address, slot: *slot });
    let calls = calls.iter().map(|data| ReadQuery::Call { to: address, data, value_wei: 0 });
    let answers = node.read_batch(&reads.chain(calls).collect::<Vec<_>>()).unwrap();
    let (words, results) = answers.split_at(storage.len());
    for ((what, _, want), got) in storage.iter().zip(words) {
        let ReadAnswer::Storage(got) = got else { unreachable!("a storage query") };
        differ(what, hex::encode(got), hex::encode(want));
    }
    for ((signature, args, want), got) in views.iter().zip(results) {
        let ReadAnswer::Call(got) = got else { unreachable!("a call query") };
        differ(&format!("{signature} {args:02x?}"), show(got), show(&Outcome::Returned(want.to_vec())));
    }
}

/// The model gives the RFC's numbers, worked out by hand. The Anvil tests rest on it.
#[test]
fn the_model_gives_the_rfcs_results() {
    let scenario = scenarios::headline(Kind::Payroll);
    let (model, created) = Model::create(&scenario.setup);
    let mut model = model.unwrap();
    assert_eq!(created.logs.len(), 2, "the first owner and the minted supply");
    let balances = |m: &Model| [OWNER, ANN, BOB].map(|a| m.balance(a));

    let failed = model.apply(OWNER, &pay(0, &[(ANN, 4), (BOB, 7)]));
    assert_eq!((failed.end, failed.logs.len()), (Expect::Rejects, 0));
    assert_eq!(balances(&model), [n(10), n(0), n(0)]);

    let paid = model.apply(OWNER, &pay(0, &[(ANN, 4), (BOB, 6)]));
    assert_eq!(paid.end, Expect::Returns([to_word(&n(2)), to_word(&n(10))].concat()));
    assert_eq!(balances(&model), [n(0), n(4), n(6)]);
    let values: Vec<BigUint> = paid.logs.iter().map(|(_, data)| BigUint::from_bytes_be(&data[..32])).collect();
    assert_eq!(values, [n(4), n(6), n(0)], "two transfers in order, then the batch's mode");
}

/// How each step of each fixed scenario ends, worked out by hand: `+` returns, `-` reverts with empty data and `!`
/// panics with 0x11.
#[test]
fn the_model_gives_the_outcomes_worked_out_by_hand() {
    let forty_failures = format!("{}+", "-".repeat(40));
    let both = [
        ("LANG2-B02", "+++++-------"),
        ("LANG2-B03", forty_failures.as_str()),
        ("LANG2-B04", "++++-+"),
        ("LANG2-B05", "+++-+-+"),
        ("LANG2-B06", "+!+-+"),
        ("LANG3-B07", "--+----+"),
        ("LANG2-B08", "---"),
    ];
    for (kind, headline, overrides) in
        [(Kind::Payroll, "-+-", "++++++---+--+----"), (Kind::Treasury, "+-+-", "+----++--+--+-++-")]
    {
        let own = [("LANG2-B01", headline), ("LANG3-B09", overrides)];
        for (id, want) in both.into_iter().chain(own) {
            let all = scenarios::fixed(kind);
            let scenario = all.iter().find(|s| s.name.starts_with(id)).unwrap();
            let mut model = Model::create(&scenario.setup).0.unwrap();
            let ends: String = scenario
                .steps
                .iter()
                .map(|(from, call)| match model.apply(*from, call).end {
                    Expect::Returns(_) => '+',
                    Expect::Rejects => '-',
                    Expect::Panics(code) => {
                        assert_eq!(code, 0x11);
                        '!'
                    }
                })
                .collect();
            assert_eq!(ends, want, "{}", scenario.name);
        }
    }
    use Expect::{Panics, Rejects, Returns};
    for (kind, want) in [
        (Kind::Payroll, vec![Rejects, Returns(vec![])]),
        (Kind::Treasury, vec![Rejects, Returns(vec![]), Rejects, Panics(0x11), Panics(0x11)]),
    ] {
        let creations: Vec<Expect> = scenarios::fixed(kind)
            .iter()
            .filter(|s| s.name.starts_with("LANG3-B10"))
            .map(|s| Model::create(&s.setup).1.end)
            .collect();
        assert_eq!(creations, want, "{kind:?}");
    }
}

/// Supply is conserved, and a failed step changes nothing, over many random histories. A model that broke either
/// would accept a contract that did.
#[test]
fn the_model_conserves_supply() {
    let mut rng = Rng::fresh("the model");
    let (mut passed, mut failed) = (0, 0);
    for index in 0..200 {
        for kind in KINDS {
            let scenario = scenarios::random(kind, &mut rng, index);
            let mut model = Model::create(&scenario.setup).0.unwrap();
            for (from, call) in &scenario.steps {
                let before = model.clone();
                let step = model.apply(*from, call);
                assert_eq!(model.balances.values().sum::<BigUint>(), model.supply, "{}", scenario.name);
                if matches!(step.end, Expect::Returns(_)) {
                    passed += 1;
                } else {
                    failed += 1;
                    assert!(step.logs.is_empty());
                    assert_eq!(
                        (model.owner, model.operator, model.balances),
                        (before.owner, before.operator, before.balances.clone())
                    );
                    model = before;
                }
            }
        }
    }
    // Both outcomes must be common, or the random scenarios test little.
    assert!(passed > 1_000 && failed > 500, "{passed} steps passed and {failed} failed");
}

/// Runs every scenario on `compile`'s builds, one node per build so that they run side by side.
fn agree(compile: impl Fn(&Path, Kind, Profile) -> Build + Sync) {
    let (solc, anvil) = tools();
    let mut rng = Rng::fresh("random batches");
    let mut all: Vec<Scenario> = KINDS.into_iter().flat_map(scenarios::fixed).collect();
    for index in 0..30 {
        all.extend(KINDS.map(|kind| scenarios::random(kind, &mut rng, index)));
    }
    let builds: Vec<(Kind, Profile)> = KINDS.into_iter().flat_map(|k| Profile::ALL.map(|p| (k, p))).collect();
    let differences = lang_support::parallel(builds.len(), |i| {
        let (kind, profile) = builds[i];
        let build = compile(&solc, kind, profile);
        let node = Node::start(&anvil).unwrap();
        let own: Vec<&Scenario> = all.iter().filter(|s| s.setup.kind == kind).collect();
        let steps: usize = own.iter().map(|s| s.steps.len()).sum();
        let found: Vec<String> = own.iter().flat_map(|s| run(&node, &build, s, None)).collect();
        println!("{}: {} scenarios, {steps} transactions, {} differences", build.name, own.len(), found.len());
        found
    })
    .concat();
    assert!(differences.is_empty(), "{} differences:\n{}", differences.len(), first(&differences));
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_barchan_builds_agree_with_the_model() {
    agree(|solc, kind, profile| barchan(solc, &examples(), kind, profile));
}

/// The peers share nothing with this repository's compiler, so this checks the model and the scenarios themselves.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_solidity_peers_agree_with_the_model() {
    agree(solidity);
}

fn first(differences: &[String]) -> String {
    differences.iter().take(8).cloned().collect::<Vec<_>>().join("\n")
}

/// A plausible miscompilation, made in the shared ledger's source.
struct Mutant {
    what: &'static str,
    edits: &'static [(&'static str, &'static str)],
    scenario: fn(Kind) -> Scenario,
    /// Part of the difference that the scenario must report.
    caught: &'static str,
}

const MUTANTS: [Mutant; 4] = [
    // It still returns and logs the full count and total.
    Mutant {
        what: "the last payment is skipped",
        edits: &[("settle(caller, payment);", "if i + 1 < count { settle(caller, payment); }")],
        scenario: scenarios::headline,
        caught: "the log list",
    },
    Mutant {
        what: "authorization is skipped",
        edits: &[("        only_authorized();\n", "")],
        scenario: scenarios::unauthorized,
        caught: "success is true, not false",
    },
    Mutant {
        what: "a failed payment is ignored",
        edits: &[("settle(caller, payment);", "if payment.amount <= balances[caller] { settle(caller, payment); }")],
        scenario: scenarios::headline,
        caught: "success is true, not false",
    },
    Mutant {
        what: "a long batch is cut short",
        edits: &[
            ("require(count <= CAPACITY);", ""),
            ("in 0..count {", "in 0..(count < CAPACITY ? count : CAPACITY) {"),
        ],
        scenario: scenarios::lengths,
        caught: "success is true, not false",
    },
];

/// The comparison can fail: the named scenario passes on the intact source and reports each mutant.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_comparison_catches_mutants() {
    let (solc, anvil) = tools();
    let node = Node::start(&anvil).unwrap();
    for Mutant { what, edits, scenario, caught } in MUTANTS {
        for kind in KINDS {
            let tmp = tempfile::tempdir().unwrap();
            let copy = copy_examples(&EXAMPLES, tmp.path());
            let intact = run(&node, &barchan(&solc, &copy, kind, Profile::Default), &scenario(kind), None);
            assert!(intact.is_empty(), "{}", first(&intact));
            for (from, to) in edits {
                edit(&copy.join("batch_lib/ledger.barchan"), from, to);
            }
            let found = run(&node, &barchan(&solc, &copy, kind, Profile::Default), &scenario(kind), None);
            assert!(found.iter().any(|d| d.contains(caught)), "{what} on {kind:?}: not caught; {}", first(&found));
            println!("{what} on {kind:?}: caught, {} differences", found.len());
        }
    }
}

/// One edit to the shared policy changes both projects. The edited builds follow the edited policy, and no longer
/// the old one.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_change_to_the_shared_policy_reaches_both_projects() {
    let (solc, anvil) = tools();
    let node = Node::start(&anvil).unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let copy = copy_examples(&EXAMPLES, tmp.path());
    let before = KINDS.map(|kind| barchan(&solc, &copy, kind, Profile::Default));
    edit(
        &copy.join("batch_lib/policy.barchan"),
        "return who == admin;",
        &format!("return who == admin || who == {STRANGER};"),
    );
    let after = KINDS.map(|kind| barchan(&solc, &copy, kind, Profile::Default));
    for ((kind, before), after) in KINDS.into_iter().zip(before).zip(after) {
        let scenario = scenarios::unauthorized(kind);
        for (build, policy) in [(&before, None), (&after, Some(STRANGER))] {
            let found = run(&node, build, &scenario, policy);
            assert!(found.is_empty(), "{}", first(&found));
        }
        for (build, policy) in [(&before, Some(STRANGER)), (&after, None)] {
            assert!(!run(&node, build, &scenario, policy).is_empty(), "{kind:?} ignores the policy");
        }
    }
}

/// The code of a Solidity file without comments, `pragma`, imports and white space. The files hold no string literal.
fn solidity_code(source: &str) -> String {
    let lines = source.lines().map(|l| l.split("//").next().unwrap().trim());
    lines.filter(|l| !l.starts_with("import ") && !l.starts_with("pragma ")).flat_map(str::split_whitespace).collect()
}

/// A case of the conformance suite cannot import, so the suite keeps these peers in one file.
#[test]
fn the_suite_copies_the_solidity_peers_unchanged() {
    let peers = ["Shared.sol", "Payroll.sol", "Treasury.sol"]
        .map(|f| solidity_code(&std::fs::read_to_string(fixture(&format!("lang/{f}"))).unwrap()));
    let suite = Path::new(env!("CARGO_MANIFEST_DIR")).join("compat/cases/applications/batch-projects.sol");
    assert!(peers.iter().all(|p| p.contains("contract")), "{peers:?}");
    assert_eq!(solidity_code(&std::fs::read_to_string(suite).unwrap()), peers.concat());
}
