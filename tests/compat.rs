//! RFC 0029: the conformance runner on its exchange cases, on controls that must fail, and on small suites that
//! must not pass for parity.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use serde_json::{Value, json};
use tempfile::TempDir;

use barchan::compat::{self, Config, Gate, Summary};
use barchan::tools::solc::Profile;

mod common;
use common::{repo, tools};

/// Every mandatory case. `FREEZE` lives in the suite, so removing a case together with its line there would go unseen;
/// this list is the one place outside it that names what parity needs. Keep it sorted.
const MANDATORY: &[&str] = &[
    "applications/create-factory-nonce",
    "applications/create2-factory",
    "applications/create2-failures",
    "applications/erc1155-batch-middle-item-fails",
    "applications/erc1155-batch-receiver-rejection",
    "applications/erc1155-batch-repeated-and-self",
    "applications/erc1155-batch-transfer",
    "applications/erc1155-batch-undone",
    "applications/erc1155-raw-answers",
    "applications/erc1155-receiver-payloads",
    "applications/erc1155-receiver-sees-transfer",
    "applications/erc1155-receiver-sends-back",
    "applications/erc1155-single-transfer",
    "applications/erc20-metadata-name-lengths",
    "applications/erc20-metadata-two-tokens",
    "applications/erc4626-deposit-redeem",
    "applications/erc4626-empty-vault-and-zero-amounts",
    "applications/erc4626-failure-after-asset-transfer",
    "applications/erc4626-limits",
    "applications/erc4626-rounding-boundary",
    "applications/erc4626-rounding-every-direction",
    "applications/erc4626-share-metadata",
    "applications/erc721-operator-approval",
    "applications/erc721-raw-answers",
    "applications/erc721-receiver-callback",
    "applications/erc721-receiver-payloads",
    "applications/erc721-receiver-rejection",
    "applications/erc721-receiver-sees-transfer",
    "applications/erc721-receiver-sends-on",
    "applications/erc721-receivers-refuse",
    "applications/erc721-second-receiver-refuses",
    "applications/escrow-adds-deposits-and-clears-first",
    "applications/escrow-party-refuses-before-release",
    "applications/escrow-refuses-stray-calls",
    "applications/escrow-rejects-invalid-calls",
    "applications/escrow-release-and-refund",
    "applications/lib-cash-token",
    "applications/lib-cash-token-failures",
    "applications/lib-managed-supply-failures",
    "applications/lib-managed-supply-lifecycle",
    "applications/lib-points-token",
    "applications/lib-points-token-failures",
    "applications/lib-safe-erc20-approvals",
    "applications/lib-safe-erc20-replies",
    "applications/lib-safe-erc20-transfers",
    "applications/managed-token-failures",
    "applications/managed-token-lifecycle",
    "applications/proxy-failed-upgrade",
    "applications/proxy-upgrade-keeps-storage",
    "applications/router-each-call-fails",
    "applications/router-final-call-fails",
    "applications/router-round-trip",
    "applications/router-swap-and-deposit",
    "applications/state-handover-code",
    "applications/state-handover-proxy",
    "contracts/callback-sees-updated-state",
    "contracts/context-direct-and-forwarded",
    "contracts/control-low-level-call",
    "contracts/create2-address",
    "contracts/creation-effects",
    "contracts/delegatecall-context",
    "contracts/delegatecall-through-proxy",
    "contracts/dispatch-entry-points",
    "contracts/events-raw-order",
    "contracts/fallback-echo-bytes",
    "contracts/fallback-input-output",
    "contracts/lone-narrow-fields",
    "contracts/peers-call-each-other",
    "contracts/reply-kinds",
    "contracts/revert-data-kinds",
    "contracts/rollback-caught-and-outer",
    "contracts/static-call-covers-nested-writes",
    "contracts/storage-array-growth",
    "contracts/storage-layout-neighbors",
    "contracts/storage-layout-string-lengths",
    "contracts/transient-rollback",
    "contracts/try-catch-clauses",
    "exchange/getters-refuse-ether",
    "exchange/liquidity",
    "exchange/liquidity-limits",
    "exchange/liquidity-reversed",
    "exchange/payout-returns-false",
    "exchange/payout-returns-false-reversed",
    "exchange/payout-reverts",
    "exchange/refuses-ether",
    "exchange/remove-zero-payout",
    "exchange/state-before-calls",
    "exchange/state-before-calls-reversed",
    "exchange/swap-906",
    "exchange/swap-906-reversed",
    "exchange/swap-907-rolls-back",
    "exchange/swap-907-rolls-back-reversed",
    "exchange/swap-allowance-99",
    "exchange/swap-allowance-99-reversed",
    "exchange/swap-large-reserves",
    "exchange/swap-other-caller",
    "exchange/swap-reserve-cap",
    "exchange/swap-reserve-cap-reversed",
    "exchange/swap-y-for-x",
    "exchange/swap-y-for-x-reversed",
    "exchange/token-allowances",
    "exchange/token-returns",
    "exchange/token-returns-reversed",
    "exchange/token-reverts-with-true",
    "exchange/token-transfers",
    "exchange/token-wide-amounts",
    "exchange/token-without-code",
    "tooling/abi-array-bounds",
    "tooling/abi-callers-dynamic",
    "tooling/abi-callers-static",
    "tooling/abi-dynamic-shapes",
    "tooling/abi-ether-entry-points",
    "tooling/abi-fallback-echo",
    "tooling/abi-fixed-array-elements",
    "tooling/abi-indexed-nested",
    "tooling/abi-nonstrict-limits",
    "tooling/abi-nonstrict-nested",
    "tooling/abi-static-shapes",
    "types/block-properties",
    "types/block-values",
    "types/block-values-direct-and-forwarded",
    "types/delete-nested",
    "types/msg-and-tx-properties",
];

fn config(suite: PathBuf, out: PathBuf, gate: Gate) -> Config {
    let (solc, anvil) = tools();
    Config {
        suite,
        out,
        profiles: Profile::ALL.to_vec(),
        cases: vec![],
        areas: vec![],
        gate,
        artifacts: BTreeMap::new(),
        freeze: false,
        solc,
        anvil,
    }
}

/// The failure classes of a report by case ID, over every run of the case. A run without a failure is `null`.
fn classes(report: &Value) -> BTreeMap<String, BTreeSet<String>> {
    let class = |run: &Value| run["failure"]["class"].as_str().unwrap_or("null").to_owned();
    let of = |c: &Value| c["runs"].as_array().unwrap().iter().map(class).collect();
    report["cases"].as_array().unwrap().iter().map(|c| (c["id"].as_str().unwrap().to_owned(), of(c))).collect()
}

/// Replays `file` with the pinned tools.
fn replay(file: &Path) -> anyhow::Result<compat::Reproduced> {
    let (solc, anvil) = tools();
    compat::replay(file, &solc, &anvil)
}

/// A suite with one small case, outside the repository and without its examples.
struct Tiny {
    tmp: TempDir,
    runs: usize,
}

impl Tiny {
    fn new() -> Tiny {
        let tmp = TempDir::new().unwrap();
        for dir in ["suite/inventory", "suite/cases/tiny"] {
            fs::create_dir_all(tmp.path().join(dir)).unwrap();
        }
        let t = Tiny { tmp, runs: 0 };
        let inventory = json!({
            "schema": "barchan.compat-inventory/1", "area": "tiny",
            "sections": [{ "docs": "none", "capabilities": ["tiny.answer"] }],
            "capabilities": [{ "id": "tiny.answer", "title": "An answer", "owner": "BASE" }],
        });
        t.write("inventory/tiny.json", &inventory.to_string());
        t.write(
            "cases/tiny/answer.sol",
            "// SPDX-License-Identifier: Apache-2.0\npragma solidity 0.8.30;\ncontract C { function f() external pure returns (uint256) { return 42; } }\n",
        );
        t.write("cases/tiny/answer.barchan", "contract C { fn f() external pure -> uint256 { return 42; } }\n");
        t.case("answer", json!({ "program": "answer.barchan" }));
        t
    }

    fn write(&self, path: &str, text: &str) {
        let at = self.tmp.path().join("suite").join(path);
        fs::create_dir_all(at.parent().unwrap()).unwrap();
        fs::write(at, text).unwrap();
    }

    /// Writes the mandatory case `tiny/<name>` with this Barchan side.
    fn case(&self, name: &str, barchan: Value) {
        self.answers(name, json!({ "reference": { "source": "answer.sol", "contract": "C" }, "barchan": barchan }));
    }

    /// Writes the mandatory case `tiny/<name>`, in which this component `C` answers 42.
    fn answers(&self, name: &str, component: Value) {
        let answer = json!({ "returns": { "types": "(uint256)", "values": ["42"] } });
        self.steps(name, component, json!([{ "deploy": "C" }, { "view": "C", "signature": "f()", "expect": answer }]));
    }

    /// Writes the mandatory case `tiny/<name>` with this component `C` and these steps.
    fn steps(&self, name: &str, component: Value, steps: Value) {
        let case = json!({
            "schema": "barchan.compat-case/1", "id": format!("tiny/{name}"), "title": "f returns 42",
            "capability": "tiny.answer", "class": "valid", "mandatory": true, "derivation": "The source says 42.",
            "components": { "C": component },
            "steps": steps,
        });
        self.write(&format!("cases/tiny/{name}.json"), &case.to_string());
    }

    /// The case `tiny/answer` after `edit`.
    fn edited(&self, edit: impl FnOnce(&mut Value)) -> String {
        let answer = fs::read_to_string(self.tmp.path().join("suite/cases/tiny/answer.json")).unwrap();
        let mut case: Value = serde_json::from_str(&answer).unwrap();
        edit(&mut case);
        case.to_string()
    }

    /// Where the last run wrote.
    fn out(&self) -> PathBuf {
        self.tmp.path().join(format!("out{}", self.runs))
    }

    /// The one replay that the last run wrote.
    fn replay(&self) -> Value {
        let dir = self.out().join("replays");
        let files: Vec<PathBuf> = fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
        let [file] = files.as_slice() else { panic!("not one replay: {files:?}") };
        serde_json::from_slice(&fs::read(file).unwrap()).unwrap()
    }

    /// Runs `bundle` as a replay file.
    fn rerun(&self, bundle: &Value) -> anyhow::Result<compat::Reproduced> {
        let file = self.tmp.path().join("replay.json");
        fs::write(&file, bundle.to_string()).unwrap();
        replay(&file)
    }

    /// Writes a copy of `tiny/answer` that is not mandatory.
    fn optional(&self, name: &str) {
        let case = self.edited(|case| {
            case["id"] = format!("tiny/{name}").into();
            case["mandatory"] = false.into();
        });
        self.write(&format!("cases/tiny/{name}.json"), &case);
    }

    fn run(&mut self, edit: impl FnOnce(&mut Config)) -> Summary {
        self.runs += 1;
        let mut cfg = config(self.tmp.path().join("suite"), self.out(), Gate::Parity);
        edit(&mut cfg);
        compat::run(&cfg).unwrap()
    }
}

/// The number of runs of a report that ended so.
fn count(s: &Summary, outcome: &str) -> u64 {
    s.report["totals"]["outcomes_by_verdict"][outcome].as_u64().unwrap()
}

/// Asserts that the parity gate failed and that one of its problems contains `text`.
fn blocked(s: &Summary, text: &str) {
    assert!(s.problems.iter().any(|p| p.contains(text)), "no problem contains `{text}`: {:?}", s.problems);
}

#[test]
fn no_mandatory_case_is_lost() {
    let mut found = vec![];
    for area in fs::read_dir(repo("compat/cases")).unwrap() {
        for file in fs::read_dir(area.unwrap().path()).unwrap().map(|e| e.unwrap().path()) {
            if file.extension().is_some_and(|e| e == "json") {
                let case: Value = serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
                if case["mandatory"] == true {
                    found.push(case["id"].as_str().unwrap().to_owned());
                }
            }
        }
    }
    found.sort();
    assert_eq!(found, MANDATORY, "if a mandatory case was added or removed on purpose, edit `MANDATORY`");
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn every_case_does_what_it_declares_and_every_mandatory_case_matches() {
    let tmp = TempDir::new().unwrap();
    let s = compat::run(&config(repo("compat"), tmp.path().join("out"), Gate::Parity)).unwrap();
    assert_eq!(s.problems, [] as [&str; 0], "{}", s.text);
    assert_eq!(s.report["declared"]["pass"], true, "{}", s.report["declared"]);
    let cases = s.report["cases"].as_array().unwrap();
    let exchange: Vec<&Value> = cases.iter().filter(|c| c["id"].as_str().unwrap().starts_with("exchange/")).collect();
    for c in exchange.iter().filter(|c| c["mandatory"] == true) {
        assert!(c["runs"].as_array().unwrap().iter().all(|r| r["outcome"] == "matched"), "{c:#}");
    }
    // The 906 swap replaces every nonempty subset of its three contracts under both profiles.
    let swap = exchange.iter().find(|c| c["id"] == "exchange/swap-906").unwrap();
    assert_eq!(swap["runs"].as_array().unwrap().len(), 14);
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_independent_review_suite_matches() {
    let tmp = TempDir::new().unwrap();
    let s = compat::run(&config(repo("compat/review"), tmp.path().join("out"), Gate::Declared)).unwrap();
    assert_eq!(s.problems, [] as [&str; 0], "{}", s.text);
    let runs = s.report["cases"].as_array().unwrap().iter().flat_map(|c| c["runs"].as_array().unwrap());
    assert!(runs.clone().count() > 0 && runs.clone().all(|r| r["outcome"] == "matched"), "{}", s.text);
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn every_control_fails_in_its_own_class_and_replays() {
    let tmp = TempDir::new().unwrap();
    let cfg = config(repo("compat/controls"), tmp.path().join("out"), Gate::Parity);
    let s = compat::run(&cfg).unwrap();
    let want = [
        ("acceptance-that-is-refused", "stale-declaration"),
        ("accepted-with-a-wrong-result", "compiler-disagreement"),
        ("batch-accepts-single-answer", "compiler-disagreement"),
        ("batch-ignores-repeated-id", "compiler-disagreement"),
        ("batch-keeps-first-items", "compiler-disagreement"),
        ("both-differ", "both-differ"),
        ("broken-reference", "broken-reference"),
        ("broken-reference-of-one-of-two", "broken-reference"),
        ("broken-reference-under-a-strict-caller", "broken-reference"),
        ("callback-before-transfer", "compiler-disagreement"),
        ("careless-router", "compiler-disagreement"),
        ("child-that-nothing-creates", "shared-mismatch"),
        ("endless-call", "compiler-disagreement"),
        ("endless-deployment", "broken-reference"),
        ("failed-deployment", "compiler-disagreement"),
        ("fails-before-its-revert", "compiler-disagreement"),
        ("fee-free-both", "shared-mismatch"),
        ("generous-vault", "compiler-disagreement"),
        ("halt-behind-a-caller", "compiler-disagreement"),
        ("halt-behind-a-view", "compiler-disagreement"),
        ("halt-in-the-reference", "broken-reference"),
        ("invalid-for-a-revert", "compiler-disagreement"),
        ("kept-wei", "compiler-disagreement"),
        ("later-regression", "compiler-disagreement"),
        ("missed-clear", "compiler-disagreement"),
        ("moved-word", "compiler-disagreement"),
        ("needless-layout", "stale-declaration"),
        ("other-value", "compiler-disagreement"),
        ("refusal-for-another-reason", "compiler-disagreement"),
        ("refusal-that-is-accepted", "stale-declaration"),
        ("refused-at-runtime", "compiler-disagreement"),
        ("refused-by-file-name", "compiler-disagreement"),
        ("refused-by-the-compiler", "incorrect-rejection"),
        ("refused-for-another-reason", "compiler-disagreement"),
        ("refused-program", "incorrect-rejection"),
        ("second-wrong-slot", "compiler-disagreement"),
        ("shared-by-one-of-two", "shared-mismatch"),
        ("shifted-field-offset", "compiler-disagreement"),
        ("stale-declaration", "stale-declaration"),
        ("transfer-kept", "compiler-disagreement"),
        ("vanished-difference", "stale-declaration"),
        ("vanished-slot", "stale-declaration"),
        ("whole-over-solidity-state", "compiler-disagreement"),
        ("write-kept-after-rollback", "compiler-disagreement"),
        ("writes-delayed-until-return", "compiler-disagreement"),
        ("wrong-expectation", "shared-mismatch"),
        ("wrong-pin", "broken-expectation"),
        ("wrong-pin-reason", "broken-expectation"),
        ("wrong-program", "compiler-disagreement"),
        ("wrong-recipient", "compiler-disagreement"),
        ("wrong-refund-recipient", "compiler-disagreement"),
        ("wrong-tail-offset", "compiler-disagreement"),
        ("wrong-topic", "compiler-disagreement"),
        ("wrong-word-under-layout", "compiler-disagreement"),
        ("wrongly-accepted", "incorrect-acceptance"),
    ];
    let want = want.map(|(id, class)| (format!("controls/{id}"), BTreeSet::from([class.to_owned()])));
    assert_eq!(classes(&s.report), BTreeMap::from(want));

    let find =
        |id: &str| s.report["cases"].as_array().unwrap().iter().find(|c| c["id"] == id).unwrap()["runs"][0].clone();
    // The fee-free pool pays 909 where the model says 906, and both sides agree on it.
    let first = &find("controls/fee-free-both")["failure"];
    assert_eq!((&first["step"], &first["observable"]), (&json!(6), &json!("output")), "{first:#}");
    let numbers = |v: &Value| u128::from_str_radix(v.as_str().unwrap().trim_start_matches("0x"), 16).unwrap();
    let d = &find("controls/fee-free-both")["differences"][0];
    assert_eq!((numbers(&d["expected"]), numbers(&d["observed"])), (906, 909));

    for (id, step, observable) in [
        ("moved-word", 1, "storage"),
        ("kept-wei", 1, "balances"),
        ("later-regression", 3, "output"),
        ("second-wrong-slot", 1, "storage"),
        ("failed-deployment", 0, "status"),
        ("child-that-nothing-creates", 2, "creations"),
        ("endless-call", 1, "status"),
        ("endless-deployment", 0, "status"),
        ("halt-behind-a-caller", 2, "halts"),
        ("halt-behind-a-view", 1, "halts"),
        ("halt-in-the-reference", 2, "halts"),
        ("invalid-for-a-revert", 1, "status"),
        ("wrong-word-under-layout", 1, "storage"),
        ("wrong-recipient", 1, "balances"),
        ("wrong-refund-recipient", 5, "balances"),
        ("write-kept-after-rollback", 3, "storage"),
        ("writes-delayed-until-return", 2, "logs"),
        ("missed-clear", 2, "storage"),
        ("shifted-field-offset", 5, "output"),
        ("whole-over-solidity-state", 3, "status"),
        ("wrong-tail-offset", 4, "output"),
        ("wrong-topic", 1, "logs"),
        ("accepted-with-a-wrong-result", 1, "output"),
        ("refusal-for-another-reason", 0, "compilation"),
        ("batch-accepts-single-answer", 6, "status"),
        ("batch-ignores-repeated-id", 4, "status"),
        ("batch-keeps-first-items", 6, "status"),
        ("callback-before-transfer", 3, "logs"),
        ("careless-router", 9, "status"),
        ("generous-vault", 6, "output"),
    ] {
        let run = find(&format!("controls/{id}"));
        let failure = &run["failure"];
        assert_eq!((&failure["step"], &failure["observable"]), (&json!(step), &json!(observable)), "{failure:#}");
    }
    // Each of these fails for its own reason and no other: Party misses its 7 wei, 13 stays where 5 was, and the receiver
    // sees the credits from before the transfer.
    let first = |id: &str| {
        let d = find(&format!("controls/{id}"))["differences"][0].clone();
        (d["detail"].as_str().unwrap().to_owned(), d["expected"].clone(), d["observed"].clone())
    };
    assert_eq!(first("wrong-refund-recipient"), ("Party".to_owned(), json!("7"), json!("0")));
    let (slot, wanted, kept) = first("write-kept-after-rollback");
    assert!(slot.starts_with("Shelf["), "{slot}");
    assert_eq!((numbers(&wanted), numbers(&kept)), (5, 13));
    let (_, wanted, late) = first("writes-delayed-until-return");
    let seen = |logs: &Value| {
        let data = logs[1]["data"].as_str().unwrap()[2..].to_owned();
        [&data[..64], &data[64..128]].map(|w| u128::from_str_radix(w, 16).unwrap())
    };
    assert_eq!((seen(&wanted), seen(&late)), ([70, 30], [100, 0]));
    assert_eq!(wanted[0], late[0]);
    // The state of the old contract is read one byte off, the data of the long label stays, and only topic 0 differs.
    let (_, wanted, read) = first("shifted-field-offset");
    assert_eq!((numbers(&wanted), numbers(&read)), (6, 0));
    let (slot, wanted, kept) = first("missed-clear");
    assert!(slot.starts_with("C[0xb10e2d52"), "{slot}");
    assert_eq!((numbers(&wanted), &kept.as_str().unwrap()[..10]), (0, "0x30313233"));
    let (_, wanted, logged) = first("wrong-topic");
    assert_ne!(wanted[0]["topics"][0], logged[0]["topics"][0]);
    assert_eq!((&wanted[0]["topics"][1], &wanted[0]["data"]), (&logged[0]["topics"][1], &logged[0]["data"]));
    let d = &find("controls/invalid-for-a-revert")["differences"][0];
    assert_eq!((&d["expected"], &d["observed"]), (&json!("revert"), &json!("out-of-gas")));
    let refused = find("controls/refused-program")["failure"]["message"].clone();
    assert!(refused.as_str().unwrap().contains("undeclared.barchan:3:16: unknown name `wide`"), "{refused}");

    // Every failure has a replay that works away from the suite and shows the same failure.
    let away = TempDir::new().unwrap();
    let mut replays: Vec<PathBuf> =
        fs::read_dir(tmp.path().join("out/replays")).unwrap().map(|e| e.unwrap().path()).collect();
    assert_eq!(replays.len() as u64, s.report["totals"]["outcomes"].as_u64().unwrap());
    // The profile only selects how the same sources compile, so one replay of each kind of case covers the second one.
    let both = ["controls-broken-reference.", "controls-wrong-program."];
    replays.retain(|p| {
        let name = p.file_name().unwrap().to_str().unwrap();
        name.contains(".default.") || both.iter().any(|b| name.starts_with(b))
    });
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..std::thread::available_parallelism().map_or(1, |n| n.get() / 2).clamp(1, 8) {
            scope.spawn(|| {
                while let Some(file) = replays.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let copy = away.path().join(file.file_name().unwrap());
                    fs::copy(file, &copy).unwrap();
                    let again = replay(&copy).unwrap_or_else(|e| panic!("{}: {e:#}", file.display()));
                    assert_eq!(again.result["reproduced"], true);
                }
            });
        }
    });
    let bundle_of = |id: &str, component: &str| -> Value {
        let file = tmp.path().join(format!("out/replays/controls-{id}.default.{component}.json"));
        serde_json::from_slice(&fs::read(file).unwrap()).unwrap()
    };
    let bundle = |id: &str| bundle_of(id, "P");
    // A replay keeps the imports of a program in their places.
    let names: Vec<String> = bundle_of("wrong-program", "C")["files"].as_object().unwrap().keys().cloned().collect();
    assert_eq!(names, ["Box.sol", "program-C/controls/wrong-program.barchan", "program-C/shared/step.barchan"]);
    // What is left of this case no longer expects a revert, so it no longer claims one.
    let b = bundle_of("fails-before-its-revert", "C");
    assert_eq!((&b["case"]["class"], &b["reduction"]["steps_after"]), (&json!("valid"), &json!(2)), "{b:#}");
    // The declared difference went with its step, and only the regression is left.
    let b = bundle_of("later-regression", "C");
    assert_eq!((&b["case"]["differs"], &b["reduction"]["steps_after"]), (&Value::Null, &json!(2)), "{b:#}");
    // A refusal needs neither the other contracts nor the scenario, and does not say where the suite was.
    let b = bundle("refused-by-the-compiler");
    let names = |v: &Value| v.as_object().unwrap().keys().cloned().collect::<Vec<_>>();
    assert_eq!(names(&b["case"]["components"]), ["P"], "{b:#}");
    assert_eq!(b["case"]["steps"], json!([{ "deploy": "P", "from": "a" }]));
    assert_eq!(names(&b["files"]), ["ReferencePool.sol", "real-pool.txt", "refused-pool.CONTRACT"]);
    assert!(!b["failure"]["message"].as_str().unwrap().contains('/'), "{b:#}");
    // The reduction drops the four lines about account b and everything after the swap.
    let b = bundle("broken-reference");
    assert_eq!((&b["reduction"]["steps_before"], &b["reduction"]["steps_after"]), (&json!(45), &json!(7)), "{b:#}");
    let scenario = b["files"]["scenario"].as_str().unwrap();
    assert!(scenario.lines().last().unwrap().starts_with("swap-x-for-y P "), "{scenario}");
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_created_contract_is_found_at_the_address_of_its_own_code() {
    let mut t = Tiny::new();
    let source = |salt: &str, extra: &str| {
        format!(
            "pragma solidity 0.8.30;
contract Kid {{
    uint256 immutable kept;
    address public maker;
    event Born(address kid);
    constructor(uint256 x) payable {{ kept = x; maker = msg.sender; emit Born(address(this)); }}
    function get() external view returns (uint256) {{ return kept; }}
    {extra}
}}
contract C {{
    Kid public last;
    function make(uint256 x) external payable returns (Kid) {{
        last = new Kid{{salt: bytes32(uint256({salt})), value: msg.value}}(x);
        return last;
    }}
}}
"
        )
    };
    t.write("cases/tiny/makes.sol", &source("7", ""));
    // Another function gives the child another code, and so another address.
    t.write("cases/tiny/stands.sol", &source("7", "function more() external pure returns (uint256) { return 1; }"));
    t.write("cases/tiny/salts.sol", &source("8", ""));
    let sol = |file: &str, name: &str| json!({ "source": file, "contract": name });
    let kid = json!({ "returns": { "types": "(uint256)", "values": ["42"] }, "code": { "Kid": true } });
    let made = json!({
        "returns": { "types": "(address)", "values": ["@Kid"] },
        "logs": [{ "emitter": "Kid", "event": "Born(address)", "args": ["@Kid"] }],
        "storage": { "C": { "0x00": "@Kid" }, "Kid": { "0x00": "@C" } },
        "balances": { "Kid": "3" }, "code": { "Kid": true },
    });
    let case = |stands: &str| {
        json!({
            "schema": "barchan.compat-case/1", "id": "tiny/answer", "title": "make creates a child",
            "capability": "tiny.answer", "class": "valid", "mandatory": false, "derivation": "EIP-1014.",
            "components": { "C": { "reference": sol("makes.sol", "C"), "barchan": { "stand_in": sol(stands, "C") } } },
            "created": { "Kid": {
                "by": "C", "salt": "0x07", "types": "(uint256)", "args": ["42"],
                "reference": sol("makes.sol", "Kid"), "barchan": { "stand_in": sol(stands, "Kid") },
            } },
            "steps": [
                { "deploy": "C", "expect": { "code": { "Kid": false } } },
                { "call": "C", "signature": "make(uint256)", "args": ["42"], "value": "3", "expect": made },
                { "view": "Kid", "signature": "get()", "expect": kid },
            ],
        })
    };
    t.write("cases/tiny/answer.json", &case("stands.sol").to_string());
    let s = t.run(|c| c.gate = Gate::Declared);
    assert_eq!((count(&s, "matched"), &s.problems), (2, &vec![]), "{}", s.text);
    let raw = fs::read_dir(t.out().join("observations")).unwrap().next().unwrap().unwrap().path();
    let raw: Value = serde_json::from_slice(&fs::read(raw).unwrap()).unwrap();
    let at = |side: &str| raw[side]["created"][0]["address"].as_str().unwrap().to_owned();
    assert_ne!(at("reference"), at("substituted"), "{raw:#}");

    // A creation with another salt is not at the predicted address, whatever the creator returns.
    t.write("cases/tiny/answer.json", &case("salts.sol").to_string());
    let s = t.run(|c| c.gate = Gate::Declared);
    assert_eq!(count(&s, "failed"), 2, "{}", s.text);
    let run = &s.report["cases"][0]["runs"][0];
    assert_eq!(run["failure"]["class"], "compiler-disagreement", "{run:#}");
    let differs = run["differences"].as_array().unwrap();
    let code = differs.iter().find(|d| d["observable"] == "code").unwrap();
    assert_eq!((&code["expected"], &code["observed"]), (&json!("its own"), &json!("none")));
    let replays = fs::read_dir(t.out().join("replays")).unwrap().map(|e| e.unwrap().path());
    for file in replays {
        assert_eq!(replay(&file).unwrap().result["reproduced"], true);
    }
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_contract_keeps_its_state_when_it_becomes_another() {
    let mut t = Tiny::new();
    let old = |body: &str| {
        format!(
            "pragma solidity 0.8.30;\ncontract Old {{ uint256 n; function set(uint256 x) external {{ n = x; }} {body} }}\n"
        )
    };
    t.write("cases/tiny/old.sol", &old(""));
    t.write(
        "cases/tiny/new.sol",
        "pragma solidity 0.8.30;\ncontract New { uint256 n; function add() external returns (uint256) { return ++n; } }\n",
    );
    t.write(
        "cases/tiny/new.barchan",
        "contract New { storage n: uint256; fn add() external -> uint256 { n += 1; return n; } }\n",
    );
    let sol = |file: &str, name: &str| json!({ "source": file, "contract": name });
    let case = |other: Value, step: Value| {
        json!({
            "schema": "barchan.compat-case/1", "id": "tiny/answer", "title": "New goes on from the state of Old",
            "capability": "tiny.answer", "class": "valid", "mandatory": false, "derivation": "41 + 1 = 42.",
            "components": {
                "Old": { "reference": sol("old.sol", "Old"), "barchan": { "reference": true } },
                "New": { "reference": sol("new.sol", "New"), "barchan": other },
            },
            "steps": [
                { "deploy": "Old" }, { "deploy": "New" },
                { "call": "Old", "signature": "set(uint256)", "args": ["41"] },
                step,
            ],
        })
    };
    let expect = json!({
        "returns": { "types": "(uint256)", "values": ["42"] }, "storage": { "Old": { "0x00": "0x2a" }, "New": {} },
    });
    let step = json!({ "call": "Old", "becomes": "New", "signature": "add()", "expect": expect });
    let program = json!({ "program": "new.barchan" });
    t.write("cases/tiny/answer.json", &case(program.clone(), step.clone()).to_string());
    let s = t.run(|c| c.gate = Gate::Declared);
    assert_eq!((count(&s, "matched"), &s.problems), (2, &vec![]), "{}", s.text);

    // The code that the contract takes is that of its own side: this one adds two.
    t.write(
        "cases/tiny/new.barchan",
        "contract New { storage n: uint256; fn add() external -> uint256 { n += 2; return n; } }\n",
    );
    let s = t.run(|c| c.gate = Gate::Declared);
    assert_eq!(count(&s, "failed"), 2, "{}", s.text);

    // Without the switch, Old has no such function.
    let mut stays = step;
    stays.as_object_mut().unwrap().remove("becomes");
    t.write("cases/tiny/answer.json", &case(program.clone(), stays).to_string());
    assert_eq!(count(&t.run(|c| c.gate = Gate::Declared), "failed"), 2);

    let gone = json!({ "call": "Old", "becomes": "Gone", "signature": "add()" });
    t.write("cases/tiny/answer.json", &case(program, gone).to_string());
    let s = t.run(|c| c.gate = Gate::Declared);
    blocked(&s, "`becomes`: no component `Gone`");
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn an_absent_child_counts_only_if_something_tried_to_create_it() {
    let mut t = Tiny::new();
    let source = "pragma solidity 0.8.30;
contract Kid { constructor(uint256 x) payable { require(x != 0); } }
contract C {
    function make(uint256 x) external { new Kid(1); try new Kid(x) {} catch {} }
    function salted(uint256 x) external { try new Kid{salt: bytes32(uint256(7))}(x) {} catch {} }
    function poor() external { try new Kid{value: 1}(1) {} catch {} }
    function undone() external { new Kid(1); new Kid(1); revert(); }
    function both() external { try this.undone() {} catch {} new Kid(1); }
}
";
    t.write("cases/tiny/makes.sol", source);
    let kid = |at: Value| {
        let mut kid = json!({
            "by": "C", "reference": { "source": "makes.sol", "contract": "Kid" },
            "barchan": { "stand_in": { "source": "makes.sol", "contract": "Kid" } },
        });
        kid.as_object_mut().unwrap().extend(at.as_object().unwrap().clone());
        kid
    };
    let nonce = |n: u64| kid(json!({ "nonce": n }));
    let salted = |salt: &str, arg: &str| kid(json!({ "salt": salt, "types": "(uint256)", "args": [arg] }));
    let (make, salt) = (("make(uint256)", json!(["0"])), ("salted(uint256)", json!(["0"])));
    let (poor, both) = (("poor()", json!([])), ("both()", json!([])));
    for (name, (signature, args), kid, tried) in [
        // The first child takes nonce 1 and the one that fails nonce 2.
        ("nonce", &make, nonce(2), true),
        ("later-nonce", &make, nonce(3), false),
        // The argument and the salt are both part of the address.
        ("salt", &salt, salted("0x07", "0"), true),
        ("other-argument", &salt, salted("0x07", "5"), false),
        ("other-salt", &salt, salted("0x08", "0"), false),
        // Without the wei for it the constructor never runs.
        ("poor", &poor, nonce(1), true),
        // A revert returns the nonces 1 and 2, and what it undid was still tried.
        ("undone", &both, nonce(2), true),
        ("never", &both, nonce(3), false),
    ] {
        let case = t.edited(|c| {
            (c["id"], c["mandatory"]) = (format!("tiny/{name}").into(), false.into());
            let own = json!({ "source": "makes.sol", "contract": "C" });
            c["components"]["C"] = json!({ "reference": own, "barchan": { "stand_in": own } });
            c["created"] = json!({ "Kid": kid });
            c["steps"] = json!([
                { "deploy": "C" },
                { "call": "C", "signature": signature, "args": args, "expect": { "code": { "Kid": false } } },
            ]);
        });
        t.write(&format!("cases/tiny/{name}.json"), &case);
        let s = t.run(|c| (c.gate, c.cases) = (Gate::Selection, vec![format!("tiny/{name}")]));
        let cases = s.report["cases"].as_array().unwrap();
        for run in cases.iter().find(|c| c["id"] == format!("tiny/{name}")).unwrap()["runs"].as_array().unwrap() {
            if tried {
                assert_eq!(run["outcome"], "matched", "{name}: {run:#}");
                continue;
            }
            let f = &run["failure"];
            assert_eq!(
                (&f["class"], &f["observable"]),
                (&json!("shared-mismatch"), &json!("creations")),
                "{name}: {f:#}"
            );
            assert_eq!((&f["step"], &run["differences"][0]["detail"]), (&json!(2), &json!("Kid")), "{name}: {run:#}");
        }
    }
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_halt_inside_a_call_passes_only_by_design() {
    let mut t = Tiny::new();
    let source = "pragma solidity 0.8.30;
contract Halts { function f() external pure { assembly { invalid() } } }
contract Reverts { function f() external pure { revert(); } }
contract C { function low(address a) external returns (bool ok) { (ok,) = a.call(hex\"26121ff0\"); } }
";
    t.write("cases/tiny/halts.sol", source);
    let sol = |name: &str| json!({ "source": "halts.sol", "contract": name });
    let mut outcome = |reference: &str, barchan: &str, halts: Option<Value>, pinned: Option<Value>| {
        let returns = json!({ "types": "(bool)", "values": [false] });
        let mut call =
            json!({ "call": "C", "signature": "low(address)", "args": ["@H"], "expect": { "returns": returns } });
        if let Some(halts) = halts {
            call["expect"]["halts"] = halts;
        }
        let mut case = json!({
            "schema": "barchan.compat-case/1", "id": "tiny/answer", "title": "low returns false",
            "capability": "tiny.answer", "class": "valid", "derivation": "f fails.",
            "components": {
                "C": { "reference": sol("C"), "barchan": { "reference": true } },
                "H": { "reference": sol(reference), "barchan": { "stand_in": sol(barchan) } },
            },
            "steps": [{ "deploy": "C" }, { "deploy": "H" }, call],
        });
        if let Some(v) = pinned {
            let at = json!([{ "step": 2, "observable": "halts", "observed": v }]);
            case["differs"] = json!({ "status": "deliberately-different", "reason": "It must.", "at": at });
        }
        t.write("cases/tiny/answer.json", &case.to_string());
        let s = t.run(|c| c.profiles = vec![Profile::Default]);
        let run = &s.report["cases"][0]["runs"][0];
        let class = run["failure"]["class"].as_str();
        class.unwrap_or_else(|| run["outcome"].as_str().unwrap()).to_owned()
    };
    let (none, h) = (|| Some(json!([])), || Some(json!(["H"])));
    for (reference, barchan, stated, pinned, want) in [
        ("Halts", "Halts", None, None, "matched"),
        ("Halts", "Halts", h(), None, "matched"),
        ("Halts", "Halts", none(), None, "shared-mismatch"),
        ("Reverts", "Reverts", h(), None, "shared-mismatch"),
        ("Reverts", "Halts", None, None, "compiler-disagreement"),
        ("Reverts", "Halts", None, h(), "deliberately-different"),
        ("Halts", "Reverts", None, None, "broken-reference"),
        ("Halts", "Reverts", h(), None, "compiler-disagreement"),
        ("Halts", "Reverts", h(), none(), "deliberately-different"),
        ("Reverts", "Reverts", None, h(), "stale-declaration"),
    ] {
        let case = format!("{reference} {barchan} {stated:?} {pinned:?}");
        assert_eq!(outcome(reference, barchan, stated, pinned), want, "{case}");
    }
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn an_effect_that_only_one_side_has_is_a_difference() {
    let mut t = Tiny::new();
    let source = "pragma solidity 0.8.30;
contract Child { }
contract Hollow { constructor() { assembly { return(0, 0) } } }
contract Quiet { uint n; receive() external payable { } function f() external view returns (uint) { return 7; } }
contract Writes { uint n; receive() external payable { } function f() external returns (uint) { n++; return 7; } }
contract Rewrites { uint n; receive() external payable { } function f() external returns (uint) { n = n; return 7; } }
contract Logs { event E(); receive() external payable { } function f() external returns (uint) { emit E(); return 7; } }
contract Creates { receive() external payable { } function f() external returns (uint) { new Child(); return 7; } }
contract Pays { constructor() payable { } receive() external payable { }
  function f() external returns (uint) { payable(address(0x99)).transfer(1); return 7; } }
contract One { address a; function f() external returns (uint) { a = address(new Child()); return 7; } }
contract Two { address a; function f() external returns (uint) { a = address(new Child()); new Child(); return 7; } }
contract Empty { address a; function f() external returns (uint) { a = address(new Hollow()); return 7; } }
contract Mortal { function end() external { selfdestruct(payable(address(0x99))); } }
contract Keeps { address a; function f() external returns (uint) { a = address(new Mortal()); return 7; } }
contract Ends { address a; function f() external returns (uint) { Mortal m = new Mortal(); a = address(m); m.end(); return 7; } }
contract Fails { constructor(Mortal m) { m.end(); revert(); } }
contract Tries { address a; function f() external returns (uint) {
  Mortal m = new Mortal(); a = address(m); try new Fails(m) { } catch { } return 7; } }
contract Lives { constructor() { new Mortal(); } }
contract Dies { constructor() {
  (bool ok,) = address(new Mortal()).delegatecall(abi.encodeCall(Mortal.end, ())); require(ok); } }
";
    t.write("cases/tiny/effects.sol", source);
    let sol = |name: &str| json!({ "source": "effects.sol", "contract": name });
    let mut outcome = |reference: &str, barchan: &str, steps: &Value, differs: Option<Value>| {
        t.steps(
            "answer",
            json!({ "reference": sol(reference), "barchan": { "stand_in": sol(barchan) } }),
            steps.clone(),
        );
        if let Some(at) = differs {
            let differs = json!({ "status": "deliberately-different", "reason": "It must.", "at": at });
            t.write("cases/tiny/answer.json", &t.edited(|case| case["differs"] = differs));
        }
        let s = t.run(|c| c.profiles = vec![Profile::Default]);
        let run = s.report["cases"][0]["runs"][0].clone();
        if let Some(file) = run["files"]["replays"].as_str() {
            replay(&t.out().join(file)).unwrap();
        }
        let first = run["failure"].as_object().map(|f| format!("{} {}", f["class"], f["observable"]).replace('"', ""));
        first.unwrap_or_else(|| run["outcome"].as_str().unwrap().to_owned())
    };
    let seven = json!({ "types": "(uint256)", "values": ["7"] });
    let step = |kind: &str, expect: Value| {
        let mut step = json!({ "signature": "f()", "expect": expect });
        step[kind] = "C".into();
        // Pays needs a wei to pay with.
        json!([{ "deploy": "C" }, { "call": "C", "calldata": "0x", "value": "1" }, step])
    };
    let view = step("view", json!({ "returns": seven }));
    let logless = step("view", json!({ "returns": seven, "logs": [] }));
    let logged = step("view", json!({ "returns": seven, "logs": [{ "emitter": "C", "event": "E()" }] }));
    let entry = json!({ "of": "C", "signature": "f()", "returns": seven });
    let after = json!([{ "deploy": "C", "expect": { "views": [entry] } }]);
    let made = json!([{ "deploy": "C" }, { "call": "C", "signature": "f()" }]);
    let seen = json!([{ "deploy": "C" }, { "view": "C", "signature": "f()", "expect": { "returns": seven } }]);
    let differ = |observable: &str| format!("compiler-disagreement {observable}");
    for (reference, barchan, steps, want) in [
        ("Quiet", "Quiet", &view, "matched".to_owned()),
        ("Quiet", "Writes", &view, differ("storage")),
        ("Quiet", "Logs", &view, differ("logs")),
        ("Quiet", "Creates", &view, differ("creations")),
        ("Quiet", "Pays", &view, differ("balances")),
        ("Quiet", "Logs", &logless, differ("logs")),
        ("Quiet", "Logs", &logged, "broken-reference logs".to_owned()),
        // Two functions that both change the state agree, and a stated log must be there.
        ("Writes", "Writes", &view, "matched".to_owned()),
        ("Creates", "Creates", &view, "matched".to_owned()),
        ("Logs", "Logs", &logged, "matched".to_owned()),
        ("Logs", "Logs", &logless, "shared-mismatch logs".to_owned()),
        ("Quiet", "Quiet", &after, "matched".to_owned()),
        ("Quiet", "Writes", &after, differ("halts")),
        ("Quiet", "Rewrites", &after, differ("halts")),
        ("Quiet", "Logs", &after, differ("halts")),
        ("Quiet", "Creates", &after, differ("halts")),
        ("Writes", "Writes", &after, "matched".to_owned()),
        ("Writes", "Quiet", &after, "broken-reference halts".to_owned()),
        ("One", "One", &made, "matched".to_owned()),
        ("One", "Two", &made, differ("creations")),
        ("One", "Empty", &made, differ("creations")),
        // A child that destroys itself in the step that creates it leaves no code, unless a revert undoes that.
        ("Keeps", "Ends", &made, differ("creations")),
        ("Keeps", "Ends", &seen, differ("creations")),
        ("Ends", "Ends", &made, "matched".to_owned()),
        ("Ends", "Empty", &made, "matched".to_owned()),
        ("Quiet", "Hollow", &json!([{ "deploy": "C" }]), differ("output")),
        ("Lives", "Dies", &json!([{ "deploy": "C" }]), differ("output")),
    ] {
        assert_eq!(outcome(reference, barchan, steps, None), want, "{reference} {barchan} {steps}");
    }
    // The undone destruction takes the second creation with it.
    assert_eq!(outcome("Keeps", "Tries", &made, None), "matched");
    let pin = |observed: Value| Some(json!([{ "step": 1, "observable": "creations", "observed": observed }]));
    let hollow = json!([{ "by": "C", "empty": true }]);
    assert_eq!(outcome("One", "Empty", &made, pin(hollow.clone())), "deliberately-different");
    assert_eq!(outcome("One", "Two", &made, pin(hollow)), differ("creations"));
    assert_eq!(outcome("One", "One", &made, pin(json!([{ "by": "C" }]))), "stale-declaration null");
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn an_accepted_program_writes_only_what_its_case_states() {
    let mut t = Tiny::new();
    // An address literal needs no checksum in Barchan, and solc refuses this one.
    let literal = "0xd8da6bf26964af9d7eed9e03e53415d37aa96045";
    let source = format!("pragma solidity 0.8.30;\ncontract C {{ address a = {literal}; }}\n");
    t.write("cases/tiny/accepted.sol", &source);
    let program = format!(
        "contract C {{ storage a: address; storage n: uint256;
    constructor() {{ a = {literal}; }}
    fn f() external -> uint256 {{ n = 7; return 7; }} }}\n"
    );
    t.write("cases/tiny/accepted.barchan", &program);
    let slot = |n: u8, word: &str| json!({ "C": { format!("0x{n:02x}"): word } });
    let (owner, seven) = (slot(0, literal), slot(1, "0x07"));
    let mut outcome = |kind: &str, deployed: Option<&Value>, called: Option<&Value>| {
        let mut deploy = json!({ "deploy": "C" });
        let mut call =
            json!({ "signature": "f()", "expect": { "returns": { "types": "(uint256)", "values": ["7"] } } });
        call[kind] = "C".into();
        if let Some(words) = deployed {
            deploy["expect"] = json!({ "storage": words });
        }
        if let Some(words) = called {
            call["expect"]["storage"] = words.clone();
        }
        let component = json!({ "reference": { "source": "accepted.sol", "contract": "C" }, "barchan": { "program": "accepted.barchan" } });
        t.steps("answer", component, json!([deploy, call]));
        let case = t.edited(|case| {
            case["class"] = "compile-rejection".into();
            case["rejects"] = json!({ "reference": "9429" });
            case["differs"] = json!({ "status": "deliberately-different", "reason": "It must.", "accepts": true });
        });
        t.write("cases/tiny/answer.json", &case);
        let s = t.run(|c| c.profiles = vec![Profile::Default]);
        let run = s.report["cases"][0]["runs"][0].clone();
        if let Some(file) = run["files"]["replays"].as_str() {
            replay(&t.out().join(file)).unwrap();
        }
        let first = run["failure"].as_object().map(|f| format!("{} {} {}", f["class"], f["step"], f["observable"]));
        first.unwrap_or_else(|| run["outcome"].to_string()).replace('"', "")
    };
    assert_eq!(outcome("call", Some(&owner), Some(&seven)), "deliberately-different");
    assert_eq!(outcome("call", None, Some(&seven)), "compiler-disagreement 0 storage");
    assert_eq!(outcome("call", Some(&owner), None), "compiler-disagreement 1 storage");
    assert_eq!(outcome("view", Some(&owner), None), "compiler-disagreement 1 storage");
}

/// Writes a case whose Barchan side answers 41 instead of 42, and returns its replay.
fn wrong_answer(t: &mut Tiny) -> Value {
    t.write(
        "cases/tiny/wrong.sol",
        "pragma solidity 0.8.30;\ncontract C { function f() external pure returns (uint256) { return 41; } }\n",
    );
    t.case("answer", json!({ "stand_in": { "source": "wrong.sol", "contract": "C" } }));
    t.run(|c| c.profiles = vec![Profile::Default]);
    t.replay()
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_replay_reproduces_only_the_recorded_failure() {
    let mut t = Tiny::new();
    let bundle = wrong_answer(&mut t);
    assert!(t.rerun(&bundle).unwrap().executed);
    for (field, value) in [
        ("class", json!("shared-mismatch")),
        ("step", json!(0)),
        ("observable", json!("logs")),
        ("message", json!("another")),
        ("action", json!("deploy C")),
        ("detail", json!("another")),
        ("against", json!("pin")),
        ("expected", json!("0x")),
        ("observed", json!("0x")),
    ] {
        let mut other = bundle.clone();
        other["failure"][field] = value;
        let e = t.rerun(&other).err().unwrap_or_else(|| panic!("{field} is not compared")).to_string();
        assert!(e.contains(&format!("it failed differently: {field}: recorded")), "{field}: {e}");
    }
    // A compiler that now makes other code cannot show the recorded failure, so the replay says what to do instead.
    let mut other = bundle.clone();
    other["code"]["C"] = "00".into();
    let e = t.rerun(&other).err().unwrap().to_string();
    assert!(e.contains("`C` compiles to other code than recorded"), "{e}");
    assert!(e.contains("it still fails in the same way") && e.contains("run the case `tiny/answer` again"), "{e}");

    // A refused program has no code, so only its source shows that it is the recorded one.
    t.write("cases/tiny/refused.barchan", "contract C { fn f() external pure -> uint256 { return gone; } }\n");
    t.case("answer", json!({ "program": "refused.barchan" }));
    t.run(|c| c.profiles = vec![Profile::Default]);
    let bundle = t.replay();
    t.rerun(&bundle).unwrap();
    let name = "program-C/refused.barchan";
    let text = bundle["files"][name].as_str().unwrap().to_owned();
    let mut other = bundle.clone();
    other["files"][name] = format!("{text}// Edited.\n").into();
    let e = format!("{:#}", t.rerun(&other).err().unwrap());
    assert!(e.contains(&format!("`{name}` is not the file that was recorded")), "{e}");
    // If the compiler accepts the program one day, the one deployment that is left shows nothing.
    let fixed = text.replace("gone", "42");
    other["files"][name] = fixed.clone().into();
    other["digests"][name] = barchan::artifacts::sha256_hex(fixed.as_bytes()).into();
    let e = t.rerun(&other).err().unwrap().to_string();
    assert!(e.contains("the refusal is gone") && e.contains("Run the case `tiny/answer` again"), "{e}");
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_replay_reads_only_its_own_files() {
    let mut t = Tiny::new();
    let bundle = wrong_answer(&mut t);
    let outside = t.tmp.path().join("suite/cases/tiny/wrong.sol");
    let refused = |edit: &dyn Fn(&mut Value)| {
        let mut other = bundle.clone();
        edit(&mut other);
        format!("{:#}", t.rerun(&other).err().expect("the replay reads a file outside it"))
    };
    let e = refused(&|b| b["case"]["components"]["C"]["barchan"]["stand_in"]["source"] = outside.to_str().into());
    assert!(e.contains("wrong.sol` is not in the replay"), "{e}");
    let e = refused(&|b| b["case"]["components"]["C"]["reference"]["source"] = "../answer.sol".into());
    assert!(e.contains("`../answer.sol` is not in the replay"), "{e}");
    let e = refused(&|b| b["missing"] = json!([outside]));
    assert!(e.contains("unsafe file name"), "{e}");
    let e = refused(&|b| {
        let text = "import { x } from \"../../secret.barchan\";\ncontract C { }\n";
        b["files"]["c.barchan"] = text.into();
        b["digests"]["c.barchan"] = barchan::artifacts::sha256_hex(text.as_bytes()).into();
        b["case"]["components"]["C"]["barchan"] = json!({ "program": "c.barchan" });
    });
    assert!(e.contains("an import of `c.barchan`: `../../secret.barchan` is not in the replay"), "{e}");

    // A source that is missing from the suite is missing from the replay too.
    t.write("cases/tiny/lost.barchan", "import { x } from \"../gone.barchan\";\ncontract C { }\n");
    t.case("answer", json!({ "program": "lost.barchan" }));
    t.run(|c| c.profiles = vec![Profile::Default]);
    let bundle = t.replay();
    assert_eq!(bundle["missing"], json!(["program-C/gone.barchan"]));
    t.rerun(&bundle).unwrap();
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_suite_shows_only_what_it_ran() {
    let mut t = Tiny::new();
    assert!(t.run(|_| ()).executed);
    // An output check compiles and runs nothing.
    let case = t.edited(|case| {
        case["class"] = "tool-output".into();
        case.as_object_mut().unwrap().remove("steps");
        case["outputs"] = json!([{ "of": "C", "pointer": "/abi/0/name", "equals": "f" }]);
    });
    t.write("cases/tiny/answer.json", &case);
    let s = t.run(|c| c.gate = Gate::Declared);
    assert_eq!((s.problems.as_slice(), s.executed), ([].as_slice(), false), "{}", s.text);

    // A suite without a case shows nothing at all.
    fs::remove_file(t.tmp.path().join("suite/cases/tiny/answer.json")).unwrap();
    t.write(
        "inventory/tiny.json",
        r#"{ "schema": "barchan.compat-inventory/1", "area": "tiny", "sections": [], "capabilities": [] }"#,
    );
    for gate in Gate::ALL {
        blocked(&t.run(|c| c.gate = gate), "has no case that can run");
    }

    // Only a case that names an example needs `rattle/examples` above the suite.
    t.case("answer", json!({ "example": "token", "mir": "token.txt" }));
    let s = t.run(|c| c.gate = Gate::Declared);
    assert!(s.text.contains("rattle/examples/token/CONTRACT"), "{}", s.text);
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn parity_needs_a_complete_and_frozen_suite_without_gaps() {
    let mut t = Tiny::new();
    blocked(&t.run(|_| ()), "no FREEZE exists");
    let s = t.run(|c| c.freeze = true);
    assert_eq!(s.problems, [] as [&str; 0]);
    assert_eq!(s.report["totals"]["outcomes_by_verdict"]["matched"], 2);

    // A match by a Solidity contract in the Barchan role shows nothing about Barchan.
    t.case("other", json!({ "stand_in": { "source": "answer.sol", "contract": "C" } }));
    let s = t.run(|c| c.freeze = true);
    assert_eq!(count(&s, "matched"), 4);
    assert_eq!(s.problems, ["mandatory tiny/other has a Solidity stand-in for Barchan's `C`"]);

    // A directory that holds an earlier report is refused.
    let mut again = config(t.tmp.path().join("suite"), t.tmp.path().join("out1"), Gate::Parity);
    assert!(compat::run(&again).err().unwrap().to_string().contains("is not empty"));
    again.out = t.tmp.path().join("unknown");
    again.cases = vec!["tiny/none".to_owned()];
    assert!(format!("{:#}", compat::run(&again).err().unwrap()).contains("no case `tiny/none`"));

    // A filter leaves a mandatory run out.
    blocked(&t.run(|c| c.profiles = vec![Profile::Default]), "mandatory tiny/answer [optimized, C] is skipped");

    // A case that need not match could still have failed.
    t.optional("other");
    t.run(|c| c.freeze = true);
    blocked(&t.run(|c| c.cases = vec!["tiny/answer".to_owned()]), "tiny/other [default, C] is skipped");
    fs::remove_file(t.tmp.path().join("suite/cases/tiny/other.json")).unwrap();

    // A gap in a mandatory case is not a pass, though it is what the suite declares.
    let gap = json!({ "status": "missing", "reason": "Not yet." });
    t.answers("gap", json!({ "reference": { "source": "answer.sol", "contract": "C" }, "gap": gap }));
    blocked(&t.run(|c| c.freeze = true), "mandatory tiny/gap [default, reference only] is missing");
    assert_eq!(t.run(|c| c.gate = Gate::Declared).problems, [] as [&str; 0]);

    // Every run names each file that changed in the report, but a problem names only a few.
    for i in 0..30 {
        t.write(&format!("cases/tiny/new{i:02}.txt"), "");
    }
    let s = t.run(|_| ());
    blocked(&s, "added cases/tiny/new09.txt; and 20 more, all 30 in `suite.changes`");
    assert_eq!(s.report["suite"]["changes"].as_array().unwrap().len(), 30);
    for i in 0..30 {
        fs::remove_file(t.tmp.path().join(format!("suite/cases/tiny/new{i:02}.txt"))).unwrap();
    }

    // Running a generator of the suite adds nothing to it.
    fs::remove_file(t.tmp.path().join("suite/cases/tiny/gap.json")).unwrap();
    t.run(|c| c.freeze = true);
    t.write("review/__pycache__/programs.cpython-313.pyc", "");
    assert_eq!(t.run(|_| ()).problems, [] as [&str; 0]);
    // A cache where cases are read hides nothing.
    t.write("cases/__pycache__/x.txt", "");
    blocked(&t.run(|_| ()), "added cases/__pycache__/x.txt");
    fs::remove_dir_all(t.tmp.path().join("suite/cases/__pycache__")).unwrap();

    // Anything that changes after the freeze is named, even if every case still passes.
    let gap = json!({ "status": "missing", "reason": "Not yet." });
    t.answers("gap", json!({ "reference": { "source": "answer.sol", "contract": "C" }, "gap": gap }));
    t.run(|c| c.freeze = true);
    fs::remove_file(t.tmp.path().join("suite/cases/tiny/gap.json")).unwrap();
    t.write("cases/tiny/extra.txt", "");
    let s = t.run(|_| ());
    blocked(&s, "added cases/tiny/extra.txt; removed cases/tiny/gap.json");

    // A capability without a case is a hole in the suite.
    let inventory = json!({
        "schema": "barchan.compat-inventory/1", "area": "tiny",
        "sections": [{ "docs": "none", "capabilities": ["tiny.answer", "tiny.other"] }],
        "capabilities": [{ "id": "tiny.answer", "title": "An answer", "owner": "BASE" },
            { "id": "tiny.other", "title": "Another", "owner": "BASE" }],
    });
    t.write("inventory/tiny.json", &inventory.to_string());
    blocked(&t.run(|c| c.gate = Gate::Declared), "capability `tiny.other` has no case");
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_missing_tool_input_is_a_tool_failure() {
    let mut t = Tiny::new();
    t.case("answer", json!({ "contract": "absent.CONTRACT", "mir": "absent.txt" }));
    let s = t.run(|c| c.gate = Gate::Declared);
    assert_eq!(s.report["totals"]["outcomes_by_verdict"]["tool-failure"], 2, "{}", s.text);
    assert!(!s.problems.is_empty());
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_program_matches_and_freezes_its_imports() {
    let mut t = Tiny::new();
    let program = |import: &str| {
        format!(
            "import {{ answer }} from \"{import}\";\ncontract C {{ fn f() external pure -> uint256 {{ return answer(); }} }}\n"
        )
    };
    t.write("cases/tiny/answer.barchan", &program("../shared/answer.barchan"));
    // One import lies outside the suite, so only the program leads the freeze to it.
    t.write(
        "cases/shared/answer.barchan",
        "import { half } from \"../../../lib/half.barchan\";\nfn answer() pure -> uint256 { return half() * 2; }\n",
    );
    t.write("../lib/half.barchan", "fn half() pure -> uint256 { return 21; }\n");
    t.case("answer", json!({ "program": "answer.barchan" }));
    let s = t.run(|c| c.freeze = true);
    assert_eq!((s.problems.as_slice(), count(&s, "matched")), ([].as_slice(), 2), "{}", s.text);
    let frozen = fs::read_to_string(t.tmp.path().join("suite/FREEZE")).unwrap();
    for file in ["cases/tiny/answer.barchan", "cases/shared/answer.barchan", "../lib/half.barchan"] {
        assert!(frozen.lines().any(|l| l.ends_with(&format!("  {file}"))), "{file}: {frozen}");
    }

    // A wrong import fails, names the changed file and says which command replays the failure.
    t.write("../lib/half.barchan", "fn half() pure -> uint256 { return 20; }\n");
    let s = t.run(|c| c.profiles = vec![Profile::Default]);
    blocked(&s, "changed ../lib/half.barchan");
    assert_eq!(count(&s, "failed"), 1, "{}", s.text);
    let text = fs::read_to_string(t.out().join("report.md")).unwrap();
    let command = text.lines().find_map(|l| l.strip_prefix("- Replay: `barchan compat-replay ")).unwrap();
    let copy = t.tmp.path().join("replay.json");
    fs::copy(command.trim_end_matches('`'), &copy).unwrap();
    // The replay needs nothing of the suite.
    fs::remove_dir_all(t.tmp.path().join("suite")).unwrap();
    fs::remove_dir_all(t.tmp.path().join("lib")).unwrap();
    assert_eq!(replay(&copy).unwrap().result["reproduced"], true);
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_storage_layout_of_its_own_must_be_declared() {
    let mut t = Tiny::new();
    t.write(
        "cases/tiny/pair.sol",
        "// SPDX-License-Identifier: Apache-2.0\npragma solidity 0.8.30;\ncontract Pair { uint128 a; uint128 b; function set() external { a = 1; b = 2; } function sum() external view returns (uint256) { return uint256(a) + b; } }\n",
    );
    t.write(
        "cases/tiny/pair.barchan",
        "contract Pair layout whole { storage a: uint128; storage b: uint128; fn set() external { a = 1; b = 2; } fn sum() external view -> uint256 { return uint256(a) + b; } }\n",
    );
    let mut component = json!({
        "reference": { "source": "pair.sol", "contract": "Pair" }, "barchan": { "program": "pair.barchan" },
    });
    let sum = json!({ "view": "C", "signature": "sum()", "expect": { "returns": { "types": "(uint256)", "values": ["3"] } } });
    let steps = json!([{ "deploy": "C" }, { "call": "C", "signature": "set()" }, sum]);
    t.steps("pair", component.clone(), steps.clone());
    let s = t.run(|c| c.gate = Gate::Declared);
    assert_eq!((count(&s, "failed"), count(&s, "matched")), (2, 2), "{}", s.text);

    // By the rules of a program, a is slot 0 and b is slot 1.
    let words = json!({ "C": { "0x00": "0x01", "0x01": "0x02" } });
    let at = json!([{ "step": 1, "observable": "storage", "observed": words }]);
    component["layout"] = json!({ "reason": "Each field has a slot of its own.", "at": at });
    t.steps("pair", component, steps);
    let s = t.run(|c| c.gate = Gate::Declared);
    assert_eq!((s.problems.as_slice(), count(&s, "matched")), ([].as_slice(), 4), "{}", s.text);
    let pair = s.report["cases"].as_array().unwrap().iter().find(|c| c["id"] == "tiny/pair").unwrap();
    assert_eq!(pair["layouts"], json!({ "C": "Each field has a slot of its own." }));
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn one_case_that_breaks_the_runner_is_a_tool_failure() {
    let mut t = Tiny::new();
    // The name of its observations is longer than a file name can be.
    t.case(&"n".repeat(245), json!({ "stand_in": { "source": "answer.sol", "contract": "C" } }));
    let s = t.run(|c| c.gate = Gate::Declared);
    assert_eq!((count(&s, "tool-failure"), count(&s, "matched")), (2, 2), "{}", s.text);
    assert_eq!(s.report["totals"]["outcomes"], 4);
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_reduction_does_not_turn_to_another_failure() {
    let mut t = Tiny::new();
    // Each contract has one bug after `arm` and another one without it.
    let source = "pragma solidity 0.8.30;
contract Right { uint x; function arm() external { x = 1; } function f() external returns (uint) { return 7; } }
contract Endless { uint x; function arm() external { x = 1; }
  function f() external returns (uint) { while (x == 1) {} revert(); } }
contract Stores { uint x; uint y; uint z; function arm() external { x = 1; }
  function f() external returns (uint) { if (x == 1) y = 5; else z = 5; return 7; } }
contract Returns { uint x; function arm() external { x = 1; } function f() external returns (uint) { return 8 + x; } }
";
    t.write("cases/tiny/two.sol", source);
    let sol = |name: &str| json!({ "source": "two.sol", "contract": name });
    let slot = format!("C[0x{:064x}]", 1);
    for (wrong, observable, detail, observed) in [
        ("Endless", "status", "", json!("out-of-gas")),
        ("Stores", "storage", slot.as_str(), json!(format!("0x{:064x}", 5))),
        ("Returns", "output", "", json!(format!("0x{:064x}", 9))),
    ] {
        let call = |signature: &str| json!({ "call": "C", "signature": signature });
        let steps = json!([{ "deploy": "C" }, call("arm()"), call("arm()"), call("f()")]);
        t.steps("answer", json!({ "reference": sol("Right"), "barchan": { "stand_in": sol(wrong) } }), steps);
        t.run(|c| c.profiles = vec![Profile::Default]);
        let b = t.replay();
        let f = &b["failure"];
        assert_eq!((&f["observable"], &f["detail"]), (&json!(observable), &json!(detail)), "{wrong}: {f:#}");
        assert_eq!(f["observed"], observed, "{wrong}");
        assert_eq!(b["reduction"]["steps_after"], 3, "{wrong}: only one `arm` can go");
    }
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn time_and_gas_prices_are_the_same_on_every_side_and_in_every_run() {
    let mut t = Tiny::new();
    let source = "pragma solidity 0.8.30;
contract C { uint256 t; function f() external returns (uint256) { t = block.timestamp; return t; }
  function prices() external view returns (uint256, uint256) { return (tx.gasprice, block.basefee); } }
";
    t.write("cases/tiny/time.sol", source);
    let c = json!({ "source": "time.sol", "contract": "C" });
    // The deployment is the first transaction, so call `i` is number `i + 1`.
    let at = |i: u64| json!({ "types": "(uint256)", "values": [(1_735_689_600 + 1 + i).to_string()] });
    let call = |i: u64| json!({ "call": "C", "signature": "f()", "expect": { "returns": at(i) } });
    let mut steps = vec![json!({ "deploy": "C" })];
    steps.extend((1..=8).map(call));
    let free = json!({ "returns": { "types": "(uint256,uint256)", "values": ["0", "0"] } });
    steps.extend(["call", "view"].map(|kind| json!({ kind: "C", "signature": "prices()", "expect": free })));
    t.steps("time", json!({ "reference": c, "barchan": { "stand_in": c } }), steps.into());
    let s = t.run(|c| c.gate = Gate::Declared);
    assert_eq!((s.problems.as_slice(), count(&s, "matched")), ([].as_slice(), 4), "{}", s.text);
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_case_can_give_its_blocks_a_base_fee_and_a_coinbase() {
    let mut t = Tiny::new();
    let source = "pragma solidity 0.8.30;
contract C { event Block(uint256 fee, uint256 price, address coinbase);
  function f() external { emit Block(block.basefee, tx.gasprice, block.coinbase); } }
";
    t.write("cases/tiny/block.sol", source);
    let coinbase = "0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0";
    // The base fee stays the same from block to block.
    let write = |t: &Tiny, price: &str| {
        let log = json!({
            "emitter": "C", "event": "Block(uint256,uint256,address)", "args": ["7", price, coinbase],
        });
        let call = json!({ "call": "C", "signature": "f()", "expect": { "logs": [log] } });
        let case = t.edited(|v| {
            let c = json!({ "source": "block.sol", "contract": "C" });
            v["components"]["C"] = json!({ "reference": c, "barchan": { "stand_in": c } });
            v["steps"] = json!([{ "deploy": "C" }, call, call, call]);
            v["block"] = json!({ "base_fee": "7", "coinbase": coinbase });
        });
        t.write("cases/tiny/answer.json", &case);
    };
    write(&t, "7");
    let s = t.run(|c| c.gate = Gate::Declared);
    assert_eq!((s.problems.as_slice(), count(&s, "matched")), ([].as_slice(), 2), "{}", s.text);
    // A replay has the same blocks: it still logs 7 where the case now says 6.
    write(&t, "6");
    let s = t.run(|c| (c.gate, c.profiles) = (Gate::Declared, vec![Profile::Default]));
    assert_eq!(count(&s, "failed"), 1, "{}", s.text);
    let bundle = t.replay();
    assert_eq!(bundle["case"]["block"]["base_fee"], "7", "{bundle:#}");
    assert_eq!(t.rerun(&bundle).unwrap().result["reproduced"], true);
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn no_case_overwrites_the_evidence_of_another() {
    let mut t = Tiny::new();
    // `tiny/an-swer` and `tiny-an/swer` both write `tiny-an-swer.default.C.json`.
    t.write("cases/tiny/an-swer.json", &t.edited(|case| case["id"] = "tiny/an-swer".into()));
    t.write("cases/tiny-an/swer.json", &t.edited(|case| case["id"] = "tiny-an/swer".into()));
    t.write("cases/tiny-an/answer.sol", &fs::read_to_string(t.tmp.path().join("suite/cases/tiny/answer.sol")).unwrap());
    let empty = r#"{ "schema": "barchan.compat-inventory/1", "area": "tiny-an", "sections": [], "capabilities": [] }"#;
    t.write("inventory/tiny-an.json", empty);
    let s = t.run(|c| c.gate = Gate::Declared);
    blocked(&s, "cases/tiny-an/swer.json: its evidence has the file names of `tiny/an-swer`; rename one");
    assert_eq!(count(&s, "matched"), 4, "{}", s.text);
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn an_example_is_proved_only_if_its_build_was() {
    let tmp = TempDir::new().unwrap();
    // A directory with the example's name, and nothing that shows a proof.
    fs::create_dir_all(tmp.path().join("proved/pool")).unwrap();
    let mut cfg = config(repo("compat"), tmp.path().join("out"), Gate::Selection);
    cfg.cases = vec!["exchange/swap-906".to_owned()];
    cfg.profiles = vec![Profile::Default];
    cfg.artifacts = BTreeMap::from([(Profile::Default, tmp.path().join("proved"))]);
    let s = compat::run(&cfg).unwrap();
    let examples = &s.report["examples"];
    assert_eq!(examples["default"]["pool"]["proof"], "not-built", "{examples:#}");
    assert_eq!(examples["default"]["token"]["proof"], "unchecked", "{examples:#}");
    assert_eq!(examples["optimized"]["token"]["proof"], "not-built", "{examples:#}");
}

#[test]
fn only_a_replay_file_is_replayed() {
    let tmp = TempDir::new().unwrap();
    let file = tmp.path().join("report.json");
    fs::write(&file, r#"{"schema": "barchan.compat-report/1"}"#).unwrap();
    let absent = Path::new("absent");
    let err = format!("{:#}", compat::replay(&file, absent, absent).err().unwrap());
    assert!(err.contains("is not a replay"), "{err}");
}
