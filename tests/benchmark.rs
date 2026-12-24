//! RFC 0020: equivalent-work gas benchmark integration tests comparing the Barchan pool and tokens against the
//! Solidity references on fresh Anvil deployments, plus the fee-free 909 Y invalidation negative control.

mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::{Value, json};

use barchan::artifacts;
use barchan::benchmark::{self, BENCHMARK_SCHEMA, Category, Config, MeasuredStep, TOKEN_ORACLE, Verdict};
use barchan::evmtest::{self, ArtifactSet, DEPLOYMENTS_SCHEMA};
use barchan::oracle::Oracle;
use barchan::scenarios::Deployments;
use barchan::tools::anvil::{self, Spent, Work};
use barchan::tools::solc::{self, Profile};

use common::{declared, fixture, manifest, publish_with, repo, tools};

/// The harness that measures repeated accesses on both sides.
fn harness() -> PathBuf {
    fixture("benchmark/AccessHarness.sol")
}

fn hex_of(b: &[u8]) -> String {
    format!("0x{}", hex::encode(b))
}

fn run_benchmark_cli(cfg: &Config<'_>, out: &Path, md: Option<&Path>) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_barchan"));
    cmd.arg("benchmark")
        .arg("--pool")
        .arg(cfg.pool)
        .arg("--token")
        .arg(cfg.token)
        .arg("--token-alt")
        .arg(cfg.token_alt)
        .arg("--reference-pool")
        .arg(cfg.reference_pool)
        .arg("--reference-token")
        .arg(cfg.reference_token)
        .arg("--access-harness")
        .arg(cfg.access_harness)
        .arg("--suite")
        .arg(cfg.suite)
        .arg("--out")
        .arg(out)
        .arg("--solc")
        .arg(cfg.solc)
        .arg("--anvil")
        .arg(cfg.anvil)
        .args(["--profile", cfg.profile.name()]);
    if let Some(md) = md {
        cmd.arg("--markdown").arg(md);
    }
    cmd.output().unwrap()
}

#[test]
fn benchmark_suite_covers_all_rfc_0020_categories_and_parses_cleanly() {
    let s = benchmark::suite();
    assert_eq!(s.deployments.accounts.len(), 4);
    assert_eq!(s.deployments.contracts.len(), 3);
    assert!(!s.measured.is_empty());

    for id in [
        "deploy_token_x",
        "deploy_token_y",
        "deploy_pool",
        "seed",
        "swap_x_for_y",
        "add_liquidity",
        "remove_liquidity_partial",
        "remove_liquidity_final",
        "revert_min_out",
        "revert_allowance",
        "swap_y_for_x",
        "swap_wide_exact",
        "swap_wide_minus_one",
        "revert_zero_out",
        "token_x_transfer",
        "token_x_approve",
        "token_x_transfer_from",
        "token_y_transfer",
        "token_y_approve",
        "token_y_transfer_from",
        "swap_wide_plus_one",
        "swap_y_for_x_wide_minus_one",
        "swap_y_for_x_wide_exact",
        "swap_y_for_x_wide_plus_one",
        "swap_x_for_y_unseen",
        "swap_y_for_x_unseen",
        "reversed_seed",
        "reversed_swap_x_for_y",
        "reversed_swap_y_for_x",
        "reversed_add_liquidity",
        "reversed_remove_liquidity",
        "revert_min_out_y_for_x",
        "revert_add_max_x",
        "revert_add_max_y",
        "revert_remove_min_x",
        "revert_remove_min_y",
        "revert_token_x_transfer",
        "revert_token_x_transfer_from",
        "revert_token_x_approve",
        "revert_token_y_transfer",
        "revert_token_y_transfer_from",
        "revert_token_y_approve",
    ] {
        assert!(s.measured.iter().any(|m| m.id == id), "missing measured step `{id}`");
    }

    for category in Category::ALL {
        assert!(s.measured.iter().any(|m| m.category == category), "missing category {category:?}");
    }
}

#[test]
fn compare_records_rejects_mismatched_args_output_logs_and_missing_gas() {
    const ADDR: &str = "0x4040404040404040404040404040404040404040";
    let spent = |gas: u64| {
        let mut spent = Spent::default();
        spent.add(Work::Calls, gas);
        spent.json()
    };
    let storage = || json!({ "P": { "address": ADDR, "words": {}, "state": { "reserveX slot": "0x01" } } });
    let base = || {
        json!({
            "schema": DEPLOYMENTS_SCHEMA,
            "chain": { "id": 31337, "hardfork": solc::EVM_VERSION, "anvil": anvil::VERSION },
            "sets": {},
            "steps": [
                {
                    "line": 1, "text": "deploy P a X Y", "kind": "deploy", "contract": "P",
                    "from": "0x1111111111111111111111111111111111111111", "value": 0,
                    "args": "0x1234", "address": ADDR,
                    "status": 1, "gas_used": 300000, "gas_gross": 300000, "gas_refund": 0, "gas_by_work": spent(300_000), "output": "0x", "logs": [],
                    "storage_after": storage()
                },
                {
                    "line": 2, "text": "swap-x-for-y P b 100 906", "kind": "call", "contract": "P",
                    "from": "0x2222222211111111111111111111111111111111", "value": 0,
                    "to": ADDR, "data": "0xabcdef",
                    "status": 1, "gas_used": 120000, "gas_gross": 124800, "gas_refund": 4800, "gas_by_work": spent(124_800), "output": "0x038a", "logs": [],
                    "storage_after": storage()
                }
            ]
        })
    };
    let measured = [MeasuredStep {
        id: "swap_x_for_y",
        label: "swapXForY",
        category: Category::Swaps,
        step_index: 1,
        expected_success: true,
    }];

    type Mutate = fn(&mut Value);
    let r = base();
    let cases: [(&str, Mutate); 8] = [
        ("chain metadata", |v| v["chain"]["hardfork"] = json!("paris")),
        ("constructor args differ", |v| v["steps"][0]["args"] = json!("0x9999")),
        ("output differs", |v| v["steps"][1]["output"] = json!("0x038d")),
        ("logs differ", |v| v["steps"][1]["logs"] = json!([{ "address": ADDR, "topics": [], "data": "0x" }])),
        ("storage differs at P.reserveX slot", |v| {
            v["steps"][1]["storage_after"]["P"]["state"]["reserveX slot"] = json!("0x02")
        }),
        ("gross gas 124800 less refund 0 is not 120000", |v| v["steps"][1]["gas_refund"] = json!(0)),
        ("the kinds of work do not add up", |v| v["steps"][1]["gas_by_work"]["calls"] = json!(124_799)),
        ("missing integer gas_used", |v| v["steps"][1]["gas_used"] = Value::Null),
    ];
    for (needle, mutate) in cases {
        let mut s = base();
        mutate(&mut s);
        let err = benchmark::compare_records("cmp", "desc", &measured, 1, &r, 1, &s).unwrap_err();
        assert!(err.to_string().contains(needle), "expected `{needle}`, got `{err}`");
    }
}

#[test]
fn benchmark_cli_rejects_invalid_output_paths_before_running_anvil() {
    let tmp = tempfile::tempdir().unwrap();
    let pool = tmp.path().join("pool");
    let token = tmp.path().join("token");
    let token_alt = tmp.path().join("token_alt");
    for dir in [&pool, &token, &token_alt] {
        std::fs::create_dir_all(dir).unwrap();
    }
    let dummy = tmp.path().join("unused");
    let cfg = Config {
        pool: &pool,
        token: &token,
        token_alt: &token_alt,
        reference_pool: &dummy,
        reference_token: &dummy,
        access_harness: &harness(),
        suite: &repo("compat"),
        solc: &dummy,
        anvil: &dummy,
        profile: Profile::Default,
    };

    // --out inside an artifact directory is rejected.
    let inside_out = pool.join("bench.json");
    let out = run_benchmark_cli(&cfg, &inside_out, None);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("is inside the artifact directory"), "{stderr}");

    // --markdown inside an artifact directory is rejected.
    let valid_out = tmp.path().join("bench.json");
    let inside_md = token_alt.join("bench.md");
    let out = run_benchmark_cli(&cfg, &valid_out, Some(&inside_md));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("is inside the artifact directory"), "{stderr}");

    // --out and --markdown colliding on the same file are rejected.
    let out = run_benchmark_cli(&cfg, &valid_out, Some(&valid_out));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("--out and --markdown must name different files"), "{stderr}");

    // --out pointing to an existing directory is rejected.
    let existing_dir = tmp.path().join("existing_dir");
    std::fs::create_dir_all(&existing_dir).unwrap();
    let out = run_benchmark_cli(&cfg, &existing_dir, None);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("is a directory"), "{stderr}");

    // --markdown pointing to an existing directory is rejected.
    let out = run_benchmark_cli(&cfg, &valid_out, Some(&existing_dir));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("is a directory"), "{stderr}");
}

/// Publishes `pool`, `token` and `token_alt` from their real exports under `tmp` (unchecked; not Rattle-proved).
fn publish_barchan_artifacts(tmp: &Path, solc: &Path) -> (PathBuf, PathBuf, PathBuf) {
    publish_barchan_artifacts_with(tmp, solc, Profile::Default)
}

/// Like `publish_barchan_artifacts`, under the solc `profile`.
fn publish_barchan_artifacts_with(tmp: &Path, solc: &Path, profile: Profile) -> (PathBuf, PathBuf, PathBuf) {
    let publish =
        |name: &str, fixture: &str| publish_with(&tmp.join(name), solc, fixture, Some(&declared(name)), profile);
    (publish("pool", "pool/real-pool"), publish("token", "token/real-token"), publish("token_alt", "token/real-token"))
}

/// The mandatory rows that cost more than Solidity. A change that meets one deletes it here, and none is added.
const MISSED: [&str; 4] =
    ["vault_deposit subject", "vault_deposit whole", "vault_redeem subject", "vault_redeem whole"];

/// Every mandatory row of an optimized report has gas, and those that miss their target are exactly `MISSED`: a change
/// that makes a met row dearer than Solidity fails here and names the row with its gas.
fn assert_missed(report: &benchmark::BenchmarkReport) {
    let mut missed = vec![];
    for row in &report.targets.mandatory {
        let name = format!("{} {}", row.id, row.scope.name());
        match row.verdict() {
            Verdict::Met => assert!(!MISSED.contains(&name.as_str()), "`{name}` is met now: delete it from MISSED"),
            Verdict::Missed if MISSED.contains(&name.as_str()) => {}
            verdict => {
                missed.push(format!("{name}: {}, {:?}", verdict.as_str(), row.measured.as_ref().map(|c| c.receipt)))
            }
        }
    }
    assert!(missed.is_empty(), "rows that met their target no longer do:\n{}", missed.join("\n"));
    assert_eq!(report.targets.all_met(), MISSED.is_empty());
}

/// RFC 0025: the benchmark under the optimized profile compiles the Solidity references with the same optimizer
/// settings, still agrees with the independent model on every side, records the exact settings, and measures
/// different bytes from the default run for every contract. A Barchan set of the other profile is refused.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn benchmark_matches_the_optimizer_settings_of_both_sides() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let (ref_pool, ref_token) = (fixture("pool/ReferencePool.sol"), fixture("token/ReferenceToken.sol"));
    let results: Vec<_> = std::thread::scope(|scope| {
        let (tmp_path, solc, anvil, ref_pool, ref_token) = (tmp.path(), &solc, &anvil, &ref_pool, &ref_token);
        let handles: Vec<_> = Profile::ALL
            .into_iter()
            .map(|profile| {
                scope.spawn(move || {
                    let (pool, token, token_alt) =
                        publish_barchan_artifacts_with(&tmp_path.join(profile.name()), solc, profile);
                    let cfg = Config {
                        pool: &pool,
                        token: &token,
                        token_alt: &token_alt,
                        reference_pool: ref_pool,
                        reference_token: ref_token,
                        access_harness: &harness(),
                        suite: &repo("compat"),
                        solc,
                        anvil,
                        profile,
                    };
                    let report = benchmark::run(&cfg).unwrap();
                    assert_eq!(report.profile, profile);
                    for cmp in [&report.pool_over_barchan_tokens, &report.full_deployment] {
                        assert_eq!(cmp.equivalence.model_failures, 0);
                        assert!(
                            cmp.equivalence.barchan_checks_passed > 0 && cmp.equivalence.solidity_checks_passed > 0
                        );
                    }
                    (report, (pool, token, token_alt))
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let [(default, (_, default_token, _)), (optimized, (pool, _, token_alt))] = results.try_into().unwrap();
    assert_eq!(default.json()["toolchain"]["optimizer"], json!({ "enabled": false }));
    assert_eq!(default.json()["toolchain"]["profile"], "default");
    assert_eq!(optimized.json()["toolchain"]["optimizer"], json!({ "enabled": true, "runs": 200 }));
    assert_eq!(optimized.json()["toolchain"]["profile"], "optimized");
    for (d, o) in default.contracts.iter().zip(&optimized.contracts) {
        assert_eq!(d.name, o.name);
        assert_ne!(d.runtime_sha256, o.runtime_sha256, "{}: the optimizer left the runtime unchanged", d.name);
        println!(
            "{}: runtime {} -> {} bytes, deploy gas {} -> {}",
            d.name, d.runtime_bytes, o.runtime_bytes, d.deploy_gas, o.deploy_gas
        );
    }
    println!("{}", optimized.markdown());

    // The optimized Solidity reference is frozen: these are RFC 0032's published receipts.
    let frozen = [
        ("deploy_exchange", 1_393_981),
        ("deploy_token_x", 340_316),
        ("deploy_token_y", 340_316),
        ("deploy_pool", 713_349),
        ("token_x_transfer", 51_666),
        ("swap_x_for_y", 72_520),
        ("revert_min_out", 26_769),
        ("deploy_collectible", 598_982),
        ("collectible_transfer", 53_075),
        ("deploy_vault", 777_555),
        ("vault_deposit", 104_582),
        ("vault_redeem", 71_908),
        ("deploy_router", 318_053),
        ("routed_operation", 206_264),
        ("deploy_proxy", 260_406),
        ("proxied_call", 55_151),
    ];
    let rows = || optimized.targets.rows();
    for (id, solidity) in frozen {
        let row = rows().find(|t| t.id == id).unwrap_or_else(|| panic!("no target `{id}`"));
        assert_eq!(row.measured.as_ref().unwrap().receipt.solidity, solidity, "{id}");
    }
    // The application's total hides no contract: it is the sum of three rows that are scored on their own.
    let gas = |id: &str| rows().find(|t| t.id == id).unwrap().measured.as_ref().unwrap().receipt;
    let parts = ["deploy_token_x", "deploy_token_y", "deploy_pool"].map(gas);
    let total = gas("deploy_exchange");
    assert_eq!(total.barchan, parts.iter().map(|p| p.barchan).sum::<u64>());
    assert_eq!(total.solidity, parts.iter().map(|p| p.solidity).sum::<u64>());
    assert_missed(&optimized);
    // A default run measures the same rows, but compares with an unoptimized reference and scores nothing.
    assert_eq!(default.targets.count(Verdict::Unscored), default.targets.mandatory.len());
    assert!(!default.targets.all_met());

    // Both calls of each pair return the hand-derived words, and the warm repeat costs less than the cold call.
    // The second swap starts from what the first left: floor(99700 * 9094 / 1199700) = 755 Y from reserves
    // (1100, 9094), and floor(997000 * 910 / 11997000) = 75 X from (910, 11000).
    for report in [&default, &optimized] {
        for cmp in [&report.pool_over_barchan_tokens, &report.full_deployment] {
            assert_eq!(cmp.accesses.len(), 8);
            for a in &cmp.accesses {
                let want: [u32; 2] = match a.id.as_str() {
                    "swap_x_for_y" => [906, 755],
                    "swap_y_for_x" => [90, 75],
                    _ => [1, 1],
                };
                assert_eq!(a.words, want.map(Into::into), "{}", a.id);
                assert!(a.warm.barchan < a.cold.barchan && a.warm.solidity < a.cold.solidity, "{a:?}");
                assert_eq!((a.refund.barchan, a.refund.solidity), (0, 0), "no case clears a slot: {a:?}");
            }
        }
    }

    // Verify exact SHA-256 parity of the optimized Solidity references against direct solc compilation.
    for (name, path) in [("ReferencePool", &ref_pool), ("ReferenceToken", &ref_token)] {
        let compiled = solc::compile_solidity(&solc, path, Profile::Optimized).unwrap();
        let metrics = optimized.contracts.iter().find(|c| c.name == name).unwrap();
        assert_eq!(metrics.creation_sha256, artifacts::sha256_hex(&compiled.creation), "{name} creation SHA-256");
        assert_eq!(metrics.runtime_sha256, artifacts::sha256_hex(&compiled.runtime), "{name} runtime SHA-256");
    }

    // An optimized benchmark refuses a default token among optimized artifacts, before starting Anvil.
    let cfg = Config {
        pool: &pool,
        token: &default_token,
        token_alt: &token_alt,
        reference_pool: &ref_pool,
        reference_token: &ref_token,
        access_harness: &harness(),
        suite: &repo("compat"),
        solc: &solc,
        anvil: &anvil,
        profile: Profile::Optimized,
    };
    let output = run_benchmark_cli(&cfg, &tmp.path().join("mixed.json"), None);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && stderr.contains("built with the default profile"), "{stderr}");
    assert!(!tmp.path().join("mixed.json").exists());
}

/// RFC 0025: the benchmark recompiles each Barchan set's published Yul under the profile it claims. Default
/// artifacts relabelled as optimized, optimized artifacts relabelled as default, or a single relabelled
/// token behind a valid optimized pool all keep every output digest, so only recompilation can tell; every
/// case must fail before Anvil starts and write no report.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn benchmark_rejects_default_bytes_relabelled_as_optimized() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let (ref_pool, ref_token) = (fixture("pool/ReferencePool.sol"), fixture("token/ReferenceToken.sol"));
    let relabel = |dir: &Path, claimed: Profile| {
        common::relabel(dir, claimed);
        assert_eq!(artifacts::profile_of(&manifest(dir)).unwrap(), claimed);
        artifacts::read_verified(dir).expect("every output digest still matches");
    };

    // Case 1: default bytes relabelled as optimized.
    let (pool, token, token_alt) = publish_barchan_artifacts(&tmp.path().join("def-as-opt"), &solc);
    for dir in [&pool, &token, &token_alt] {
        relabel(dir, Profile::Optimized);
    }
    let cfg = Config {
        pool: &pool,
        token: &token,
        token_alt: &token_alt,
        reference_pool: &ref_pool,
        reference_token: &ref_token,
        access_harness: &harness(),
        suite: &repo("compat"),
        solc: &solc,
        anvil: &anvil,
        profile: Profile::Optimized,
    };
    let out = tmp.path().join("relabelled-opt.json");
    let output = run_benchmark_cli(&cfg, &out, None);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{stderr}");
    assert!(stderr.contains(&format!("{} is not an intact build: solc", pool.display())), "{stderr}");
    assert!(stderr.contains("does not reproduce creation.hex and runtime.hex from pool.yul"), "{stderr}");
    assert!(!out.exists());

    // Case 2: optimized bytes relabelled as default.
    let (opt_pool, opt_token, opt_token_alt) =
        publish_barchan_artifacts_with(&tmp.path().join("opt-as-def"), &solc, Profile::Optimized);
    for dir in [&opt_pool, &opt_token, &opt_token_alt] {
        relabel(dir, Profile::Default);
    }
    let cfg = Config {
        pool: &opt_pool,
        token: &opt_token,
        token_alt: &opt_token_alt,
        reference_pool: &ref_pool,
        reference_token: &ref_token,
        access_harness: &harness(),
        suite: &repo("compat"),
        solc: &solc,
        anvil: &anvil,
        profile: Profile::Default,
    };
    let out = tmp.path().join("relabelled-def.json");
    let output = run_benchmark_cli(&cfg, &out, None);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{stderr}");
    assert!(stderr.contains(&format!("{} is not an intact build: solc", opt_pool.display())), "{stderr}");
    assert!(stderr.contains("does not reproduce creation.hex and runtime.hex from pool.yul"), "{stderr}");
    assert!(!out.exists());

    // Case 3: a single relabelled default token behind a valid optimized pool and token_alt.
    let (valid_pool, _, valid_token_alt) =
        publish_barchan_artifacts_with(&tmp.path().join("valid-opt"), &solc, Profile::Optimized);
    let cfg = Config {
        pool: &valid_pool,
        token: &token,
        token_alt: &valid_token_alt,
        reference_pool: &ref_pool,
        reference_token: &ref_token,
        access_harness: &harness(),
        suite: &repo("compat"),
        solc: &solc,
        anvil: &anvil,
        profile: Profile::Optimized,
    };
    let out = tmp.path().join("relabelled-token.json");
    let output = run_benchmark_cli(&cfg, &out, None);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{stderr}");
    assert!(stderr.contains(&format!("{} is not an intact build: solc", token.display())), "{stderr}");
    assert!(stderr.contains("does not reproduce creation.hex and runtime.hex from token.yul"), "{stderr}");
    assert!(!out.exists());
}

/// RFC 0020: runs both equivalent-work comparisons (Barchan pool vs Solidity ReferencePool over the same Barchan
/// tokens, and full Barchan deployment vs full Solidity deployment) on fresh Anvil deployments, verifies
/// address/calldata/model equivalence, exercises `barchan benchmark` CLI output, and verifies a repeat run
/// reproduces identical artifact digests and identical deployment and transaction `gasUsed`.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn benchmark_compares_barchan_and_solidity_against_the_model() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let (pool, token, token_alt) = publish_barchan_artifacts(tmp.path(), &solc);
    let ref_pool = fixture("pool/ReferencePool.sol");
    let ref_token = fixture("token/ReferenceToken.sol");

    let cfg = Config {
        pool: &pool,
        token: &token,
        token_alt: &token_alt,
        reference_pool: &ref_pool,
        reference_token: &ref_token,
        access_harness: &harness(),
        suite: &repo("compat"),
        solc: &solc,
        anvil: &anvil,
        profile: Profile::Default,
    };

    let out_json = tmp.path().join("benchmark.json");
    let out_md = tmp.path().join("benchmark.md");
    let (report1, report2, output) = std::thread::scope(|scope| {
        let r1 = scope.spawn(|| benchmark::run(&cfg).unwrap());
        let r2 = scope.spawn(|| benchmark::run(&cfg).unwrap());
        let cli = scope.spawn(|| run_benchmark_cli(&cfg, &out_json, Some(&out_md)));
        (r1.join().unwrap(), r2.join().unwrap(), cli.join().unwrap())
    });
    assert_eq!(report1.schema, BENCHMARK_SCHEMA);
    assert_eq!(report1.solc_version, solc::VERSION);
    assert_eq!(report1.evm_version, solc::EVM_VERSION);
    assert_eq!(report1.profile, Profile::Default);
    assert_eq!(report1.anvil_version, anvil::VERSION);

    // Every contract reports positive sizes, deploy gas and 64-hex SHA-256 digests.
    let names: Vec<&str> = report1.contracts.iter().map(|c| c.name.as_str()).collect();
    assert_eq!(names, ["pool", "token", "token_alt", "ReferencePool", "ReferenceToken"]);
    for c in &report1.contracts {
        assert!(c.creation_bytes > 0 && c.runtime_bytes > 0 && c.deploy_gas > 0, "{c:?}");
        assert_eq!(c.creation_sha256.len(), 64, "{c:?}");
        assert_eq!(c.runtime_sha256.len(), 64, "{c:?}");
    }

    // Both comparisons verify addresses, calldata, outcomes and zero model failures across all categories.
    for cmp in [&report1.pool_over_barchan_tokens, &report1.full_deployment] {
        assert!(cmp.equivalence.addresses_matched);
        assert!(cmp.equivalence.calldata_matched);
        assert!(cmp.equivalence.outcomes_matched && cmp.equivalence.storage_matched);
        assert_eq!(cmp.equivalence.model_failures, 0);
        assert!(cmp.equivalence.barchan_checks_passed > 0 && cmp.equivalence.solidity_checks_passed > 0);
        for category in Category::ALL {
            assert!(cmp.operations.iter().any(|op| op.category == category), "{}: missing {category:?}", cmp.name);
        }
        for op in &cmp.operations {
            assert!(op.receipt.barchan > 0 && op.receipt.solidity > 0, "{op:?}");
        }
    }

    // In Comparison 1, both sides use the same Barchan tokens, so standalone token transfers have 0 delta.
    for op in report1.pool_over_barchan_tokens.operations.iter().filter(|op| op.category == Category::Transfers) {
        assert_eq!(op.receipt.delta(), 0, "same Barchan tokens must use identical gas: {op:?}");
    }

    // Repeat run on the same pins must reproduce identical digests and identical deployment & transaction gas.
    assert_eq!(report1, report2, "repeat run must reproduce identical digests and gasUsed");

    // Verify `barchan benchmark` CLI JSON + Markdown publication.
    assert!(
        output.status.success(),
        "CLI failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let parsed: Value = serde_json::from_slice(&std::fs::read(&out_json).unwrap()).unwrap();
    assert_eq!(parsed, report1.json());
    let md = std::fs::read_to_string(&out_md).unwrap();
    assert_eq!(md, report1.markdown());
    println!("{md}");
}

/// RFC 0020 negative control: a fee-free Solidity pool pays 909 Y (`0x...038d`) instead of 906 Y on the
/// 100 X swap (where the reserve product still rises from 10,000,000 to 10,000,100). Both `benchmark::run` and
/// `barchan benchmark` must fail, refuse to overwrite or publish any output file, and name the 909 Y mismatch.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn benchmark_rejects_fee_free_909_mutant() {
    // Paying 909 Y leaves reserves (1100, 9091), whose product still strictly increases over (1000, 10000).
    let (before_k, after_k) = (1000u64 * 10000, 1100u64 * 9091);
    assert!(after_k > before_k, "909 Y mutant still increases reserve product ({after_k} > {before_k})");

    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let (pool, token, token_alt) = publish_barchan_artifacts(tmp.path(), &solc);

    let source = std::fs::read_to_string(fixture("pool/ReferencePool.sol")).unwrap();
    let original = "out = 997 * d * y / (1000 * x + 997 * d);";
    let mutant = "out = d * y / (x + d);";
    assert_eq!(source.matches(original).count(), 1);
    let mutated_pool = tmp.path().join("FeeFreeReferencePool.sol");
    std::fs::write(&mutated_pool, source.replacen(original, mutant, 1)).unwrap();

    let ref_token = fixture("token/ReferenceToken.sol");
    let word_909 = hex_of(&barchan::word::to_word(&909u32.into()));
    assert_eq!(word_909, "0x000000000000000000000000000000000000000000000000000000000000038d");

    let cfg = Config {
        pool: &pool,
        token: &token,
        token_alt: &token_alt,
        reference_pool: &mutated_pool,
        reference_token: &ref_token,
        access_harness: &harness(),
        suite: &repo("compat"),
        solc: &solc,
        anvil: &anvil,
        profile: Profile::Default,
    };

    // Library API refuses to return a report and names the 909 Y mismatch.
    let err = benchmark::run(&cfg).unwrap_err();
    let msg = format!("{err:#}");
    assert!(msg.contains("refusing to publish"), "{msg}");
    assert!(msg.contains(&word_909), "error must name the 909 Y payout ({word_909}): {msg}");

    // CLI exits non-zero, preserves an existing --out file untouched, and does not write --markdown.
    let out_json = tmp.path().join("mutant.json");
    let out_md = tmp.path().join("mutant.md");
    std::fs::write(&out_json, "keep-me").unwrap();
    let output = run_benchmark_cli(&cfg, &out_json, Some(&out_md));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "CLI must fail on fee-free mutant");
    assert!(stderr.contains(&word_909), "CLI stderr must name the 909 Y mismatch: {stderr}");
    assert_eq!(
        std::fs::read_to_string(&out_json).unwrap(),
        "keep-me",
        "CLI must preserve existing --out untouched on model failure"
    );
    assert!(!out_md.exists(), "CLI must refuse to publish Markdown on model failure");
}

/// RFC 0032 negative controls: a token that omits its `Transfer` log and one that never debits the allowance
/// both return the right values for less gas. The model rejects each by name, so does the comparison with the
/// honest token on records alone, and `benchmark::run` publishes nothing.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn benchmark_rejects_cheaper_tokens_that_do_less() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let ref_token = fixture("token/ReferenceToken.sol");
    let source = std::fs::read_to_string(&ref_token).unwrap();
    let scenario = Deployments::parse(
        "account a 0x1111111111111111111111111111111111111111\n\
         account b 0x2222222211111111111111111111111111111111\n\
         contract X token\n\
         deploy X a a 1000\n\
         approve X a b 500\n\
         transfer-from X b a b 200\n",
    )
    .unwrap();
    let measured = [MeasuredStep {
        id: "transfer_from",
        label: "transferFrom",
        category: Category::Transfers,
        step_index: 2,
        expected_success: true,
    }];
    let run = |path: &Path| {
        let compiled = solc::compile_solidity(&solc, path, Profile::Optimized).unwrap();
        let oracle = Oracle::parse(TOKEN_ORACLE).unwrap();
        let set = ArtifactSet::bytecode(compiled.creation, compiled.runtime, &oracle, Profile::Optimized).unwrap();
        evmtest::run_deployments(&[("token".to_owned(), set)].into(), &anvil, &scenario).unwrap()
    };
    let (honest, honest_record) = run(&ref_token);
    assert!(honest.failed.is_empty(), "{:?}", honest.failed);
    let (pool, token, token_alt) = publish_barchan_artifacts_with(tmp.path(), &solc, Profile::Optimized);

    let controls = [
        ("NoLog", "emit Transfer(from, to, value);", "emits exactly the model's logs", "logs differ"),
        (
            "NoDebit",
            "allowance[from][msg.sender] = allowed - value;",
            "X.allowance of a for b slot",
            "storage differs at X.allowance of a for b slot",
        ),
    ];
    for (name, omitted, model_cause, record_cause) in controls {
        assert_eq!(source.matches(omitted).count(), 1);
        let cheaper = tmp.path().join(format!("{name}.sol"));
        std::fs::write(&cheaper, source.replacen(omitted, "", 1)).unwrap();
        let (report, record) = run(&cheaper);

        let (got, want) = (&record["steps"][2], &honest_record["steps"][2]);
        assert_eq!((&got["status"], &got["output"]), (&json!(1), &want["output"]), "{name} returns the right value");
        let gas = |step: &Value| (step["gas_used"].as_u64().unwrap(), step["gas_gross"].as_u64().unwrap());
        assert!(gas(got).0 < gas(want).0 && gas(got).1 < gas(want).1, "{name} is cheaper: {got} vs {want}");
        println!("{name}: transferFrom receipt gas {} against the honest {}", gas(got).0, gas(want).0);

        assert!(report.failed.iter().any(|f| f.contains("transfer-from") && f.contains(model_cause)), "{name}");
        // The records alone are enough: this comparison trusts the model counts it is given.
        let err = benchmark::compare_records(name, "", &measured, 1, &record, 1, &honest_record).unwrap_err();
        assert!(err.to_string().contains(&format!("step 2 {record_cause}")), "{err}");

        let cfg = Config {
            pool: &pool,
            token: &token,
            token_alt: &token_alt,
            reference_pool: &fixture("pool/ReferencePool.sol"),
            reference_token: &cheaper,
            access_harness: &harness(),
            suite: &repo("compat"),
            solc: &solc,
            anvil: &anvil,
            profile: Profile::Optimized,
        };
        let err = format!("{:#}", benchmark::run(&cfg).unwrap_err());
        let cause = if name == "NoLog" { model_cause } else { ".allowance" };
        assert!(err.contains("refusing to publish") && err.contains(cause), "{err}");
    }
}
