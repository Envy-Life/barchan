//! RFC 0020: equivalent-work gas benchmark integration tests comparing the Rattle pool and tokens against the
//! Solidity references on fresh Anvil deployments, plus the fee-free 909 Y invalidation negative control.

mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::{Value, json};

use barchan::artifacts;
use barchan::benchmark::{self, BENCHMARK_SCHEMA, Category, Config, MeasuredStep};
use barchan::evmtest::DEPLOYMENTS_SCHEMA;
use barchan::tools::anvil;
use barchan::tools::solc::{self, Profile};

use common::{declared, fixture, manifest, publish_with, tools, write_manifest};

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
    assert_eq!(s.deployments.accounts.len(), 3);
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
                    "status": 1, "gas_used": 300000, "output": "0x", "logs": []
                },
                {
                    "line": 2, "text": "swap-x-for-y P b 100 906", "kind": "call", "contract": "P",
                    "from": "0x2222222211111111111111111111111111111111", "value": 0,
                    "to": ADDR, "data": "0xabcdef",
                    "status": 1, "gas_used": 120000, "output": "0x038a", "logs": []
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
    let cases: [(&str, Mutate); 5] = [
        ("chain metadata", |v| v["chain"]["hardfork"] = json!("paris")),
        ("constructor args differ", |v| v["steps"][0]["args"] = json!("0x9999")),
        ("output differs", |v| v["steps"][1]["output"] = json!("0x038d")),
        ("logs differ", |v| v["steps"][1]["logs"] = json!([{ "address": ADDR, "topics": [], "data": "0x" }])),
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
fn publish_rattle_artifacts(tmp: &Path, solc: &Path) -> (PathBuf, PathBuf, PathBuf) {
    publish_rattle_artifacts_with(tmp, solc, Profile::Default)
}

/// Like `publish_rattle_artifacts`, under the solc `profile`.
fn publish_rattle_artifacts_with(tmp: &Path, solc: &Path, profile: Profile) -> (PathBuf, PathBuf, PathBuf) {
    let publish =
        |name: &str, fixture: &str| publish_with(&tmp.join(name), solc, fixture, Some(&declared(name)), profile);
    (publish("pool", "pool/real-pool"), publish("token", "token/real-token"), publish("token_alt", "token/real-token"))
}

/// RFC 0025: the benchmark under the optimized profile compiles the Solidity references with the same optimizer
/// settings, still agrees with the independent model on every side, records the exact settings, and measures
/// different bytes from the default run for every contract. A Rattle set of the other profile is refused.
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
                        publish_rattle_artifacts_with(&tmp_path.join(profile.name()), solc, profile);
                    let cfg = Config {
                        pool: &pool,
                        token: &token,
                        token_alt: &token_alt,
                        reference_pool: ref_pool,
                        reference_token: ref_token,
                        solc,
                        anvil,
                        profile,
                    };
                    let report = benchmark::run(&cfg).unwrap();
                    assert_eq!(report.profile, profile);
                    for cmp in [&report.pool_over_rattle_tokens, &report.full_deployment] {
                        assert_eq!(cmp.equivalence.model_failures, 0);
                        assert!(cmp.equivalence.rattle_checks_passed > 0 && cmp.equivalence.solidity_checks_passed > 0);
                    }
                    (report, (pool, token, token_alt))
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let [(default, (_, default_token, _)), (optimized, (pool, _, token_alt))] = results.try_into().unwrap();
    assert_eq!(default.json()["toolchain"]["optimizer"], false);
    assert!(default.json()["toolchain"].get("profile").is_none());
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
        solc: &solc,
        anvil: &anvil,
        profile: Profile::Optimized,
    };
    let output = run_benchmark_cli(&cfg, &tmp.path().join("mixed.json"), None);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && stderr.contains("built with the default profile"), "{stderr}");
    assert!(!tmp.path().join("mixed.json").exists());
}

/// RFC 0025: the benchmark recompiles each Rattle set's published Yul under the profile it claims. Default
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
        let mut m = manifest(dir);
        m["evm"] = artifacts::evm(claimed);
        write_manifest(dir, &m);
        assert_eq!(artifacts::profile_of(&manifest(dir)).unwrap(), claimed);
        artifacts::read_verified(dir).expect("every output digest still matches");
    };

    // Case 1: default bytes relabelled as optimized.
    let (pool, token, token_alt) = publish_rattle_artifacts(&tmp.path().join("def-as-opt"), &solc);
    for dir in [&pool, &token, &token_alt] {
        relabel(dir, Profile::Optimized);
    }
    let cfg = Config {
        pool: &pool,
        token: &token,
        token_alt: &token_alt,
        reference_pool: &ref_pool,
        reference_token: &ref_token,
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
        publish_rattle_artifacts_with(&tmp.path().join("opt-as-def"), &solc, Profile::Optimized);
    for dir in [&opt_pool, &opt_token, &opt_token_alt] {
        relabel(dir, Profile::Default);
    }
    let cfg = Config {
        pool: &opt_pool,
        token: &opt_token,
        token_alt: &opt_token_alt,
        reference_pool: &ref_pool,
        reference_token: &ref_token,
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
        publish_rattle_artifacts_with(&tmp.path().join("valid-opt"), &solc, Profile::Optimized);
    let cfg = Config {
        pool: &valid_pool,
        token: &token,
        token_alt: &valid_token_alt,
        reference_pool: &ref_pool,
        reference_token: &ref_token,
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

/// RFC 0020: runs both equivalent-work comparisons (Rattle pool vs Solidity ReferencePool over the same Rattle
/// tokens, and full Rattle deployment vs full Solidity deployment) on fresh Anvil deployments, verifies
/// address/calldata/model equivalence, exercises `barchan benchmark` CLI output, and verifies a repeat run
/// reproduces identical artifact digests and identical deployment and transaction `gasUsed`.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn benchmark_compares_rattle_and_solidity_against_the_model() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let (pool, token, token_alt) = publish_rattle_artifacts(tmp.path(), &solc);
    let ref_pool = fixture("pool/ReferencePool.sol");
    let ref_token = fixture("token/ReferenceToken.sol");

    let cfg = Config {
        pool: &pool,
        token: &token,
        token_alt: &token_alt,
        reference_pool: &ref_pool,
        reference_token: &ref_token,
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
    for cmp in [&report1.pool_over_rattle_tokens, &report1.full_deployment] {
        assert!(cmp.equivalence.addresses_matched);
        assert!(cmp.equivalence.calldata_matched);
        assert!(cmp.equivalence.outcomes_matched);
        assert_eq!(cmp.equivalence.model_failures, 0);
        assert!(cmp.equivalence.rattle_checks_passed > 0 && cmp.equivalence.solidity_checks_passed > 0);
        for category in Category::ALL {
            assert!(cmp.operations.iter().any(|op| op.category == category), "{}: missing {category:?}", cmp.name);
        }
        for op in &cmp.operations {
            assert!(op.rattle_gas > 0 && op.solidity_gas > 0, "{op:?}");
        }
    }

    // In Comparison 1, both sides use the same Rattle tokens, so standalone token transfers have 0 delta.
    for op in report1.pool_over_rattle_tokens.operations.iter().filter(|op| op.category == Category::Transfers) {
        assert_eq!(op.delta, 0, "same Rattle tokens must use identical gas: {op:?}");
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
    let (pool, token, token_alt) = publish_rattle_artifacts(tmp.path(), &solc);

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
