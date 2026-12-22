//! Pure contracts on the pinned solc and Anvil, from the fixtures and without Rattle: the runtime bytes that
//! RFC 0005 proves (`real-counter`, `add_two`) and their RFC 0025 optimized counterparts, and the RFC 0004
//! matrix over every `u16` input of `quote` and `quote_alt`, with mutant runtimes it must reject.
//!
//! Every test here needs `BARCHAN_SOLC` and `BARCHAN_ANVIL` and is ignored by default. None is a proved
//! run: use `barchan test rattle/examples/quote` for that.

mod common;

use std::path::Path;

use barchan::artifacts;
use barchan::codegen::abi::keccak256;
use barchan::evmtest;
use barchan::oracle::Oracle;
use barchan::tools::anvil::{Node, Outcome};
use barchan::tools::solc::Profile;
use common::{example, fixture, manifest, publish, publish_with, swap_bytecode, tools};

/// The real pure exports whose runtimes are proved, with the example whose `ORACLE` describes each.
const PROVED: [(&str, &str); 2] = [("real-counter", "counter"), ("add_two", "add_two")];

/// The independent expectation that `rattle/examples/<example>/ORACLE` records.
fn oracle(example_name: &str) -> Oracle {
    Oracle::parse(&example(example_name, "ORACLE")).unwrap()
}

/// The decoded bytes of a published hex file such as `creation.hex` or `runtime.hex`.
fn hex_file(dir: &Path, name: &str) -> Vec<u8> {
    let text = std::fs::read_to_string(dir.join(name)).unwrap();
    hex::decode(text.trim().trim_start_matches("0x")).unwrap()
}

/// RFC 0005 proves these exact 81-byte default runtimes. The digests are those its "starting observations"
/// table records: SHA-256 of the decoded runtime bytes, not of `runtime.hex`. A solc or dispatcher change that
/// moves one byte fails here instead of only as a failed binding in `verification/check.sh`. RFC 0025's
/// optimized runtimes (solc 0.8.30, `cancun`, runs 200) are pinned the same way, by their full bytes.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn proved_runtimes_are_unchanged() {
    let (solc, _) = tools();
    let tmp = tempfile::tempdir().unwrap();
    // (fixture, profile, runtime length, runtime SHA-256, the exact runtime when pinned)
    let cases = [
        (
            "real-counter",
            Profile::Default,
            81,
            "5672c006032b7c6e0d0e930af3d74a27fbafd01b6b3bf1c0ecec9324503849c2",
            None,
        ),
        ("add_two", Profile::Default, 81, "907a23dc3c64d527a4e01e5505c66c4bf8edee25ebe93f13348179f7a1458eae", None),
        (
            "real-counter",
            Profile::Optimized,
            59,
            "cf28a6a4a44bb2ab364f4b50678f334f4c80a79a48dce1994e7801c0b30ad9d0",
            Some(
                "346037575f3560e01c63d6b46330146015575f80fd5b6024360360375760043560ff811160375760fe81116037576001015f5260205ff35b5f80fd",
            ),
        ),
        (
            "add_two",
            Profile::Optimized,
            59,
            "30425ebe67cb1f86cd55951dbae8938edaa98122693153fc83557cc1a436b781",
            Some(
                "346037575f3560e01c63d6b46330146015575f80fd5b6024360360375760043560ff811160375760fd81116037576002015f5260205ff35b5f80fd",
            ),
        ),
    ];
    for (fixture, profile, len, digest, exact) in cases {
        let what = format!("{fixture} ({})", profile.name());
        let dir = publish_with(&tmp.path().join(profile.name()).join(fixture), &solc, fixture, None, profile);
        assert_eq!(manifest(&dir)["evm"], artifacts::evm(profile), "{what}");
        let bytes = hex_file(&dir, "runtime.hex");
        if let Some(exact) = exact {
            assert_eq!(hex::encode(&bytes), exact, "{what}");
        }
        assert_eq!(bytes.len(), len, "{what}: 0x{}", hex::encode(&bytes));
        assert_eq!(artifacts::sha256_hex(&bytes), digest, "{what}: 0x{}", hex::encode(&bytes));
    }
}

/// The calldata of `increment(uint8)` on `x`.
fn increment(x: u8) -> Vec<u8> {
    let mut data = keccak256(b"increment(uint8)")[..4].to_vec();
    data.extend([0u8; 31]);
    data.push(x);
    data
}

/// The 32-byte word holding `v`.
fn word(v: u8) -> Vec<u8> {
    let mut w = vec![0u8; 32];
    w[31] = v;
    w
}

/// RFC 0025's small test with a different answer: under both profiles, `counter` returns 255 for 254 and reverts
/// for 255, and `add_two` reverts at 254 and returns 255 at 253. Then the full pure matrix of each example runs
/// against its independent `ORACLE` under both profiles.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn both_profiles_agree_with_the_oracle_on_anvil() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    // (fixture, input, expected outcome)
    let points = [
        ("real-counter", 254, Outcome::Returned(word(255))),
        ("real-counter", 255, Outcome::Reverted(vec![])),
        ("add_two", 253, Outcome::Returned(word(255))),
        ("add_two", 254, Outcome::Reverted(vec![])),
    ];
    let node = Node::start_without_tracing(&anvil).unwrap();
    let mut built = vec![];
    for profile in Profile::ALL {
        for (fixture_name, example_name) in PROVED {
            let what = format!("{fixture_name} ({})", profile.name());
            let dir =
                publish_with(&tmp.path().join(profile.name()).join(fixture_name), &solc, fixture_name, None, profile);
            let (address, installed) = node.deploy(&hex_file(&dir, "creation.hex")).unwrap();
            assert_eq!(installed, hex_file(&dir, "runtime.hex"), "{what}: installed runtime");
            for (_, x, expected) in points.iter().filter(|(f, ..)| *f == fixture_name) {
                assert_eq!(node.call(&address, &increment(*x), 0).unwrap(), *expected, "{what}: increment({x})");
            }
            built.push((what, dir, example_name));
        }
    }
    drop(node);
    std::thread::scope(|scope| {
        let handles: Vec<_> = built
            .iter()
            .map(|(what, dir, example_name)| {
                scope.spawn(|| {
                    let report =
                        evmtest::run(&artifacts::published(dir).unwrap(), &anvil, &oracle(example_name), None).unwrap();
                    (what.as_str(), report)
                })
            })
            .collect();
        for handle in handles {
            let (what, evmtest::Report { passed, failed }) = handle.join().unwrap();
            assert!(failed.is_empty(), "{what}: {failed:#?}");
            assert!(!passed.is_empty(), "{what}: no checks ran");
            println!("{what}: {} checks passed", passed.len());
        }
    });
}

/// RFC 0025: each profile's output depends only on the profile, not on what an output root held before or
/// which profile was built first. Translating through the CLI into fresh roots in both orders, and over a
/// directory of the other profile, gives the same bytes per profile, and every manifest names the last build.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn each_profile_builds_the_same_bytes_in_either_order() {
    let (solc, _) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let translate = |fixture_name: &str, out: &Path, profile: Profile| {
        let run = std::process::Command::new(env!("CARGO_BIN_EXE_barchan"))
            .arg("translate")
            .arg(fixture(&format!("{fixture_name}.txt")))
            .arg("--out")
            .arg(out)
            .args(["--profile", profile.name()])
            .env("BARCHAN_SOLC", &solc)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&run.stdout);
        assert!(run.status.success(), "{fixture_name} {}: {}", profile.name(), String::from_utf8_lossy(&run.stderr));
        assert!(stdout.contains(&format!("profile:      {} ", profile.name())), "{stdout}");
    };
    // Every file of a published directory, by name.
    let files = |dir: &Path| -> std::collections::BTreeMap<String, Vec<u8>> {
        std::fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap())
            .map(|e| (e.file_name().to_string_lossy().into_owned(), std::fs::read(e.path()).unwrap()))
            .collect()
    };
    let orders: [(&str, &[Profile]); 4] = [
        ("clean-default", &[Profile::Default]),
        ("clean-optimized", &[Profile::Optimized]),
        ("default-then-optimized", &[Profile::Default, Profile::Optimized]),
        ("optimized-then-default", &[Profile::Optimized, Profile::Default]),
    ];
    let per_fixture = std::thread::scope(|scope| {
        let handles: Vec<_> = PROVED
            .into_iter()
            .map(|(fixture_name, crate_name)| {
                let root = tmp.path().join(fixture_name);
                let order_handles: Vec<_> = orders
                    .into_iter()
                    .map(|(order, profiles)| {
                        let out = root.join(order);
                        scope.spawn(move || {
                            let mut seen = vec![];
                            for &p in profiles {
                                translate(fixture_name, &out, p);
                                let dir = out.join(crate_name);
                                let m = manifest(&dir);
                                assert_eq!(artifacts::profile_of(&m).unwrap(), p, "{fixture_name} {order}");
                                seen.push((p, files(&dir)));
                            }
                            seen
                        })
                    })
                    .collect();
                (fixture_name, crate_name, order_handles)
            })
            .collect();
        handles
            .into_iter()
            .map(|(fixture_name, crate_name, order_handles)| {
                let seen: Vec<_> = order_handles.into_iter().flat_map(|h| h.join().unwrap()).collect();
                (fixture_name, crate_name, seen)
            })
            .collect::<Vec<_>>()
    });
    for (fixture_name, crate_name, seen) in per_fixture {
        for profile in Profile::ALL {
            let builds: Vec<_> = seen.iter().filter(|(p, _)| *p == profile).map(|(_, f)| f).collect();
            assert_eq!(builds.len(), 3, "{fixture_name} {}", profile.name());
            assert!(
                builds.windows(2).all(|w| w[0] == w[1]),
                "{fixture_name}: {} output depends on order",
                profile.name()
            );
        }
        let [default, optimized] = Profile::ALL.map(|p| &seen.iter().find(|(q, _)| *q == p).unwrap().1);
        assert_ne!(default["runtime.hex"], optimized["runtime.hex"], "{fixture_name}: the profiles share a runtime");
        assert_eq!(
            default[&format!("{crate_name}.yul")],
            optimized[&format!("{crate_name}.yul")],
            "{fixture_name}: Yul"
        );
    }
}

/// Publishes the real export of `example` with the pinned solc and runs the pure matrix: every `u16` input, the
/// repeated call and the malformed calls, against the example's `ORACLE`.
fn quote_matrix(tmp: &Path, example: &str) -> evmtest::Report {
    let (solc, anvil) = tools();
    let dir = publish(&tmp.join(example), &solc, &format!("arithmetic/real-{example}"), None);
    evmtest::run(&artifacts::published(&dir).unwrap(), &anvil, &oracle(example), None).unwrap()
}

/// RFC 0004 on the EVM without Rattle: both real piecewise exports agree with their `ORACLE` on every input.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn quote_fixtures_run_on_anvil() {
    let tmp = tempfile::tempdir().unwrap();
    // The last admitted input and how many inputs return, from the ORACLE: x < T returns x + a, and
    // T ≤ x returns (x − T)·m while that fits in a u16.
    for (example, last, returns) in [("quote", 21855, 21856), ("quote_alt", 32771, 32772)] {
        let evmtest::Report { passed, failed } = quote_matrix(tmp.path(), example);
        for p in &passed {
            println!("{example}: PASS {p}");
        }
        assert!(failed.is_empty(), "{example}: {failed:#?}");
        let want = format!("quote: {returns} in-domain inputs return");
        assert!(passed.iter().any(|p| p.starts_with(&want)), "{example}: no `{want}` in {passed:#?}");
        let o = oracle(example);
        assert!(o.eval("quote", 65535, last).is_some() && o.eval("quote", 65535, last + 1).is_none());
    }
}

/// A textual edit of generated Yul: the text to find, which must occur once, and its replacement.
type Edit = (&'static str, &'static str);

/// Negative controls for the RFC 0004 matrix on the EVM. Each mutant replaces the published bytecode with
/// that of an edited `quote.yul` (digests updated, which replay accepts because it does not recompile). The
/// interpreter and the oracle still agree, so only the chain can disagree, and the matrix must name the
/// input where it does.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn the_quote_matrix_catches_mutant_runtimes() {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    // (example, what, the edits to quote.yul, the failure the matrix must report)
    let mutants: [(&str, &str, &[Edit], &str); 6] = [
        (
            "quote",
            "the multiplication guard admits one more input",
            &[("if gt(t_3, 21845) { revert(0, 0) }", "if gt(t_3, 21846) { revert(0, 0) }")],
            "quote(21856): expected Reverted([])",
        ),
        (
            "quote",
            "a changed multiplier",
            &[("t_1 := mul(t_3, 3)", "t_1 := mul(t_3, 4)")],
            "quote(11): expected Returned(",
        ),
        ("quote", "a changed addend", &[("t_1 := add(p_0, 1)", "t_1 := add(p_0, 2)")], "quote(0): expected Returned("),
        // x = T − 1 takes the subtraction arm, whose guard refuses it.
        ("quote", "the threshold moved to T − 1", &[("let t_2 := lt(p_0, 10)", "let t_2 := lt(p_0, 9)")], "quote(9):"),
        // x = T − 1 takes the subtraction arm and its guard admits it: 9 − 10 wraps, and the next guard refuses.
        (
            "quote",
            "the subtraction guard admits T − 1",
            &[
                ("let t_2 := lt(p_0, 10)", "let t_2 := lt(p_0, 9)"),
                ("if lt(p_0, 10) { revert(0, 0) }", "if lt(p_0, 9) { revert(0, 0) }"),
            ],
            "quote(9): expected Returned(",
        ),
        (
            "quote_alt",
            "the multiplication guard admits one more input",
            &[("if gt(t_3, 32767) { revert(0, 0) }", "if gt(t_3, 32768) { revert(0, 0) }")],
            "quote(32772): expected Reverted([])",
        ),
    ];
    for (i, (example, what, edits, needle)) in mutants.iter().enumerate() {
        let dir = publish(&tmp.path().join(format!("m{i}")), &solc, &format!("arithmetic/real-{example}"), None);
        let mut mutant = std::fs::read_to_string(dir.join(format!("{example}.yul"))).unwrap();
        for (from, to) in *edits {
            assert_eq!(mutant.matches(from).count(), 1, "{what}: `{from}` must occur once");
            mutant = mutant.replace(from, to);
        }
        swap_bytecode(&dir, &solc, &mutant);
        let report = evmtest::run(&artifacts::published(&dir).unwrap(), &anvil, &oracle(example), None).unwrap();
        assert!(report.failed.iter().any(|f| f.contains(needle)), "{what}: not caught; failures {:#?}", report.failed);
    }
}
