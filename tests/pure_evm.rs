//! Pure contracts on the pinned solc and Anvil, from the fixtures and without Rattle: the runtime bytes that
//! RFC 0005 proves (`real-counter`, `add_two`), and the RFC 0004 matrix over every `u16` input of `quote` and
//! `quote_alt`, with mutant runtimes it must reject.
//!
//! Every test here needs `RATTLE_EVM_SOLC` and `RATTLE_EVM_ANVIL` and is ignored by default. None is a proved
//! run: use `rattle-evm test rattle/examples/quote` for that.

mod common;

use std::path::Path;

use common::{publish, swap_bytecode, tools};
use rattle_evm::artifacts;
use rattle_evm::evmtest;
use rattle_evm::oracle::Oracle;

/// The independent expectation that `rattle/examples/<example>/ORACLE` records.
fn oracle(example: &str) -> Oracle {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("rattle/examples").join(example).join("ORACLE");
    Oracle::parse(&std::fs::read_to_string(path).unwrap()).unwrap()
}

/// The decoded bytes of a published `runtime.hex`.
fn runtime(dir: &Path) -> Vec<u8> {
    let text = std::fs::read_to_string(dir.join("runtime.hex")).unwrap();
    hex::decode(text.trim().trim_start_matches("0x")).unwrap()
}

/// RFC 0005 proves these exact 81-byte runtimes. The digests are those its "starting observations" table
/// records: SHA-256 of the decoded runtime bytes, not of `runtime.hex`. A solc or dispatcher change that
/// moves one byte fails here instead of only as a failed binding in `verification/check.sh`.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn proved_runtimes_are_unchanged() {
    let (solc, _) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let cases = [
        ("real-counter", "5672c006032b7c6e0d0e930af3d74a27fbafd01b6b3bf1c0ecec9324503849c2"),
        ("add_two", "907a23dc3c64d527a4e01e5505c66c4bf8edee25ebe93f13348179f7a1458eae"),
    ];
    for (fixture, digest) in cases {
        let dir = publish(&tmp.path().join(fixture), &solc, fixture, None);
        let bytes = runtime(&dir);
        assert_eq!(bytes.len(), 81, "{fixture}: 0x{}", hex::encode(&bytes));
        assert_eq!(artifacts::sha256_hex(&bytes), digest, "{fixture}: 0x{}", hex::encode(&bytes));
    }
}

/// Publishes the real export of `example` with the pinned solc and runs the pure matrix: every `u16` input, the
/// repeated call and the malformed calls, against the example's `ORACLE`.
fn quote_matrix(tmp: &Path, example: &str) -> evmtest::Report {
    let (solc, anvil) = tools();
    let dir = publish(&tmp.join(example), &solc, &format!("arithmetic/real-{example}"), None);
    evmtest::run(&dir, &anvil, &oracle(example), None).unwrap()
}

/// RFC 0004 on the EVM without Rattle: both real piecewise exports agree with their `ORACLE` on every input.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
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
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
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
        let report = evmtest::run(&dir, &anvil, &oracle(example), None).unwrap();
        assert!(report.failed.iter().any(|f| f.contains(needle)), "{what}: not caught; failures {:#?}", report.failed);
    }
}
