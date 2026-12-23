//! RFC 0032: the gas of the application rows, over the cases of the conformance suite.

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;

use barchan::compat::gas::{APPLICATIONS, Config, Pair, Row, Scope, Target, measure, table};
use barchan::tools::solc::Profile;
use tempfile::TempDir;

mod common;
use common::{repo, tools};

fn config(suite: PathBuf, builds: &TempDir, profile: Profile, scope: Scope) -> Config {
    let (solc, anvil) = tools();
    Config { suite, builds: builds.path().to_owned(), solc, anvil, profile, scope }
}

fn target(id: &str) -> Target {
    *APPLICATIONS.iter().find(|t| t.id == id).unwrap_or_else(|| panic!("no row `{id}`"))
}

#[test]
fn rows_have_distinct_names_and_steps() {
    let ids: BTreeSet<_> = APPLICATIONS.iter().map(|t| t.id).collect();
    let steps: BTreeSet<_> = APPLICATIONS.iter().map(|t| (t.case, t.step)).collect();
    assert_eq!((ids.len(), steps.len()), (APPLICATIONS.len(), APPLICATIONS.len()));
}

#[test]
fn a_row_meets_its_target_only_at_or_below_solidity() {
    let row = |barchan, solidity| Row {
        id: "r".to_owned(),
        label: "R".to_owned(),
        case: "a/b".to_owned(),
        step: 0,
        profile: Profile::Optimized.name(),
        scope: Scope::Subject,
        mandatory: true,
        success: false,
        gas: Pair { barchan, solidity },
        creation_bytes: None,
        runtime_bytes: Some(Pair { barchan: 3, solidity: 4 }),
    };
    assert!(row(99, 100).meets() && row(100, 100).meets() && !row(101, 100).meets());
    let text = table(&[row(101, 100)]);
    assert!(text.ends_with("| `r` | revert | 101 | 100 | +1 | 1.0100 | 3 / 4 |\n"), "{text}");
}

/// Prints every table. Run it with `--nocapture`.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn every_application_row_is_measured_twice_alike() {
    let builds = TempDir::new().unwrap();
    for profile in Profile::ALL {
        for scope in [Scope::Subject, Scope::Whole] {
            let cfg = config(repo("compat"), &builds, profile, scope);
            let rows = measure(&cfg, &APPLICATIONS).unwrap();
            println!("\n{profile}, {scope:?}\n\n{}", table(&rows));
            assert_eq!(rows, measure(&cfg, &APPLICATIONS).unwrap(), "{profile} {scope:?}: a second run differs");
            for (row, t) in rows.iter().zip(&APPLICATIONS) {
                assert_eq!((row.id.as_str(), row.success), (t.id, !t.reverts));
                assert_eq!(row.creation_bytes.is_some(), t.id.ends_with("-deploy"), "{}", t.id);
            }
        }
    }
}

/// A cheaper contract that returns the same value but logs or stores something else gives no row.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn work_left_out_is_refused() {
    let from = repo("compat/cases/applications");
    let row = [target("vault-deposit")];
    for (change, to) in [
        ("        emit Transfer(address(0), receiver, shares);\n", ""),
        ("        balanceOf[receiver] += shares;\n", ""),
        // Unchanged, so the copied suite itself is sound.
        ("", ""),
    ] {
        let tmp = TempDir::new().unwrap();
        // The case names a fixture and an example by paths beside the suite.
        let dir = tmp.path().join("compat/cases/applications");
        for at in ["compat/cases/applications", "compat/inventory", "tests/fixtures/token", "rattle/examples/token"] {
            fs::create_dir_all(tmp.path().join(at)).unwrap();
        }
        for file in ["erc4626-deposit-redeem.json", "vault.sol", "vault.barchan"] {
            fs::copy(from.join(file), dir.join(file)).unwrap();
        }
        for file in [
            "tests/fixtures/token/ReferenceToken.sol",
            "tests/fixtures/token/real-token.txt",
            "rattle/examples/token/CONTRACT",
        ] {
            fs::copy(repo(file), tmp.path().join(file)).unwrap();
        }
        let program = fs::read_to_string(dir.join("vault.barchan")).unwrap();
        assert!(program.contains(change), "{change}");
        fs::write(dir.join("vault.barchan"), program.replacen(change, to, 1)).unwrap();
        let cfg = config(tmp.path().join("compat"), &tmp, Profile::Optimized, Scope::Subject);
        let measured = measure(&cfg, &row);
        if change.is_empty() {
            assert_eq!(measured.unwrap().len(), 1, "the unchanged vault");
        } else {
            let e = format!("{:#}", measured.unwrap_err());
            assert!(e.contains("not matched, so its gas is not compared"), "{change}: {e}");
        }
    }
}
