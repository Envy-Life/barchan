//! RFC 0032: what gives a step of a conformance case no gas. `tests/benchmark.rs` checks the rows that have it.

use std::fs;
use std::path::PathBuf;

use barchan::compat::gas::{Config, Measured, Refused, Scope, Step, measure};
use barchan::tools::solc::Profile;
use tempfile::TempDir;

mod common;
use common::{repo, tools};

const DEPOSIT: Step = Step {
    case: "applications/erc4626-deposit-redeem",
    index: 3,
    action: "call Vault deposit(uint256,address)",
    subject: "Vault",
    reverts: false,
};

fn one(suite: PathBuf, builds: &TempDir, steps: &[Step]) -> Vec<Result<Measured, Refused>> {
    let (solc, anvil) = tools();
    let cfg = Config { suite, builds: builds.path().to_owned(), solc, anvil, profile: Profile::Optimized };
    measure(&cfg, &steps.iter().map(|s| (*s, Scope::Subject)).collect::<Vec<_>>()).unwrap()
}

/// A step that is not in the suite, or is another one by now, is unavailable. One that ends otherwise than it should is
/// unequal.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_step_that_is_not_the_named_one_has_no_gas() {
    let builds = TempDir::new().unwrap();
    let steps = [
        Step { case: "applications/none", ..DEPOSIT },
        Step { subject: "Bank", ..DEPOSIT },
        Step { index: 4, ..DEPOSIT },
        Step { index: 99, ..DEPOSIT },
        Step { reverts: true, ..DEPOSIT },
        DEPOSIT,
    ];
    let measured = one(repo("compat"), &builds, &steps);
    let unavailable = |i: usize, why: &str| {
        assert!(matches!(&measured[i], Err(Refused::Unavailable(e)) if e.contains(why)), "{:?}", measured[i]);
    };
    unavailable(0, "no such case");
    unavailable(1, "Barchan has no `Bank`");
    unavailable(2, "not `call Vault deposit(uint256,address)`");
    unavailable(3, "no such step");
    assert!(matches!(&measured[4], Err(Refused::Unequal(e)) if e.contains("it succeeded")), "{:?}", measured[4]);
    let deposit = measured[5].as_ref().unwrap();
    assert_eq!(deposit.barchan, ["Vault"]);
    assert_eq!(deposit.solidity, ["Asset"]);
}

/// A cheaper contract that returns the same value but logs or stores something else gives no gas.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn work_left_out_is_refused() {
    let from = repo("compat/cases/applications");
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
        let measured = one(tmp.path().join("compat"), &tmp, &[DEPOSIT]).remove(0);
        if change.is_empty() {
            measured.expect("the unchanged vault");
        } else {
            let Err(Refused::Unequal(e)) = measured else { panic!("{change}: {measured:?}") };
            assert!(e.contains("not matched, so its gas is not compared"), "{change}: {e}");
        }
    }
}
