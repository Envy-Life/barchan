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
    for (change, to) in [
        ("        emit Transfer(address(0), to, value);\n", ""),
        ("        supply += value;\n        balances[to] += value;\n", "        supply += value;\n"),
        // Unchanged, so the copied suite itself is sound.
        ("", ""),
    ] {
        let tmp = TempDir::new().unwrap();
        fs::create_dir_all(tmp.path().join("compat/inventory")).unwrap();
        // The case names a fixture and two examples by paths beside the suite, and the vault imports the library.
        for file in [
            "compat/cases/applications/erc4626-deposit-redeem.json",
            "compat/cases/applications/vault.sol",
            "rattle/examples/share_vault/contract.barchan",
            "lib/erc4626.barchan",
            "lib/erc20.barchan",
            "lib/math.barchan",
            "tests/fixtures/token/ReferenceToken.sol",
            "tests/fixtures/token/real-token.txt",
            "rattle/examples/token/CONTRACT",
        ] {
            let to = tmp.path().join(file);
            fs::create_dir_all(to.parent().unwrap()).unwrap();
            fs::copy(repo(file), to).unwrap();
        }
        let shares = tmp.path().join("lib/erc20.barchan");
        let program = fs::read_to_string(&shares).unwrap();
        assert!(program.contains(change), "{change}");
        fs::write(shares, program.replacen(change, to, 1)).unwrap();
        let measured = one(tmp.path().join("compat"), &tmp, &[DEPOSIT]).remove(0);
        if change.is_empty() {
            measured.expect("the unchanged vault");
        } else {
            let Err(Refused::Unequal(e)) = measured else { panic!("{change}: {measured:?}") };
            assert!(e.contains("not matched, so its gas is not compared"), "{change}: {e}");
        }
    }
}
