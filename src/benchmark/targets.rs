//! RFC 0032's frozen targets: the named rows where Barchan must cost at most what optimized Solidity costs.
//!
//! Each row stands alone and is decided on exact gas. A row that nothing measured is `unavailable` and never
//! counts as met. Matched failures are scored in their own list, which offsets nothing.

use anyhow::{Context, Result, ensure};

use super::{Category, Comparison, DEPLOY_POOL, DEPLOY_TOKEN_X, DEPLOY_TOKEN_Y, GasPair};
use crate::tools::solc::Profile;

/// Mandatory rows with a frozen reference: the row, its label and the operations whose receipt gas it sums. Each
/// deployment also has its own row, so that a smaller token cannot hide a larger pool in the application's total.
const MEASURED: [(&str, &str, &[&str]); 16] = [
    ("deploy_exchange", "Deploy both tokens and pool", &[DEPLOY_TOKEN_X, DEPLOY_TOKEN_Y, DEPLOY_POOL]),
    (DEPLOY_TOKEN_X, "Deploy token X", &[DEPLOY_TOKEN_X]),
    (DEPLOY_TOKEN_Y, "Deploy token Y", &[DEPLOY_TOKEN_Y]),
    (DEPLOY_POOL, "Deploy the pool", &[DEPLOY_POOL]),
    ("token_x_transfer", "Token X transfer", &["token_x_transfer"]),
    ("token_y_transfer", "Token Y transfer", &["token_y_transfer"]),
    ("token_x_approve", "Token X approval", &["token_x_approve"]),
    ("token_y_approve", "Token Y approval", &["token_y_approve"]),
    ("token_x_transfer_from", "Token X delegated transfer", &["token_x_transfer_from"]),
    ("token_y_transfer_from", "Token Y delegated transfer", &["token_y_transfer_from"]),
    ("swap_x_for_y", "Swap X for Y", &["swap_x_for_y"]),
    ("swap_y_for_x", "Swap Y for X", &["swap_y_for_x"]),
    ("seed", "Seed liquidity", &["seed"]),
    ("add_liquidity", "Add liquidity", &["add_liquidity"]),
    ("remove_liquidity_partial", "Remove part of the liquidity", &["remove_liquidity_partial"]),
    ("remove_liquidity_final", "Remove all liquidity", &["remove_liquidity_final"]),
];

/// Mandatory rows that the suite has no case for.
const UNMEASURED: [(&str, &str); 9] = [
    ("deploy_collectible", "Deploy the collectible"),
    ("collectible_transfer", "Collectible transfer"),
    ("deploy_vault", "Deploy the vault"),
    ("vault_deposit", "Vault deposit"),
    ("vault_redeem", "Vault redemption"),
    ("deploy_router", "Deploy the router"),
    ("routed_operation", "Routed operation"),
    ("deploy_proxy", "Deploy the proxy"),
    ("proxied_call", "Proxied call"),
];
const NO_CASE: &str = "the benchmark has no matched case for this row yet";
const WRONG_PROFILE: &str = "targets compare with Solidity optimized for 200 runs; this run used the default profile";

/// One target row: its gas on both sides, or why there is none.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Target {
    pub id: String,
    pub label: String,
    pub gas: std::result::Result<GasPair, &'static str>,
}

/// Whether a target row holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    Met,
    Missed,
    Unavailable,
}

impl Verdict {
    /// The machine-readable spelling.
    pub fn as_str(self) -> &'static str {
        match self {
            Verdict::Met => "met",
            Verdict::Missed => "missed",
            Verdict::Unavailable => "unavailable",
        }
    }
}

impl Target {
    /// Met only if both sides were measured and Barchan used at most the reference's gas.
    pub fn verdict(&self) -> Verdict {
        match &self.gas {
            Ok(gas) if gas.at_most_reference() => Verdict::Met,
            Ok(_) => Verdict::Missed,
            Err(_) => Verdict::Unavailable,
        }
    }
}

/// Every target row of one run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Targets {
    /// The mandatory deployments and hot calls.
    pub mandatory: Vec<Target>,
    /// The matched failures, which no mandatory row can offset or be offset by.
    pub failures: Vec<Target>,
}

impl Targets {
    /// Scores the full-deployment comparison of a `profile` run. Fails if a named row has no operation or did not
    /// have the outcome it is named for.
    pub(super) fn score(full: &Comparison, profile: Profile) -> Result<Targets> {
        let gas = |pair| match profile {
            Profile::Optimized => Ok(pair),
            Profile::Default => Err(WRONG_PROFILE),
        };
        let mut mandatory = MEASURED
            .iter()
            .map(|(id, label, operations)| {
                let mut sum = GasPair { barchan: 0, solidity: 0 };
                for id in *operations {
                    let op = full.operations.iter().find(|op| op.id == *id);
                    let op = op.with_context(|| format!("target operation `{id}` was not measured"))?;
                    ensure!(op.success, "target operation `{id}` reverted");
                    sum.barchan += op.receipt.barchan;
                    sum.solidity += op.receipt.solidity;
                }
                Ok(Target { id: (*id).to_owned(), label: (*label).to_owned(), gas: gas(sum) })
            })
            .collect::<Result<Vec<_>>>()?;
        mandatory.extend(UNMEASURED.map(|(id, label)| Target {
            id: id.to_owned(),
            label: label.to_owned(),
            gas: Err(NO_CASE),
        }));
        let failures = full.operations.iter().filter(|op| op.category == Category::Reverts);
        let failures =
            failures.map(|op| Target { id: op.id.clone(), label: op.label.clone(), gas: gas(op.receipt) }).collect();
        Ok(Targets { mandatory, failures })
    }

    /// How many mandatory rows have `verdict`.
    pub fn count(&self, verdict: Verdict) -> usize {
        self.mandatory.iter().filter(|t| t.verdict() == verdict).count()
    }

    /// Whether every mandatory row is met. A missed or unavailable row makes this false.
    pub fn all_met(&self) -> bool {
        !self.mandatory.is_empty() && self.count(Verdict::Met) == self.mandatory.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn target(gas: std::result::Result<GasPair, &'static str>) -> Target {
        Target { id: "row".into(), label: "row".into(), gas }
    }

    /// One gas over the reference is a miss even where the rounded ratio shows 1, and one large win offsets
    /// neither a miss nor a row that was not measured.
    #[test]
    fn verdicts_are_exact_and_never_offset() {
        let pair = |barchan, solidity| Ok(GasPair { barchan, solidity });
        assert_eq!(target(pair(1_000_000, 1_000_000)).verdict(), Verdict::Met);
        let miss = target(pair(1_000_001, 1_000_000));
        assert_eq!(miss.gas.unwrap().ratio(), 1.0);
        assert_eq!(miss.verdict(), Verdict::Missed);

        let win = || target(pair(1, 1_000_000));
        let all_met = |mandatory| Targets { mandatory, failures: vec![] }.all_met();
        assert!(all_met(vec![win(), win()]));
        assert!(!all_met(vec![win(), miss]));
        assert!(!all_met(vec![win(), target(Err(NO_CASE))]));
        assert!(!all_met(vec![]));
    }
}
