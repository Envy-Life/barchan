//! RFC 0032's frozen targets: the named rows where Barchan must cost at most what optimized Solidity costs.
//!
//! A row's work is either operations of the benchmark's own script or one step of a case in the conformance suite. The
//! script holds the exchange's published figures, with exact allowances and unseen inputs. The cases run the same
//! operations with another caller and other amounts, and hold every other application, so a program that is replaced
//! behind its case keeps its row. A case's row is measured twice: with only its subject from Barchan, over Solidity
//! peers, and with every component from Barchan.
//!
//! Each row stands alone and is decided on exact gas. A row that nothing measured is `unavailable`, one whose sides did
//! different work is `unequal`, and neither counts as met. Matched failures are scored in their own list, which offsets
//! nothing. The controls are operations that no target names.

use std::collections::VecDeque;

use anyhow::{Context, Result};

use super::{
    Comparison, DEPLOY_POOL, DEPLOY_TOKEN_X, DEPLOY_TOKEN_Y, GasPair, SET_POOL, SET_TOKEN, SET_TOKEN_ALT,
    StepComparison,
};
use crate::compat::gas::{Code, Measured, Pair, Refused, Scope, Step};
use crate::tools::anvil::{Spent, Work};
use crate::tools::solc::Profile;

const DEPLOY_EXCHANGE: &str = "deploy_exchange";

/// The work that a row measures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Workload {
    /// Operations of `super::suite` whose gas the row sums.
    Script(&'static [&'static str]),
    Case(Step),
}

/// A row before it is measured.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Named {
    pub id: &'static str,
    pub label: &'static str,
    /// The row of the deployment that this operation needs, or the row itself. Gas saved here pays for gas added there.
    pub deployment: &'static str,
    pub workload: Workload,
}

const fn script(
    id: &'static str,
    label: &'static str,
    deployment: &'static str,
    operations: &'static [&'static str],
) -> Named {
    Named { id, label, deployment, workload: Workload::Script(operations) }
}

const fn case(id: &'static str, label: &'static str, deployment: &'static str, step: Step) -> Named {
    Named { id, label, deployment, workload: Workload::Case(step) }
}

const fn step(case: &'static str, index: usize, action: &'static str, subject: &'static str) -> Step {
    Step { case, index, action, subject, reverts: false }
}

const fn refused(case: &'static str, index: usize, action: &'static str, subject: &'static str) -> Step {
    Step { reverts: true, ..step(case, index, action, subject) }
}

const SWAP: &str = "exchange/swap-906";
const SWAP_REVERSED: &str = "exchange/swap-906-reversed";
const SWAP_BACK: &str = "exchange/swap-y-for-x";
const SWAP_BACK_REVERSED: &str = "exchange/swap-y-for-x-reversed";
const ROLLS_BACK: &str = "exchange/swap-907-rolls-back";
const ALLOWANCE_99: &str = "exchange/swap-allowance-99";
const LIQUIDITY: &str = "exchange/liquidity";
const TRANSFERS: &str = "exchange/token-transfers";
const ALLOWANCES: &str = "exchange/token-allowances";
const COLLECTIBLE: &str = "applications/erc721-receiver-callback";
const COLLECTIBLE_REFUSED: &str = "applications/erc721-receiver-rejection";
const VAULT: &str = "applications/erc4626-deposit-redeem";
const VAULT_CAPPED: &str = "applications/erc4626-failure-after-asset-transfer";
const ROUTER: &str = "applications/router-swap-and-deposit";
const ROUTER_REFUSED: &str = "applications/router-final-call-fails";
const ASSETS_SINGLE: &str = "applications/erc1155-single-transfer";
const ASSETS_BATCH: &str = "applications/erc1155-batch-transfer";
const PROXY: &str = "applications/proxy-upgrade-keeps-storage";
const NAMED_TOKEN: &str = "applications/erc20-metadata-two-tokens";

/// The mandatory rows. Each deployment has its own, so that a smaller token cannot hide a larger pool in the total.
pub const MANDATORY: [Named; 40] = [
    script(
        DEPLOY_EXCHANGE,
        "Deploy both tokens and pool",
        DEPLOY_EXCHANGE,
        &[DEPLOY_TOKEN_X, DEPLOY_TOKEN_Y, DEPLOY_POOL],
    ),
    script(DEPLOY_TOKEN_X, "Deploy token X", DEPLOY_TOKEN_X, &[DEPLOY_TOKEN_X]),
    script(DEPLOY_TOKEN_Y, "Deploy token Y", DEPLOY_TOKEN_Y, &[DEPLOY_TOKEN_Y]),
    script(DEPLOY_POOL, "Deploy the pool", DEPLOY_POOL, &[DEPLOY_POOL]),
    script("token_x_transfer", "Token X transfer", DEPLOY_TOKEN_X, &["token_x_transfer"]),
    script("token_y_transfer", "Token Y transfer", DEPLOY_TOKEN_Y, &["token_y_transfer"]),
    script("token_x_approve", "Token X approval", DEPLOY_TOKEN_X, &["token_x_approve"]),
    script("token_y_approve", "Token Y approval", DEPLOY_TOKEN_Y, &["token_y_approve"]),
    script("token_x_transfer_from", "Token X delegated transfer", DEPLOY_TOKEN_X, &["token_x_transfer_from"]),
    script("token_y_transfer_from", "Token Y delegated transfer", DEPLOY_TOKEN_Y, &["token_y_transfer_from"]),
    script("swap_x_for_y", "Swap X for Y", DEPLOY_EXCHANGE, &["swap_x_for_y"]),
    script("swap_y_for_x", "Swap Y for X", DEPLOY_EXCHANGE, &["swap_y_for_x"]),
    script("seed", "Seed liquidity", DEPLOY_EXCHANGE, &["seed"]),
    script("add_liquidity", "Add liquidity", DEPLOY_EXCHANGE, &["add_liquidity"]),
    script("remove_liquidity_partial", "Remove part of the liquidity", DEPLOY_EXCHANGE, &["remove_liquidity_partial"]),
    script("remove_liquidity_final", "Remove all liquidity", DEPLOY_EXCHANGE, &["remove_liquidity_final"]),
    case(
        "case_deploy_token",
        "Deploy a token",
        "case_deploy_token",
        step(SWAP, 0, "deploy X a a 1000000000000000000000000", "X"),
    ),
    case("case_deploy_pool", "Deploy the pool", "case_deploy_pool", step(SWAP, 2, "deploy P a X Y", "P")),
    case("case_token_transfer", "Token transfer", "case_deploy_token", step(TRANSFERS, 4, "transfer T a b 25", "T")),
    case("case_token_approve", "Token approval", "case_deploy_token", step(ALLOWANCES, 3, "approve T a c 20", "T")),
    case(
        "case_token_transfer_from",
        "Token delegated transfer",
        "case_deploy_token",
        step(ALLOWANCES, 5, "transfer-from T c a b 7", "T"),
    ),
    case("case_seed", "Seed liquidity", "case_deploy_pool", step(SWAP, 5, "seed P a 1000 10000", "P")),
    case("case_swap_x_for_y", "Swap X for Y", "case_deploy_pool", step(SWAP, 6, "swap-x-for-y P a 100 906", "P")),
    case("case_swap_y_for_x", "Swap Y for X", "case_deploy_pool", step(SWAP_BACK, 8, "swap-y-for-x P a 100 9", "P")),
    case(
        "case_reversed_swap_x_for_y",
        "Swap X for Y, tokens reversed",
        "case_deploy_pool",
        step(SWAP_REVERSED, 6, "swap-x-for-y P a 100 906", "P"),
    ),
    case(
        "case_reversed_swap_y_for_x",
        "Swap Y for X, tokens reversed",
        "case_deploy_pool",
        step(SWAP_BACK_REVERSED, 8, "swap-y-for-x P a 100 9", "P"),
    ),
    case(
        "case_add_liquidity",
        "Add liquidity",
        "case_deploy_pool",
        step(LIQUIDITY, 26, "add-liquidity P b 10 11 91", "P"),
    ),
    case(
        "case_remove_liquidity_partial",
        "Remove a provider's liquidity",
        "case_deploy_pool",
        step(LIQUIDITY, 40, "remove-liquidity P b 10 11 90", "P"),
    ),
    case(
        "case_remove_liquidity_final",
        "Remove all liquidity",
        "case_deploy_pool",
        step(LIQUIDITY, 41, "remove-liquidity P a 495 547 4504", "P"),
    ),
    case(
        "deploy_collectible",
        "Deploy the collectible",
        "deploy_collectible",
        step(COLLECTIBLE, 0, "deploy Token", "Token"),
    ),
    case(
        "collectible_transfer",
        "Collectible transfer by the approved account",
        "deploy_collectible",
        step(COLLECTIBLE_REFUSED, 9, "call Token transferFrom(address,address,uint256)", "Token"),
    ),
    case(
        "collectible_safe_transfer",
        "Collectible safe transfer without data",
        "deploy_collectible",
        step(COLLECTIBLE, 6, "call Token safeTransferFrom(address,address,uint256)", "Token"),
    ),
    case(
        "collectible_safe_transfer_data",
        "Collectible safe transfer with data",
        "deploy_collectible",
        step(COLLECTIBLE, 4, "call Token safeTransferFrom(address,address,uint256,bytes)", "Token"),
    ),
    case("deploy_vault", "Deploy the vault", "deploy_vault", step(VAULT, 1, "deploy Vault", "Vault")),
    case(
        "vault_deposit",
        "Vault deposit",
        "deploy_vault",
        step(VAULT, 3, "call Vault deposit(uint256,address)", "Vault"),
    ),
    case(
        "vault_redeem",
        "Vault redemption",
        "deploy_vault",
        step(VAULT, 4, "call Vault redeem(uint256,address,address)", "Vault"),
    ),
    case("deploy_router", "Deploy the router", "deploy_router", step(ROUTER, 4, "deploy Router", "Router")),
    case(
        "routed_operation",
        "Routed swap and deposit",
        "deploy_router",
        step(ROUTER, 10, "call Router swapAndDeposit(address,address,uint256,uint256,address)", "Router"),
    ),
    case("deploy_proxy", "Deploy the proxy", "deploy_proxy", step(PROXY, 2, "deploy Proxy", "Proxy")),
    case("proxied_call", "Proxied call", "deploy_proxy", step(PROXY, 4, "call Proxy credit(uint256)", "Proxy")),
];

/// The matched failures.
pub const FAILURES: [Named; 32] = [
    script("revert_min_out", "Swap 100 X for at least 907 Y", DEPLOY_EXCHANGE, &["revert_min_out"]),
    script("revert_allowance", "Swap 100 X with 99 X approved", DEPLOY_EXCHANGE, &["revert_allowance"]),
    script("revert_zero_out", "Swap 1 Y for nothing", DEPLOY_EXCHANGE, &["revert_zero_out"]),
    script("revert_min_out_y_for_x", "Swap 100 Y for at least 10 X", DEPLOY_EXCHANGE, &["revert_min_out_y_for_x"]),
    script("revert_add_max_x", "Add liquidity one over the maximum X", DEPLOY_EXCHANGE, &["revert_add_max_x"]),
    script("revert_add_max_y", "Add liquidity one over the maximum Y", DEPLOY_EXCHANGE, &["revert_add_max_y"]),
    script(
        "revert_remove_min_x",
        "Remove liquidity one under the minimum X",
        DEPLOY_EXCHANGE,
        &["revert_remove_min_x"],
    ),
    script(
        "revert_remove_min_y",
        "Remove liquidity one under the minimum Y",
        DEPLOY_EXCHANGE,
        &["revert_remove_min_y"],
    ),
    script(
        "revert_token_x_transfer",
        "Token X transfer over the balance",
        DEPLOY_TOKEN_X,
        &["revert_token_x_transfer"],
    ),
    script(
        "revert_token_x_transfer_from",
        "Token X delegated transfer over the allowance",
        DEPLOY_TOKEN_X,
        &["revert_token_x_transfer_from"],
    ),
    script(
        "revert_token_x_approve",
        "Token X approval of the zero address",
        DEPLOY_TOKEN_X,
        &["revert_token_x_approve"],
    ),
    script(
        "revert_token_y_transfer",
        "Token Y transfer over the balance",
        DEPLOY_TOKEN_Y,
        &["revert_token_y_transfer"],
    ),
    script(
        "revert_token_y_transfer_from",
        "Token Y delegated transfer over the allowance",
        DEPLOY_TOKEN_Y,
        &["revert_token_y_transfer_from"],
    ),
    script(
        "revert_token_y_approve",
        "Token Y approval of the zero address",
        DEPLOY_TOKEN_Y,
        &["revert_token_y_approve"],
    ),
    case(
        "case_revert_min_out",
        "Swap X for Y below the minimum",
        "case_deploy_pool",
        refused(ROLLS_BACK, 6, "swap-x-for-y P a 100 907", "P"),
    ),
    case(
        "case_revert_allowance",
        "Swap X for Y over the allowance",
        "case_deploy_pool",
        refused(ALLOWANCE_99, 7, "swap-x-for-y P a 100 906", "P"),
    ),
    case(
        "case_revert_zero_out",
        "Swap Y for X that pays nothing",
        "case_deploy_pool",
        refused(SWAP_BACK, 6, "swap-y-for-x P a 1 0", "P"),
    ),
    case(
        "case_revert_min_out_y_for_x",
        "Swap Y for X below the minimum",
        "case_deploy_pool",
        refused(SWAP_BACK, 7, "swap-y-for-x P a 100 10", "P"),
    ),
    case(
        "case_revert_add_max_x",
        "Add liquidity over the maximum X",
        "case_deploy_pool",
        refused(LIQUIDITY, 23, "add-liquidity P b 10 10 91", "P"),
    ),
    case(
        "case_revert_add_max_y",
        "Add liquidity over the maximum Y",
        "case_deploy_pool",
        refused(LIQUIDITY, 22, "add-liquidity P b 10 11 90", "P"),
    ),
    case(
        "case_revert_remove_min_x",
        "Remove liquidity below the minimum X",
        "case_deploy_pool",
        refused(LIQUIDITY, 32, "remove-liquidity P a 505 556 4592", "P"),
    ),
    case(
        "case_revert_remove_min_y",
        "Remove liquidity below the minimum Y",
        "case_deploy_pool",
        refused(LIQUIDITY, 33, "remove-liquidity P a 505 555 4593", "P"),
    ),
    case(
        "case_revert_token_transfer",
        "Token transfer over the balance",
        "case_deploy_token",
        refused(TRANSFERS, 6, "transfer T a a 76", "T"),
    ),
    case(
        "case_revert_token_transfer_from",
        "Token delegated transfer over the allowance",
        "case_deploy_token",
        refused(ALLOWANCES, 6, "transfer-from T c a b 4", "T"),
    ),
    case(
        "case_revert_token_approve",
        "Token approval of the zero address",
        "case_deploy_token",
        refused(ALLOWANCES, 12, "approve T a zero 1", "T"),
    ),
    case(
        "collectible_transfer_stranger",
        "Collectible transfer by a stranger",
        "deploy_collectible",
        refused(COLLECTIBLE_REFUSED, 8, "call Token transferFrom(address,address,uint256)", "Token"),
    ),
    case(
        "collectible_transfer_refused",
        "Collectible safe transfer to a refuser",
        "deploy_collectible",
        refused(COLLECTIBLE_REFUSED, 5, "call Token safeTransferFrom(address,address,uint256,bytes)", "Token"),
    ),
    case(
        "vault_redeem_unapproved",
        "Vault redemption without an allowance",
        "deploy_vault",
        refused(VAULT, 5, "call Vault redeem(uint256,address,address)", "Vault"),
    ),
    case(
        "vault_deposit_over_cap",
        "Vault deposit over the cap",
        "deploy_vault",
        refused(VAULT_CAPPED, 3, "call Vault deposit(uint256,address)", "Vault"),
    ),
    case(
        "routed_minimum_missed",
        "Routed swap below the minimum",
        "deploy_router",
        refused(ROUTER, 9, "call Router swapAndDeposit(address,address,uint256,uint256,address)", "Router"),
    ),
    case(
        "routed_deposit_refused",
        "Routed swap, then a refused deposit",
        "deploy_router",
        refused(ROUTER_REFUSED, 9, "call Router swapAndDeposit(address,address,uint256,uint256,address)", "Router"),
    ),
    case(
        "proxied_call_refused",
        "Proxied call that reverts",
        "deploy_proxy",
        refused(PROXY, 5, "call Proxy debit(uint256)", "Proxy"),
    ),
];

pub const CONTROLS: [Named; 11] = [
    case(
        "collectible_mint",
        "Collectible mint",
        "deploy_collectible",
        step(COLLECTIBLE, 2, "call Token mint(address,uint256)", "Token"),
    ),
    case(
        "collectible_approve",
        "Collectible approval",
        "deploy_collectible",
        step(COLLECTIBLE, 5, "call Token approve(address,uint256)", "Token"),
    ),
    case(
        "proxy_upgrade",
        "Proxy upgrade",
        "deploy_proxy",
        step(PROXY, 6, "call Proxy upgradeToAndCall(address,bytes)", "Proxy"),
    ),
    case(
        "deploy_named_token",
        "Deploy a token with metadata",
        "deploy_named_token",
        step(NAMED_TOKEN, 0, "deploy Six", "Six"),
    ),
    case(
        "named_token_transfer",
        "Transfer of that token",
        "deploy_named_token",
        step(NAMED_TOKEN, 2, "call Six transfer(address,uint256)", "Six"),
    ),
    // ERC-1155 (RFC 0036), which RFC 0032 set no target for.
    case(
        "deploy_assets",
        "Deploy the multi-asset token",
        "deploy_assets",
        step(ASSETS_BATCH, 0, "deploy Assets", "Assets"),
    ),
    case(
        "assets_mint",
        "Asset mint",
        "deploy_assets",
        step(ASSETS_BATCH, 2, "call Assets mint(address,uint256,uint256)", "Assets"),
    ),
    case(
        "assets_transfer",
        "Asset transfer to an account",
        "deploy_assets",
        step(ASSETS_SINGLE, 5, "call Assets safeTransferFrom(address,address,uint256,uint256,bytes)", "Assets"),
    ),
    case(
        "assets_transfer_receiver",
        "Asset transfer to a receiver",
        "deploy_assets",
        step(ASSETS_SINGLE, 6, "call Assets safeTransferFrom(address,address,uint256,uint256,bytes)", "Assets"),
    ),
    case(
        "assets_batch",
        "Batch of three assets to a receiver",
        "deploy_assets",
        step(ASSETS_BATCH, 5, "call Assets safeBatchTransferFrom(address,address,uint256[],uint256[],bytes)", "Assets"),
    ),
    case(
        "assets_batch_empty",
        "Empty batch to a receiver",
        "deploy_assets",
        step(ASSETS_BATCH, 6, "call Assets safeBatchTransferFrom(address,address,uint256[],uint256[],bytes)", "Assets"),
    ),
];

/// One row: what both sides paid, or why that is not known.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Target {
    pub id: String,
    pub label: String,
    pub deployment: String,
    pub workload: Workload,
    pub scope: Scope,
    /// Whether the row's verdict counts: the targets are about the optimized profile.
    pub scored: bool,
    pub measured: std::result::Result<Costs, Refused>,
}

/// What one row cost.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Costs {
    /// The components that come from Barchan on its side, and those that are Solidity's on both sides.
    pub barchan: Vec<String>,
    pub solidity: Vec<String>,
    /// The contract created or called, unless the row sums several.
    pub address: Option<String>,
    /// Receipt gas, after refunds.
    pub receipt: GasPair,
    pub refund: GasPair,
    /// What the gas before refunds paid for.
    pub spent: Pair<Spent>,
    pub code: Option<Pair<Code>>,
}

/// Whether a target row holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    Met,
    Missed,
    /// The sides did different work.
    Unequal,
    Unavailable,
    /// Measured with the default profile, whose reference is not optimized.
    Unscored,
}

impl Verdict {
    pub const ALL: [Verdict; 5] =
        [Verdict::Met, Verdict::Missed, Verdict::Unequal, Verdict::Unavailable, Verdict::Unscored];

    /// The machine-readable spelling.
    pub fn as_str(self) -> &'static str {
        match self {
            Verdict::Met => "met",
            Verdict::Missed => "missed",
            Verdict::Unequal => "unequal",
            Verdict::Unavailable => "unavailable",
            Verdict::Unscored => "unscored",
        }
    }
}

impl Target {
    /// Met only if both sides did the same work and Barchan used at most the reference's gas.
    pub fn verdict(&self) -> Verdict {
        match &self.measured {
            Err(Refused::Unavailable(_)) => Verdict::Unavailable,
            Err(Refused::Unequal(_)) => Verdict::Unequal,
            Ok(_) if !self.scored => Verdict::Unscored,
            Ok(costs) if costs.receipt.at_most_reference() => Verdict::Met,
            Ok(_) => Verdict::Missed,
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
    pub controls: Vec<Target>,
}

/// The steps that `Targets::score` needs, in the order in which it takes them.
pub(super) fn steps() -> Vec<(Step, Scope)> {
    let named = MANDATORY.iter().chain(&FAILURES).chain(&CONTROLS);
    let steps = named.filter_map(|n| if let Workload::Case(step) = n.workload { Some(step) } else { None });
    steps.flat_map(|step| Scope::ALL.map(|scope| (step, scope))).collect()
}

impl Targets {
    /// Scores the full-deployment comparison of a `profile` run and the gas of `steps()`. Fails if a named row has no
    /// operation.
    pub(super) fn score(
        full: &Comparison,
        cases: Vec<std::result::Result<Measured, Refused>>,
        profile: Profile,
    ) -> Result<Targets> {
        let scored = profile == Profile::Optimized;
        let mut cases = VecDeque::from(cases);
        let mut rows = |named: &[Named]| -> Result<Vec<Target>> {
            let mut rows = vec![];
            for n in named {
                let mut add = |scope, measured| {
                    rows.push(Target {
                        id: n.id.to_owned(),
                        label: n.label.to_owned(),
                        deployment: n.deployment.to_owned(),
                        workload: n.workload,
                        scope,
                        scored,
                        measured,
                    });
                };
                match n.workload {
                    Workload::Script(operations) => add(Scope::Whole, Ok(sum(full, operations)?)),
                    Workload::Case(_) => {
                        for scope in Scope::ALL {
                            add(scope, cases.pop_front().context("a named step was not measured")?.map(Costs::from));
                        }
                    }
                }
            }
            Ok(rows)
        };
        Ok(Targets { mandatory: rows(&MANDATORY)?, failures: rows(&FAILURES)?, controls: rows(&CONTROLS)? })
    }

    pub fn rows(&self) -> impl Iterator<Item = &Target> {
        self.mandatory.iter().chain(&self.failures).chain(&self.controls)
    }

    /// How many mandatory rows have `verdict`.
    pub fn count(&self, verdict: Verdict) -> usize {
        self.mandatory.iter().filter(|t| t.verdict() == verdict).count()
    }

    /// Whether every mandatory row is met, over Solidity peers and over Barchan ones.
    pub fn all_met(&self) -> bool {
        !self.mandatory.is_empty() && self.count(Verdict::Met) == self.mandatory.len()
    }
}

impl From<Measured> for Costs {
    fn from(m: Measured) -> Costs {
        Costs {
            barchan: m.barchan,
            solidity: m.solidity,
            address: Some(m.address),
            receipt: m.gas.map(|g| g.gross - g.refund),
            refund: m.gas.map(|g| g.refund),
            spent: m.gas.map(|g| g.spent),
            code: m.code,
        }
    }
}

/// What the script's `operations` cost together in the full deployment.
fn sum(full: &Comparison, operations: &[&str]) -> Result<Costs> {
    let mut found = vec![];
    for id in operations {
        let op = full.operations.iter().find(|op| op.id == *id);
        found.push(op.with_context(|| format!("target operation `{id}` was not measured"))?);
    }
    let total = |of: fn(&StepComparison) -> GasPair| {
        let of = || found.iter().map(|op| of(op));
        Pair { barchan: of().map(|p| p.barchan).sum(), solidity: of().map(|p| p.solidity).sum() }
    };
    let spent = |of: fn(&StepComparison) -> &Spent| {
        let mut sum = Spent::default();
        for (op, work) in found.iter().flat_map(|op| Work::ALL.map(|work| (op, work))) {
            sum.add(work, of(op).on(work));
        }
        sum
    };
    Ok(Costs {
        barchan: [SET_POOL, SET_TOKEN, SET_TOKEN_ALT].map(str::to_owned).into(),
        solidity: vec![],
        address: if let [op] = &found[..] { Some(op.address.clone()) } else { None },
        receipt: total(|op| op.receipt),
        refund: total(|op| op.refund),
        spent: Pair { barchan: spent(|op| &op.spent.barchan), solidity: spent(|op| &op.spent.solidity) },
        code: None,
    })
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::super::{Category, suite};
    use super::*;

    fn target(measured: std::result::Result<GasPair, Refused>) -> Target {
        let none = Pair { barchan: 0, solidity: 0 };
        let costs = |receipt| Costs {
            barchan: vec![],
            solidity: vec![],
            address: None,
            receipt,
            refund: none,
            spent: none.map(|_| Spent::default()),
            code: None,
        };
        Target {
            id: "row".into(),
            label: "row".into(),
            deployment: "row".into(),
            workload: Workload::Script(&["row"]),
            scope: Scope::Whole,
            scored: true,
            measured: measured.map(costs),
        }
    }

    /// One gas over the reference is a miss even where the rounded ratio shows 1, and one large win offsets neither a
    /// miss nor a row that has no gas.
    #[test]
    fn verdicts_are_exact_and_never_offset() {
        let pair = |barchan, solidity| Ok(GasPair { barchan, solidity });
        assert_eq!(target(pair(1_000_000, 1_000_000)).verdict(), Verdict::Met);
        let miss = target(pair(1_000_001, 1_000_000));
        assert_eq!(miss.measured.as_ref().unwrap().receipt.ratio(), 1.0);
        assert_eq!(miss.verdict(), Verdict::Missed);
        let unscored = Target { scored: false, ..target(pair(1, 1_000_000)) };
        assert_eq!(unscored.verdict(), Verdict::Unscored);

        let win = || target(pair(1, 1_000_000));
        let all_met = |mandatory| Targets { mandatory, failures: vec![], controls: vec![] }.all_met();
        assert!(all_met(vec![win(), win()]));
        assert!(!all_met(vec![win(), miss]));
        assert!(!all_met(vec![win(), target(Err(Refused::Unequal("no log".into())))]));
        assert!(!all_met(vec![win(), target(Err(Refused::Unavailable("no build".into())))]));
        assert!(!all_met(vec![win(), unscored]));
        assert!(!all_met(vec![]));
    }

    /// Every row has its own name and work and names a deployment that is a row. The script's failures are all named, and
    /// none stands among the successes.
    #[test]
    fn the_named_rows_are_distinct_and_complete() {
        let named = || MANDATORY.iter().chain(&FAILURES).chain(&CONTROLS);
        let ids: BTreeSet<_> = named().map(|n| n.id).collect();
        assert_eq!(ids.len(), named().count());
        assert!(named().all(|n| ids.contains(n.deployment)));
        let steps: BTreeSet<_> = steps().into_iter().map(|(s, _)| (s.case, s.index)).collect();
        assert_eq!(steps.len(), named().filter(|n| matches!(n.workload, Workload::Case(_))).count());

        let script = |rows: &[Named]| -> BTreeSet<&str> {
            let operations =
                rows.iter().filter_map(|n| if let Workload::Script(o) = n.workload { Some(o) } else { None });
            operations.flatten().copied().collect()
        };
        let suite = suite();
        let reverts = suite.measured.iter().filter(|m| m.category == Category::Reverts);
        assert_eq!(script(&FAILURES), reverts.map(|m| m.id).collect());
        let hot = script(&MANDATORY);
        assert!(suite.measured.iter().filter(|m| hot.contains(m.id)).all(|m| m.expected_success));
        for (rows, reverts) in [(&MANDATORY[..], false), (&FAILURES[..], true), (&CONTROLS[..], false)] {
            for n in rows {
                assert!(!matches!(n.workload, Workload::Case(s) if s.reverts != reverts), "{}", n.id);
            }
        }
    }
}
