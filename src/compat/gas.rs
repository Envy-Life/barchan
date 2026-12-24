//! RFC 0032: what the operations of a case cost on each side.
//!
//! A row pairs the receipts of one step. Both come from the runs that judge the case, so they have the same caller,
//! calldata, value and earlier transactions. Only a case that is `matched` gives rows: a side that omits a log or a
//! write is an error here, however cheap it is.

use std::collections::BTreeMap;
use std::path::PathBuf;

use anyhow::{Context, Result, bail, ensure};
use serde::Serialize;

use crate::compat::build::Builder;
use crate::compat::exec::{Observation, SideRun};
use crate::compat::judge::Runner;
use crate::compat::suite::Suite;
use crate::tools::solc::Profile;
use crate::tools::{anvil, solc};

/// One operation to measure: a step of a case.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Target {
    /// Names the row in every report.
    pub id: &'static str,
    pub label: &'static str,
    /// The case's ID in the suite.
    pub case: &'static str,
    /// The step, from zero.
    pub step: usize,
    /// The component that the row is about, which `Scope::Subject` replaces.
    pub subject: &'static str,
    /// Whether the step reverts by design. Such rows are reported apart from the others.
    pub reverts: bool,
    /// Whether RFC 0032 needs a ratio of at most 1.
    pub mandatory: bool,
}

/// Which components come from Barchan on the Barchan side. The others are the reference on both sides.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Scope {
    /// Only the row's own component, over common peers.
    Subject,
    /// Every component that has a Barchan implementation.
    Whole,
}

/// Where to measure.
#[derive(Debug, Clone)]
pub struct Config {
    /// The suite that holds the cases.
    pub suite: PathBuf,
    /// A directory for the Barchan builds.
    pub builds: PathBuf,
    pub solc: PathBuf,
    pub anvil: PathBuf,
    pub profile: Profile,
    pub scope: Scope,
}

/// The same quantity on both sides.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct Pair<T> {
    pub barchan: T,
    pub solidity: T,
}

/// One measured operation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Row {
    pub id: String,
    pub label: String,
    pub case: String,
    pub step: usize,
    pub profile: &'static str,
    pub scope: Scope,
    pub mandatory: bool,
    /// Whether the transaction succeeded, which it did on both sides or on neither.
    pub success: bool,
    /// `gasUsed` of the receipts: intrinsic gas included, refunds taken off.
    pub gas: Pair<u64>,
    /// The code of a deployment, without constructor arguments, in bytes.
    pub creation_bytes: Option<Pair<usize>>,
    pub runtime_bytes: Option<Pair<usize>>,
}

impl Row {
    /// Barchan's gas divided by Solidity's.
    pub fn ratio(&self) -> f64 {
        self.gas.barchan as f64 / self.gas.solidity as f64
    }

    /// Whether Barchan costs at most what Solidity does.
    pub fn meets(&self) -> bool {
        self.gas.barchan <= self.gas.solidity
    }
}

/// What a mined transaction cost, and the size of the code that it deployed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Cost {
    pub gas: u64,
    /// The creation and runtime code of a deployment.
    pub code: Option<(usize, usize)>,
}

const fn row(id: &'static str, label: &'static str, case: &'static str, step: usize, subject: &'static str) -> Target {
    Target { id, label, case, step, subject, reverts: false, mandatory: true }
}

const fn reverts(target: Target) -> Target {
    Target { reverts: true, ..target }
}

const fn optional(target: Target) -> Target {
    Target { mandatory: false, ..target }
}

const COLLECTIBLE: &str = "applications/erc721-receiver-callback";
const COLLECTIBLE_REFUSED: &str = "applications/erc721-receiver-rejection";
const VAULT: &str = "applications/erc4626-deposit-redeem";
const VAULT_CAPPED: &str = "applications/erc4626-failure-after-asset-transfer";
const ROUTER: &str = "applications/router-swap-and-deposit";
const ROUTER_REFUSED: &str = "applications/router-final-call-fails";
const PROXY: &str = "applications/proxy-upgrade-keeps-storage";
const NAMED_TOKEN: &str = "applications/erc20-metadata-two-tokens";

/// The application rows of RFC 0032, frozen before tuning. The optional ones are controls.
pub const APPLICATIONS: [Target; 23] = [
    row("collectible-deploy", "Deploy the collectible", COLLECTIBLE, 0, "Token"),
    row("collectible-transfer", "Transfer by the approved account", COLLECTIBLE_REFUSED, 9, "Token"),
    row("collectible-safe-transfer", "Safe transfer without data", COLLECTIBLE, 6, "Token"),
    row("collectible-safe-transfer-data", "Safe transfer with data", COLLECTIBLE, 4, "Token"),
    reverts(row("collectible-transfer-stranger", "Transfer by a stranger", COLLECTIBLE_REFUSED, 8, "Token")),
    reverts(row("collectible-transfer-refused", "Safe transfer to a refuser", COLLECTIBLE_REFUSED, 5, "Token")),
    optional(row("collectible-mint", "Mint", COLLECTIBLE, 2, "Token")),
    optional(row("collectible-approve", "Approve", COLLECTIBLE, 5, "Token")),
    row("vault-deploy", "Deploy the vault", VAULT, 1, "Vault"),
    row("vault-deposit", "Deposit", VAULT, 3, "Vault"),
    row("vault-redeem", "Redeem", VAULT, 4, "Vault"),
    reverts(row("vault-redeem-unapproved", "Redeem without an allowance", VAULT, 5, "Vault")),
    reverts(row("vault-deposit-over-cap", "Deposit over the cap", VAULT_CAPPED, 3, "Vault")),
    row("router-deploy", "Deploy the router", ROUTER, 4, "Router"),
    row("router-swap-and-deposit", "Swap and deposit", ROUTER, 10, "Router"),
    reverts(row("router-minimum-missed", "Swap below the minimum", ROUTER, 9, "Router")),
    reverts(row("router-deposit-refused", "Swap, then a refused deposit", ROUTER_REFUSED, 9, "Router")),
    row("proxy-deploy", "Deploy the proxy", PROXY, 2, "Proxy"),
    row("proxy-call", "Proxied call", PROXY, 4, "Proxy"),
    reverts(row("proxy-call-refused", "Proxied call that reverts", PROXY, 5, "Proxy")),
    optional(row("proxy-upgrade", "Upgrade", PROXY, 6, "Proxy")),
    optional(row("named-token-deploy", "Deploy a token with metadata", NAMED_TOKEN, 0, "Six")),
    optional(row("named-token-transfer", "Transfer of that token", NAMED_TOKEN, 2, "Six")),
];

/// The receipts of `targets`, in their order. Each case runs once, on a fresh node that every step's transaction of the
/// case reaches from the same state on both sides. Fails unless both sides behave as the case expects and alike.
pub fn measure(cfg: &Config, targets: &[Target]) -> Result<Vec<Row>> {
    solc::check_version(&cfg.solc)?;
    anvil::check_version(&cfg.anvil)?;
    let suite = Suite::load(&cfg.suite)?;
    let builder = Builder::new(suite.examples.clone(), cfg.builds.clone(), cfg.solc.clone(), BTreeMap::new());
    let mut runs: BTreeMap<(&str, Vec<String>), [SideRun; 2]> = BTreeMap::new();
    let mut rows = vec![];
    for t in targets {
        let loaded = suite.cases.iter().find(|l| l.case.id == t.case);
        let loaded = loaded.with_context(|| format!("row `{}`: no case `{}`", t.id, t.case))?;
        let replaceable = loaded.case.replaceable();
        ensure!(replaceable.contains(&t.subject), "row `{}`: Barchan has no `{}` in {}", t.id, t.subject, t.case);
        let replaced: Vec<String> = match cfg.scope {
            Scope::Subject => vec![t.subject.to_owned()],
            Scope::Whole => replaceable.into_iter().map(str::to_owned).collect(),
        };
        let key = (t.case, replaced);
        if !runs.contains_key(&key) {
            let sides = Runner::new(&builder, &cfg.anvil).matched(loaded, cfg.profile, &key.1)?;
            runs.insert(key.clone(), sides);
        }
        let [solidity, barchan] = &runs[&key];
        let step = |run: &'_ SideRun| run.observations.get(t.step).cloned();
        let sides = step(barchan).zip(step(solidity));
        let (barchan, solidity) =
            sides.with_context(|| format!("row `{}`: {} has no step {}", t.id, t.case, t.step))?;
        rows.push(pair(cfg, t, &barchan, &solidity).with_context(|| format!("row `{}`", t.id))?);
    }
    Ok(rows)
}

/// The row of `t`, whose step these observations are.
fn pair(cfg: &Config, t: &Target, barchan: &Observation, solidity: &Observation) -> Result<Row> {
    for field in ["from", "to", "data", "args", "value"] {
        ensure!(barchan.raw[field] == solidity.raw[field], "the sides got different transactions: `{field}`");
    }
    ensure!(barchan.ended == solidity.ended, "one side reverted");
    let success = barchan.succeeded();
    ensure!(success != t.reverts, "the step {}", if success { "succeeded" } else { "reverted" });
    let Some((barchan, solidity)) = barchan.cost.zip(solidity.cost) else { bail!("the step sent no transaction") };
    let code =
        |size: fn((usize, usize)) -> usize| Some(Pair { barchan: size(barchan.code?), solidity: size(solidity.code?) });
    Ok(Row {
        id: t.id.to_owned(),
        label: t.label.to_owned(),
        case: t.case.to_owned(),
        step: t.step,
        profile: cfg.profile.name(),
        scope: cfg.scope,
        mandatory: t.mandatory,
        success,
        gas: Pair { barchan: barchan.gas, solidity: solidity.gas },
        creation_bytes: code(|(creation, _)| creation),
        runtime_bytes: code(|(_, runtime)| runtime),
    })
}

/// `rows` as a Markdown table.
pub fn table(rows: &[Row]) -> String {
    let mut out = String::from(
        "| Row | Result | Barchan | Solidity | Difference | Ratio | Runtime bytes |\n| --- | --- | ---: | ---: | ---: | ---: | ---: |\n",
    );
    for r in rows {
        let result = if r.success { "success" } else { "revert" };
        let size = r.runtime_bytes.map_or(String::new(), |b| format!("{} / {}", b.barchan, b.solidity));
        let difference = i128::from(r.gas.barchan) - i128::from(r.gas.solidity);
        out += &format!(
            "| `{}`{} | {result} | {} | {} | {difference:+} | {:.4} | {size} |\n",
            r.id,
            if r.mandatory { "" } else { " (control)" },
            r.gas.barchan,
            r.gas.solidity,
            r.ratio(),
        );
    }
    out
}
