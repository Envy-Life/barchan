//! Canonical RFC 0020 multi-contract benchmark scenario suite.

use crate::scenarios::Deployments;

use super::{Category, DEPLOY_POOL, DEPLOY_TOKEN_X, DEPLOY_TOKEN_Y, SET_POOL, SET_TOKEN, SET_TOKEN_ALT};

/// Named accounts in the benchmark scenario. `a` is the LP/deployer, `b` is the trader/second LP, and `c` is
/// the third-party spender for standalone ERC-20 `transferFrom` measurements.
const ACCOUNTS: [(&str, &str); 3] = [
    ("a", "0x1111111111111111111111111111111111111111"),
    ("b", "0x2222222211111111111111111111111111111111"),
    ("c", "0x3333333333333333333333333333333333333333"),
];

/// Initial token supply (2^113): exceeds the pool cap (2^112 - 1).
const SUPPLY: &str = "10384593717069655257060992658440192";
/// Initial balance transferred to trader `b` (2^81): covers both small swaps and the 2^80 wide-swap cases.
const TRADER_FUNDS: &str = "2417851639229258349412352";
/// 2^80, used for RFC 0020's wide-input rounding cases.
const TWO_80: &str = "1208925819614629174706176";
/// 2^80 - 1.
const TWO_80_MINUS_1: &str = "1208925819614629174706175";

/// One benchmarked transaction inside `Suite::deployments`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MeasuredStep {
    /// Stable identifier for JSON output.
    pub id: &'static str,
    /// Human-readable operation description for Markdown tables.
    pub label: &'static str,
    /// Category grouping.
    pub category: Category,
    /// Zero-based index into `Deployments::steps`.
    pub step_index: usize,
    /// Whether the independent model expects the transaction to succeed (`true`) or revert (`false`).
    pub expected_success: bool,
}

/// The parsed benchmark scenario script together with the subset of steps reported in gas tables.
#[derive(Debug, Clone)]
pub struct Suite {
    /// Rendered multi-contract `SCENARIOS` text.
    pub text: String,
    /// Parsed `Deployments` passed to `evmtest::run_deployments`.
    pub deployments: Deployments,
    /// Measured operations in scenario order.
    pub measured: Vec<MeasuredStep>,
}

/// Builds the canonical RFC 0020 benchmark scenario suite.
///
/// Each RFC 0020 showcase case deploys fresh `X`, `Y` and `P` contracts so every case starts independently with
/// the exact reserves, balances and exact-input trader approval stated in RFC 0020.
pub fn suite() -> Suite {
    let mut b = SuiteBuilder::new();
    b.comment("RFC 0020: equivalent-work benchmark scenarios for the Rattle pool and tokens vs Solidity references.");
    for (name, addr) in ACCOUNTS {
        b.header(format!("account {name} {addr}"));
    }
    b.header(format!("contract X {SET_TOKEN}"));
    b.header(format!("contract Y {SET_TOKEN_ALT}"));
    b.header(format!("contract P {SET_POOL}"));

    // Section 1: Deployment, seed (1,000 X, 10,000 Y), RFC 0020 showcase 1 (swapXForY 100 X -> 906 Y),
    // addLiquidity (10 shares -> 11 X, 91 Y), and removeLiquidity (10 shares -> 11 X, 90 Y; final 1,000 shares).
    b.blank();
    b.comment("Case 1: deployment, seed, swapXForY (100 X for min 906 Y), addLiquidity and removeLiquidity.");
    b.measure(
        DEPLOY_TOKEN_X,
        "deploy X (token / ReferenceToken)",
        Category::Deployment,
        true,
        format!("deploy X a a {SUPPLY}"),
    );
    b.measure(
        DEPLOY_TOKEN_Y,
        "deploy Y (token_alt / ReferenceToken)",
        Category::Deployment,
        true,
        format!("deploy Y a a {SUPPLY}"),
    );
    b.measure(DEPLOY_POOL, "deploy P (pool / ReferencePool)", Category::Deployment, true, "deploy P a X Y");
    b.setup(format!("transfer X a b {TRADER_FUNDS}"));
    b.setup(format!("transfer Y a b {TRADER_FUNDS}"));
    b.setup("approve X a P 1000");
    b.setup("approve Y a P 10000");
    b.measure("seed", "seed(1000, 10000)", Category::Deposits, true, "seed P a 1000 10000");
    b.setup("approve X b P 100");
    b.measure("swap_x_for_y", "swapXForY(100, 906) -> 906 Y", Category::Swaps, true, "swap-x-for-y P b 100 906");
    b.setup("approve X b P 11");
    b.setup("approve Y b P 91");
    b.measure(
        "add_liquidity",
        "addLiquidity(10, 11, 91) -> (11 X, 91 Y)",
        Category::Deposits,
        true,
        "add-liquidity P b 10 11 91",
    );
    b.measure(
        "remove_liquidity_partial",
        "removeLiquidity(10, 11, 90) -> (11 X, 90 Y)",
        Category::Withdrawals,
        true,
        "remove-liquidity P b 10 11 90",
    );
    b.measure(
        "remove_liquidity_final",
        "removeLiquidity(1000, 1100, 9095) -> (1100 X, 9095 Y)",
        Category::Withdrawals,
        true,
        "remove-liquidity P a 1000 1100 9095",
    );

    // Section 2: RFC 0020 showcase 2 — raise minOut to 907 Y (reverts, state and 100 X allowance intact).
    b.blank();
    b.comment("Case 2: swapXForY reverts when minOut is raised to 907 Y.");
    b.fresh_seeded_pool("1000", "10000");
    b.setup("approve X b P 100");
    b.measure(
        "revert_min_out",
        "swapXForY(100, 907) [revert: minOut]",
        Category::Reverts,
        false,
        "swap-x-for-y P b 100 907",
    );

    // Section 3: RFC 0020 showcase 3 — approve only 99 X (reverts, state and 99 X allowance intact).
    b.blank();
    b.comment("Case 3: swapXForY reverts when trader approves only 99 X.");
    b.fresh_seeded_pool("1000", "10000");
    b.setup("approve X b P 99");
    b.measure(
        "revert_allowance",
        "swapXForY(100, 906) with 99 X approved [revert: allowance]",
        Category::Reverts,
        false,
        "swap-x-for-y P b 100 906",
    );

    // Section 4: RFC 0020 showcase 4 — swapYForX 100 Y for min 9 X (returns 9, reserves 991/10100).
    b.blank();
    b.comment("Case 4: swapYForX (100 Y for min 9 X).");
    b.fresh_seeded_pool("1000", "10000");
    b.setup("approve Y b P 100");
    b.measure("swap_y_for_x", "swapYForX(100, 9) -> 9 X", Category::Swaps, true, "swap-y-for-x P b 100 9");

    // Section 5: RFC 0020 showcase 5 — 2^80 X and 1,997 Y reserves, supply 2^80 X -> 997 Y.
    b.blank();
    b.comment("Case 5: wide swap with 2^80 X and 1,997 Y reserves, supplying 2^80 X -> 997 Y.");
    b.fresh_seeded_pool(TWO_80, "1997");
    b.setup(format!("approve X b P {TWO_80}"));
    b.measure(
        "swap_wide_exact",
        "swapXForY(2^80, 997) -> 997 Y",
        Category::Swaps,
        true,
        format!("swap-x-for-y P b {TWO_80} 997"),
    );

    // Section 6: RFC 0020 showcase 6 — 2^80 X and 1,997 Y reserves, supply 2^80 - 1 X -> 996 Y.
    b.blank();
    b.comment("Case 6: wide swap with 2^80 X and 1,997 Y reserves, supplying 2^80 - 1 X -> 996 Y.");
    b.fresh_seeded_pool(TWO_80, "1997");
    b.setup(format!("approve X b P {TWO_80_MINUS_1}"));
    b.measure(
        "swap_wide_minus_one",
        "swapXForY(2^80 - 1, 996) -> 996 Y",
        Category::Swaps,
        true,
        format!("swap-x-for-y P b {TWO_80_MINUS_1} 996"),
    );

    // Section 7: RFC 0020 showcase 7 — 1 Y into (1,000, 10,000) rounds to 0 and reverts.
    b.blank();
    b.comment("Case 7: swapYForX with 1 Y rounds to 0 and reverts.");
    b.fresh_seeded_pool("1000", "10000");
    b.setup("approve Y b P 1");
    b.measure(
        "revert_zero_out",
        "swapYForX(1, 0) [revert: zero output]",
        Category::Reverts,
        false,
        "swap-y-for-x P b 1 0",
    );

    // Section 8: Standalone ERC-20 transfer, approve and transferFrom on both token X and token Y.
    b.blank();
    b.comment("Case 8: standalone ERC-20 transfer, approve and transferFrom on X and Y.");
    b.setup(format!("deploy X a a {SUPPLY}"));
    b.setup(format!("deploy Y a a {SUPPLY}"));
    b.measure("token_x_transfer", "X.transfer(b, 1000)", Category::Transfers, true, "transfer X a b 1000");
    b.measure("token_x_approve", "X.approve(c, 500)", Category::Transfers, true, "approve X b c 500");
    b.measure(
        "token_x_transfer_from",
        "X.transferFrom(b, a, 250)",
        Category::Transfers,
        true,
        "transfer-from X c b a 250",
    );
    b.measure("token_y_transfer", "Y.transfer(b, 1000)", Category::Transfers, true, "transfer Y a b 1000");
    b.measure("token_y_approve", "Y.approve(c, 500)", Category::Transfers, true, "approve Y b c 500");
    b.measure(
        "token_y_transfer_from",
        "Y.transferFrom(b, a, 250)",
        Category::Transfers,
        true,
        "transfer-from Y c b a 250",
    );

    b.finish()
}

struct SuiteBuilder {
    lines: Vec<String>,
    step_count: usize,
    measured: Vec<MeasuredStep>,
}

impl SuiteBuilder {
    fn new() -> Self {
        Self { lines: vec![], step_count: 0, measured: vec![] }
    }

    fn blank(&mut self) {
        self.lines.push(String::new());
    }

    fn comment(&mut self, text: &str) {
        self.lines.push(format!("# {text}"));
    }

    fn header(&mut self, line: impl Into<String>) {
        self.lines.push(line.into());
    }

    fn setup(&mut self, line: impl Into<String>) {
        self.lines.push(line.into());
        self.step_count += 1;
    }

    fn measure(
        &mut self,
        id: &'static str,
        label: &'static str,
        category: Category,
        expected_success: bool,
        line: impl Into<String>,
    ) {
        self.measured.push(MeasuredStep { id, label, category, step_index: self.step_count, expected_success });
        self.lines.push(line.into());
        self.step_count += 1;
    }

    /// Deploys fresh `X`, `Y` and `P`, funds trader `b`, and has LP `a` seed `(x, y)` with exact approvals.
    fn fresh_seeded_pool(&mut self, x: &str, y: &str) {
        self.setup(format!("deploy X a a {SUPPLY}"));
        self.setup(format!("deploy Y a a {SUPPLY}"));
        self.setup("deploy P a X Y");
        self.setup(format!("transfer X a b {TRADER_FUNDS}"));
        self.setup(format!("transfer Y a b {TRADER_FUNDS}"));
        self.setup(format!("approve X a P {x}"));
        self.setup(format!("approve Y a P {y}"));
        self.setup(format!("seed P a {x} {y}"));
    }

    fn finish(self) -> Suite {
        let text = self.lines.join("\n") + "\n";
        let deployments = Deployments::parse(&text).expect("benchmark suite parses as Deployments");
        assert_eq!(deployments.steps.len(), self.step_count, "step count matches parsed Deployments");
        Suite { text, deployments, measured: self.measured }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use num_bigint::BigUint;

    use crate::address::Address;
    use crate::codegen::abi::keccak256;
    use crate::oracle::world::{Kind, Outcome, World};
    use crate::oracle::{ExpectedLog, Oracle};
    use crate::scenarios::LineKind;
    use crate::word::to_word;

    use super::super::{POOL_ORACLE, TOKEN_ALT_ORACLE, TOKEN_ORACLE};
    use super::*;

    struct StepSnapshot {
        outcome: Option<Outcome>,
        world: World,
        current: BTreeMap<String, Address>,
    }

    fn drive_suite(s: &Suite) -> Vec<StepSnapshot> {
        let kinds = BTreeMap::from([
            (SET_POOL, Kind::of(&Oracle::parse(POOL_ORACLE).unwrap()).unwrap()),
            (SET_TOKEN, Kind::of(&Oracle::parse(TOKEN_ORACLE).unwrap()).unwrap()),
            (SET_TOKEN_ALT, Kind::of(&Oracle::parse(TOKEN_ALT_ORACLE).unwrap()).unwrap()),
        ]);

        let mut world = World::default();
        let mut current: BTreeMap<String, Address> = BTreeMap::new();
        let mut created = 0u8;
        let mut outcomes = Vec::with_capacity(s.deployments.steps.len());

        for line in &s.deployments.steps {
            let lookup = |name: &str| current.get(name).copied();
            let outcome = match &line.kind {
                LineKind::Deploy(creation) => {
                    let kind = kinds[s.deployments.set(&line.contract).unwrap()];
                    let args = s.deployments.creation_args(creation, kind.constructor(), &lookup).unwrap();
                    let at = Address([0x40 + created; 20]);
                    world.deploy(kind, at, &args, line.value).map(|(next, out)| {
                        created += 1;
                        world = next;
                        current.insert(line.contract.clone(), at);
                        out
                    })
                }
                LineKind::Call(words) => {
                    let action = s.deployments.action(words, &lookup).unwrap();
                    let to = current[&line.contract];
                    world.call(to, line.sender, &action, line.value).unwrap().map(|(next, out)| {
                        world = next;
                        out
                    })
                }
            };
            world.invariant().unwrap_or_else(|e| panic!("invariant failed after `{}`: {e}", line.text));
            outcomes.push(StepSnapshot { outcome, world: world.clone(), current: current.clone() });
        }
        outcomes
    }

    fn words(values: &[u64]) -> Vec<u8> {
        values.iter().flat_map(|v| to_word(&BigUint::from(*v))).collect()
    }

    fn transfer_log(emitter: Address, from: Address, to: Address, value: u64) -> (Address, ExpectedLog) {
        let topics = vec![keccak256(b"Transfer(address,address,uint256)"), from.word(), to.word()];
        (emitter, ExpectedLog { topics, data: to_word(&BigUint::from(value)).to_vec() })
    }

    /// Runs the entire benchmark suite through `oracle::world::World` alone and verifies every RFC 0020
    /// showcase table outcome, state transition, log order and exact allowance exhaustion.
    #[test]
    fn benchmark_suite_matches_every_rfc_0020_case_in_world_model() {
        let s = suite();
        let outcomes = drive_suite(&s);

        let by_id = |id: &str| -> (usize, &StepSnapshot) {
            let m = s.measured.iter().find(|m| m.id == id).unwrap_or_else(|| panic!("no measured step `{id}`"));
            assert_eq!(outcomes[m.step_index].outcome.is_some(), m.expected_success, "{id}");
            (m.step_index, &outcomes[m.step_index])
        };

        let trader = Address::parse(ACCOUNTS[1].1).unwrap();

        // Case 1: swapXForY 100 X for min 906 Y.
        let (idx, snap) = by_id("swap_x_for_y");
        let out = snap.outcome.as_ref().unwrap();
        let (x, y, p) = (snap.current["X"], snap.current["Y"], snap.current["P"]);
        assert_eq!(out.output, words(&[906]));
        assert_eq!(snap.world.pool(&p).unwrap().reserves(), (BigUint::from(1100u32), BigUint::from(9094u32)));
        assert_eq!(snap.world.ledger(&x).unwrap().allowance(trader, p), BigUint::ZERO, "exact X allowance exhausted");
        let prev = &outcomes[idx - 1].world;
        assert_eq!(
            snap.world.ledger(&x).unwrap().balance_of(trader),
            prev.ledger(&x).unwrap().balance_of(trader) - 100u32
        );
        assert_eq!(
            snap.world.ledger(&y).unwrap().balance_of(trader),
            prev.ledger(&y).unwrap().balance_of(trader) + 906u32
        );
        let swap_log = ExpectedLog {
            topics: vec![keccak256(b"Swap(address,uint256,uint256,bool)"), trader.word()],
            data: words(&[100, 906, 1]),
        };
        assert_eq!(out.logs, vec![transfer_log(x, trader, p, 100), transfer_log(y, p, trader, 906), (p, swap_log)]);

        // Case 2 & 3: revert_min_out and revert_allowance preserve all 3 contracts including allowance.
        for (id, want_allowance) in [("revert_min_out", 100u32), ("revert_allowance", 99u32)] {
            let (idx, snap) = by_id(id);
            assert!(snap.outcome.is_none());
            assert_eq!(snap.world, outcomes[idx - 1].world, "{id} leaves all three contracts unchanged");
            assert_eq!(
                snap.world.ledger(&snap.current["X"]).unwrap().allowance(trader, snap.current["P"]),
                BigUint::from(want_allowance)
            );
        }

        // Case 4: swapYForX 100 Y for min 9 X.
        let (_, snap) = by_id("swap_y_for_x");
        let out = snap.outcome.as_ref().unwrap();
        let (x, y, p) = (snap.current["X"], snap.current["Y"], snap.current["P"]);
        assert_eq!(out.output, words(&[9]));
        assert_eq!(snap.world.pool(&p).unwrap().reserves(), (BigUint::from(991u32), BigUint::from(10100u32)));
        assert_eq!(snap.world.ledger(&y).unwrap().allowance(trader, p), BigUint::ZERO, "exact Y allowance exhausted");
        let swap_log = ExpectedLog {
            topics: vec![keccak256(b"Swap(address,uint256,uint256,bool)"), trader.word()],
            data: words(&[100, 9, 0]),
        };
        assert_eq!(out.logs, vec![transfer_log(y, trader, p, 100), transfer_log(x, p, trader, 9), (p, swap_log)]);

        // Cases 5 & 6: wide-input rounding boundaries.
        assert_eq!(by_id("swap_wide_exact").1.outcome.as_ref().unwrap().output, words(&[997]));
        assert_eq!(by_id("swap_wide_minus_one").1.outcome.as_ref().unwrap().output, words(&[996]));

        // Case 7: 1 Y rounds to 0 and reverts.
        let (idx, snap) = by_id("revert_zero_out");
        assert!(snap.outcome.is_none());
        assert_eq!(snap.world, outcomes[idx - 1].world);

        // Deposits and withdrawals.
        assert_eq!(by_id("seed").1.outcome.as_ref().unwrap().output, words(&[1000]));
        assert_eq!(by_id("add_liquidity").1.outcome.as_ref().unwrap().output, words(&[11, 91]));
        assert_eq!(by_id("remove_liquidity_partial").1.outcome.as_ref().unwrap().output, words(&[11, 90]));
        assert_eq!(by_id("remove_liquidity_final").1.outcome.as_ref().unwrap().output, words(&[1100, 9095]));

        // Every category is represented.
        for category in Category::ALL {
            assert!(s.measured.iter().any(|m| m.category == category), "missing category {category:?}");
        }
    }
}
