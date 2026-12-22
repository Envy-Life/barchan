//! Canonical RFC 0020 and RFC 0032 multi-contract benchmark scenario suite.

use crate::scenarios::Deployments;

use super::{ACCOUNTS, Category, DEPLOY_POOL, DEPLOY_TOKEN_X, DEPLOY_TOKEN_Y, SET_POOL, SET_TOKEN, SET_TOKEN_ALT};

/// The zero address, which only the rejected approval names.
const ZERO: (&str, &str) = ("zero", "0x0000000000000000000000000000000000000000");

/// Initial token supply (2^113): exceeds the pool cap (2^112 - 1).
const SUPPLY: &str = "10384593717069655257060992658440192";
/// Initial balance transferred to trader `b` (2^81): covers both small swaps and the 2^80 wide-swap cases.
const TRADER_FUNDS: &str = "2417851639229258349412352";
/// 2^80, used for RFC 0020's wide-input rounding cases.
const TWO_80: &str = "1208925819614629174706176";
/// 2^80 - 1.
const TWO_80_MINUS_1: &str = "1208925819614629174706175";
/// 2^80 + 1.
const TWO_80_PLUS_1: &str = "1208925819614629174706177";
/// Pool reserves and swap inputs that no fixture, example or earlier benchmark uses.
const UNSEEN_RESERVES: (&str, &str) = ("7654321", "123456789");
const UNSEEN_X_IN: &str = "31415";
const UNSEEN_Y_IN: &str = "271829";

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
    b.comment("RFC 0020: equivalent-work benchmark scenarios for the Barchan pool and tokens vs Solidity references.");
    for (name, addr) in ACCOUNTS.into_iter().chain([ZERO]) {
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

    // RFC 0032's cases follow RFC 0020's, so the original steps keep their positions and deployed addresses.
    b.blank();
    b.comment("Case 9: both sides of 2^80 in both directions; each pool holds 2^80 of the input token and 1,997 of the other.");
    b.swap_case(
        "swap_wide_plus_one",
        "swapXForY(2^80 + 1, 997) -> 997 Y",
        (TWO_80, "1997"),
        true,
        TWO_80_PLUS_1,
        "997",
    );
    for (id, label, amount, out) in [
        ("swap_y_for_x_wide_minus_one", "swapYForX(2^80 - 1, 996) -> 996 X", TWO_80_MINUS_1, "996"),
        ("swap_y_for_x_wide_exact", "swapYForX(2^80, 997) -> 997 X", TWO_80, "997"),
        ("swap_y_for_x_wide_plus_one", "swapYForX(2^80 + 1, 997) -> 997 X", TWO_80_PLUS_1, "997"),
    ] {
        b.swap_case(id, label, ("1997", TWO_80), false, amount, out);
    }

    b.blank();
    b.comment("Case 10: previously unseen reserves and inputs.");
    let label = "swapXForY(31415, 503114) -> 503114 Y [unseen]";
    b.swap_case("swap_x_for_y_unseen", label, UNSEEN_RESERVES, true, UNSEEN_X_IN, "503114");
    let label = "swapYForX(271829, 16766) -> 16766 X [unseen]";
    b.swap_case("swap_y_for_x_unseen", label, UNSEEN_RESERVES, false, UNSEEN_Y_IN, "16766");

    // The pool's X is contract Y (token_alt) and its Y is contract X (token).
    b.blank();
    b.comment("Case 11: reversed token order: the pool's X is token_alt and its Y is token.");
    b.fresh_pool("deploy P a Y X");
    b.setup("approve Y a P 1000");
    b.setup("approve X a P 10000");
    b.measure("reversed_seed", "seed(1000, 10000) [reversed]", Category::Deposits, true, "seed P a 1000 10000");
    b.setup("approve Y b P 100");
    b.measure(
        "reversed_swap_x_for_y",
        "swapXForY(100, 906) -> 906 [reversed]",
        Category::Swaps,
        true,
        "swap-x-for-y P b 100 906",
    );
    b.setup("approve Y b P 11");
    b.setup("approve X b P 91");
    b.measure(
        "reversed_add_liquidity",
        "addLiquidity(10, 11, 91) -> (11, 91) [reversed]",
        Category::Deposits,
        true,
        "add-liquidity P b 10 11 91",
    );
    b.measure(
        "reversed_remove_liquidity",
        "removeLiquidity(10, 11, 90) -> (11, 90) [reversed]",
        Category::Withdrawals,
        true,
        "remove-liquidity P b 10 11 90",
    );
    b.fresh_pool("deploy P a Y X");
    b.setup("approve Y a P 1000");
    b.setup("approve X a P 10000");
    b.setup("seed P a 1000 10000");
    b.setup("approve X b P 100");
    b.measure(
        "reversed_swap_y_for_x",
        "swapYForX(100, 9) -> 9 [reversed]",
        Category::Swaps,
        true,
        "swap-y-for-x P b 100 9",
    );

    // Each call fails on exactly one bound, and a revert leaves the state for the next.
    b.blank();
    b.comment("Case 12: matched pool failures, each one unit past a bound.");
    b.fresh_seeded_pool("1000", "10000");
    b.setup("approve X b P 10");
    b.setup("approve Y b P 100");
    for (id, label, line) in [
        ("revert_min_out_y_for_x", "swapYForX(100, 10) [revert: minOut]", "swap-y-for-x P b 100 10"),
        ("revert_add_max_x", "addLiquidity(10, 9, 100) [revert: maxX]", "add-liquidity P b 10 9 100"),
        ("revert_add_max_y", "addLiquidity(10, 10, 99) [revert: maxY]", "add-liquidity P b 10 10 99"),
        ("revert_remove_min_x", "removeLiquidity(10, 11, 100) [revert: minX]", "remove-liquidity P a 10 11 100"),
        ("revert_remove_min_y", "removeLiquidity(10, 10, 101) [revert: minY]", "remove-liquidity P a 10 10 101"),
    ] {
        b.measure(id, label, Category::Reverts, false, line);
    }

    b.blank();
    b.comment("Case 13: matched token failures on X and Y.");
    b.setup(format!("deploy X a a {SUPPLY}"));
    b.setup(format!("deploy Y a a {SUPPLY}"));
    for (token, [transfer, transfer_from, approve]) in [
        (
            "X",
            [
                ("revert_token_x_transfer", "X.transfer(a, 1001) [revert: balance]"),
                ("revert_token_x_transfer_from", "X.transferFrom(b, a, 251) [revert: allowance]"),
                ("revert_token_x_approve", "X.approve(0, 500) [revert: zero spender]"),
            ],
        ),
        (
            "Y",
            [
                ("revert_token_y_transfer", "Y.transfer(a, 1001) [revert: balance]"),
                ("revert_token_y_transfer_from", "Y.transferFrom(b, a, 251) [revert: allowance]"),
                ("revert_token_y_approve", "Y.approve(0, 500) [revert: zero spender]"),
            ],
        ),
    ] {
        b.setup(format!("transfer {token} a b 1000"));
        b.setup(format!("approve {token} b c 250"));
        for ((id, label), line) in [
            (transfer, format!("transfer {token} b a 1001")),
            (transfer_from, format!("transfer-from {token} c b a 251")),
            (approve, format!("approve {token} b zero 500")),
        ] {
            b.measure(id, label, Category::Reverts, false, line);
        }
    }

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

    /// Deploys fresh `X` and `Y`, then a pool with `deploy_pool`, and funds trader `b`.
    fn fresh_pool(&mut self, deploy_pool: &str) {
        self.setup(format!("deploy X a a {SUPPLY}"));
        self.setup(format!("deploy Y a a {SUPPLY}"));
        self.setup(deploy_pool);
        self.setup(format!("transfer X a b {TRADER_FUNDS}"));
        self.setup(format!("transfer Y a b {TRADER_FUNDS}"));
    }

    /// Measures one swap by `b` on a fresh pool with these reserves, with exactly `amount` approved.
    fn swap_case(
        &mut self,
        id: &'static str,
        label: &'static str,
        (x, y): (&str, &str),
        x_for_y: bool,
        amount: &str,
        min_out: &str,
    ) {
        self.fresh_seeded_pool(x, y);
        let (token, op) = if x_for_y { ("X", "swap-x-for-y") } else { ("Y", "swap-y-for-x") };
        self.setup(format!("approve {token} b P {amount}"));
        self.measure(id, label, Category::Swaps, true, format!("{op} P b {amount} {min_out}"));
    }

    /// Deploys fresh `X`, `Y` and `P`, funds trader `b`, and has LP `a` seed `(x, y)` with exact approvals.
    fn fresh_seeded_pool(&mut self, x: &str, y: &str) {
        self.fresh_pool("deploy P a X Y");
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

        // RFC 0032's cases, derived by hand from floor(997 d y / (1000 x + 997 d)) for input reserve x, output
        // reserve y and input d. With x = 2^80 and y = 1997, d = 2^80 gives exactly 997, one less falls short of
        // it and one more stays below 998.
        for (id, out) in [
            ("swap_wide_plus_one", 997),
            ("swap_y_for_x_wide_minus_one", 996),
            ("swap_y_for_x_wide_exact", 997),
            ("swap_y_for_x_wide_plus_one", 997),
            ("swap_x_for_y_unseen", 503_114),
            ("swap_y_for_x_unseen", 16_766),
            ("reversed_seed", 1000),
            ("reversed_swap_x_for_y", 906),
            ("reversed_swap_y_for_x", 9),
        ] {
            assert_eq!(by_id(id).1.outcome.as_ref().unwrap().output, words(&[out]), "{id}");
        }
        assert_eq!(by_id("reversed_add_liquidity").1.outcome.as_ref().unwrap().output, words(&[11, 91]));
        assert_eq!(by_id("reversed_remove_liquidity").1.outcome.as_ref().unwrap().output, words(&[11, 90]));

        // A reversed pool takes token_alt (Y) and pays token (X).
        let (_, snap) = by_id("reversed_swap_x_for_y");
        let (x, y, p) = (snap.current["X"], snap.current["Y"], snap.current["P"]);
        assert_eq!((snap.world.pool(&p).unwrap().token_x(), snap.world.pool(&p).unwrap().token_y()), (y, x));
        let logs = &snap.outcome.as_ref().unwrap().logs;
        assert_eq!(logs[..2], [transfer_log(y, trader, p, 100), transfer_log(x, p, trader, 906)]);

        // Every category is represented.
        for category in Category::ALL {
            assert!(s.measured.iter().any(|m| m.category == category), "missing category {category:?}");
        }
    }

    /// The 906 success and the 907 revert start from the same state: the same transactions on fresh contracts
    /// precede each, so their gas differs only by what the call does.
    #[test]
    fn the_906_success_and_907_revert_start_from_equivalent_states() {
        let s = suite();
        let snapshots = drive_suite(&s);
        let start = |id: &str| {
            let at = s.measured.iter().find(|m| m.id == id).unwrap().step_index;
            let from = s.deployments.steps[..at].iter().rposition(|l| l.text.starts_with("deploy X")).unwrap();
            let lines: Vec<&str> = s.deployments.steps[from..at].iter().map(|l| l.text.as_str()).collect();
            let StepSnapshot { world, current, .. } = &snapshots[at - 1];
            let mut parties: Vec<_> =
                ACCOUNTS.iter().map(|(n, a)| ((*n).to_owned(), Address::parse(a).unwrap())).collect();
            parties.extend(current.iter().map(|(n, a)| (n.clone(), *a)));
            let mut state = vec![];
            for (name, at) in current {
                for (what, _, value) in world.positions(at, &parties) {
                    // A stored token address stands for the contract it names.
                    let named = current.iter().find(|(_, a)| BigUint::from_bytes_be(&a.0) == value);
                    state.push((name.clone(), what, named.map_or(value.to_string(), |(n, _)| n.clone())));
                }
            }
            (lines, state)
        };
        assert_eq!(start("swap_x_for_y"), start("revert_min_out"));
        assert_ne!(start("swap_x_for_y"), start("revert_allowance"));
    }

    /// Each matched failure is one unit past a single bound: at the bound, the same call from the same state
    /// succeeds.
    #[test]
    fn each_matched_failure_breaks_exactly_one_bound() {
        let s = suite();
        let snapshots = drive_suite(&s);
        for (id, at_the_bound) in [
            ("revert_min_out", "swap-x-for-y b 100 906"),
            ("revert_min_out_y_for_x", "swap-y-for-x b 100 9"),
            ("revert_add_max_x", "add-liquidity b 10 10 100"),
            ("revert_add_max_y", "add-liquidity b 10 10 100"),
            ("revert_remove_min_x", "remove-liquidity a 10 10 100"),
            ("revert_remove_min_y", "remove-liquidity a 10 10 100"),
            ("revert_token_x_transfer", "transfer b a 1000"),
            ("revert_token_x_transfer_from", "transfer-from c b a 250"),
            ("revert_token_x_approve", "approve b c 500"),
            ("revert_token_y_transfer", "transfer b a 1000"),
            ("revert_token_y_transfer_from", "transfer-from c b a 250"),
            ("revert_token_y_approve", "approve b c 500"),
        ] {
            let m = s.measured.iter().find(|m| m.id == id).unwrap_or_else(|| panic!("no measured step `{id}`"));
            let StepSnapshot { outcome, world, current } = &snapshots[m.step_index];
            assert!(outcome.is_none() && !m.expected_success, "{id} must revert");
            assert_eq!(*world, snapshots[m.step_index - 1].world, "{id} leaves the state unchanged");
            let line = &s.deployments.steps[m.step_index];
            let words: Vec<String> = at_the_bound.split(' ').map(str::to_owned).collect();
            let action = s.deployments.action(&words, &|name| current.get(name).copied()).unwrap();
            let relaxed = world.call(current[&line.contract], line.sender, &action, 0).unwrap();
            assert!(relaxed.is_some(), "{id}: `{at_the_bound}` must succeed");
        }
    }
}
