# RFC 0032: what two reports of one `barchan benchmark` command must show. It gives `true`, or fails and names what is
# wrong, as in
#   jq: error (at <unknown>): the optimized report has rows without gas: vault_deposit subject (unequal)
#
#   jq -n --slurpfile a RUN1.json --slurpfile b RUN2.json --arg profile optimized -f scripts/benchmark-report.jq
#
# A row that is `missed` does not fail here. `tests/benchmark.rs` fails if a mandatory row misses its target.
def require(holds; what): if holds then . else error(what) end;
def names: map("\(.id) \(.scope) (\(.verdict))") | join(", ");
def total: [.[]] | add;

$a[0]
| require(. == $b[0]; "the two runs differ")
| require(.schema == "barchan.benchmark/3"; "the schema is \(.schema)")
| require(.toolchain.profile == $profile; "the profile is \(.toolchain.profile), not \($profile)")
| require(.contracts | length > 0; "no contracts")
| require([.comparisons.pool_over_barchan_tokens, .comparisons.full_deployment] | all(
    (.equivalence | .addresses_matched and .calldata_matched and .outcomes_matched and .storage_matched and .model_failures == 0)
    and (.operations | length > 0) and (.accesses | length > 0)); "a comparison is empty or not equivalent")
| .targets as $t
| ($t.mandatory + $t.failures + $t.controls) as $rows
| require([$t.mandatory, $t.failures, $t.controls] | all(length > 0); "a list of rows is empty")
| require($t.all_met == ($t.mandatory | all(.verdict == "met")); "all_met disagrees with the mandatory rows")
| [$rows[] | select(.gas == null or .verdict == "unavailable" or .verdict == "unequal")] as $without
| require($without == []; "the \($profile) report has rows without gas: \($without | names)")
| [$rows[] | select(.verdict != (
    if $profile != "optimized" then "unscored" elif .gas.barchan <= .gas.solidity then "met" else "missed" end))] as $wrong
| require($wrong == []; "verdicts disagree with the gas: \($wrong | names)")
| [$rows[] | select((.by_work.barchan | total) - .refund.barchan != .gas.barchan
    or (.by_work.solidity | total) - .refund.solidity != .gas.solidity)] as $unsummed
| require($unsummed == []; "the kinds of work do not add up to the receipt: \($unsummed | names)")
| true
