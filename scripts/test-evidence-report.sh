#!/bin/bash
# RFC 0020: verify scripts/evidence-report.sh gating, skip/only handling, metadata capture and CLI guards.
#
#   scripts/test-evidence-report.sh
#
# Exercises five scenarios against scripts/evidence-report.sh in a disposable temp directory:
#   1. `--only cargo-fmt` passes `cargo-fmt`, skips all other required checks, populates `report.json`,
#      `summary.tsv`, `timings.tsv`, `revision.txt`, `tools.txt` and `hardware.txt`, sets `verdict == "fail"`
#      because required checks were skipped, and exits nonzero. The skipped required checks include RFC 0025's
#      optimized-profile checks, and the report carries their (empty) optimized digest tables.
#   2. `--only cargo-fmt --skip cargo-fmt:custom-maintenance` skips `cargo-fmt` with the custom reason,
#      `--skip cargo-fmt` and `--skip cargo-fmt:` fall back to the default reason, each recording it in
#      `report.json`'s `skips` array and `logs/cargo-fmt.txt`, setting `verdict == "fail"`, and exiting nonzero.
#   3. Deliberate failure (`--only build-json-binding` with no built artifacts) records `build-json-binding`
#      as `fail` with a non-empty log, sets `verdict == "fail"` and `counts.failed >= 1`, and exits nonzero.
#   4. Invalid or malformed filters (`--skip nonexistent-check`, `--only nonexistent-check`, `--skip 'bad[0]'`,
#      `--only 'bad[0]'`), an existing `OUT` directory, and an unignored `OUT` path inside the checkout all
#      fail nonzero without creating bogus reports.
#   5. scripts/benchmark-report.jq accepts two equal benchmark reports with a met and a missed row, and refuses each
#      change that hides something: another gas in the second run, a row that has no gas or did unequal work, a verdict
#      or `all_met` that disagrees with the gas, and kinds of work that do not add up to the receipt.
#
# Prints `PASS <case>` for each passing case and `test-evidence-report: ok` on success. On failure it prints
# `FAIL <case>: <reason>` and exits 1; for example:
#   FAIL only-cargo-fmt: report.json verdict was "pass", expected "fail"
# Fix the gating or metadata emission in `scripts/evidence-report.sh` so every skipped or failed required
# check forces `verdict == "fail"` and a nonzero exit status, then re-run `scripts/test-evidence-report.sh`.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd -P)
cd "$root"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
failures=0

pass() {
  echo "PASS $1"
}

fail() {
  echo "FAIL $1: $2" >&2
  failures=$((failures + 1))
}

run_expect_nonzero() {
  local label=$1 log=$2
  shift 2
  local status=0
  "$@" > "$log" 2>&1 || status=$?
  if [ "$status" -eq 0 ]; then
    fail "$label" "command exited 0, expected nonzero"
    return 1
  fi
  return 0
}

# 1. Passing single check via --only must still fail overall verdict because other required checks are skipped.
out1=$work/only-cargo-fmt
if run_expect_nonzero "only-cargo-fmt" "$work/only-cargo-fmt.log" \
  scripts/evidence-report.sh "$out1" --only cargo-fmt; then
  for f in report.json summary.tsv timings.tsv revision.txt tools.txt hardware.txt digests.tsv digests-optimized.tsv \
    bytes-optimized.tsv logs/cargo-fmt.txt; do
    if [ ! -f "$out1/$f" ]; then
      fail "only-cargo-fmt" "missing expected output file $f"
    fi
  done
  if jq -e '
    .schema == "barchan.evidence/1" and
    .verdict == "fail" and
    .counts.passed == 1 and
    .counts.failed == 0 and
    .counts.skipped_required > 0 and
    .counts.skipped == .counts.skipped_required and
    .counts.total == (.counts.passed + .counts.failed + .counts.skipped) and
    (.skips | length) == .counts.skipped and
    (.results[] | select(.check == "cargo-fmt") | .status == "pass" and .category == "translator" and .required == true) and
    (.revision.commit | length) == 40 and
    (.revision.date | length) > 0 and
    (.tools.rustc | length) > 0 and
    (.tools.cargo | length) > 0 and
    (.tools.jq | length) > 0 and
    (.hardware.os_kernel | length) > 0 and
    (.hardware.cpu_cores | type == "number") and
    (.hardware.mem_total_kib | type == "number") and
    (.cache_state.lake_build_existed | type == "boolean") and
    (.timing_summary | keys | sort) == ["compiler", "evm", "proof", "translator"] and
    (.timing_summary.translator.checks > 0) and
    (.benchmarks.run1_json == "benchmarks/run1.json") and
    (.benchmarks.run1_markdown == "benchmarks/run1.md") and
    (.benchmarks.optimized_run1_json == "benchmarks/optimized-run1.json") and
    (.benchmarks.optimized_run1_markdown == "benchmarks/optimized-run1.md") and
    (.benchmarks.optimized_run1_markdown_present == false) and
    (.benchmarks.optimized_run2_json == "benchmarks/optimized-run2.json") and
    (.artifacts_optimized == []) and
    (.bytes_optimized == []) and
    ([.skips[] | select(.required) | .check] as $s |
      ["test-optimized-counter", "test-optimized-pool", "benchmark-optimized-run-1",
       "benchmark-optimized-reproducibility", "lean-proved-counter-optimized",
       "lean-proved-add_two-optimized", "opt-mutants"] | all(. as $c | $s | index($c) != null))
  ' "$out1/report.json" > /dev/null; then
    pass "only-cargo-fmt: passed cargo-fmt, skipped other required checks, verdict=fail and exited nonzero"
  else
    fail "only-cargo-fmt" "report.json failed schema/content assertions: $(cat "$out1/report.json")"
  fi
fi

# 2. Custom --skip CHECK:REASON, default --skip CHECK and empty --skip CHECK: reasons.
out2=$work/skip-with-reason
if run_expect_nonzero "skip-with-reason" "$work/skip-with-reason.log" \
  scripts/evidence-report.sh "$out2" --only cargo-fmt --skip "cargo-fmt:custom maintenance reason"; then
  if jq -e '
    .verdict == "fail" and
    .counts.passed == 0 and
    .counts.failed == 0 and
    .counts.skipped_required == .counts.total and
    (.skips[] | select(.check == "cargo-fmt") | .required == true and .reason == "custom maintenance reason")
  ' "$out2/report.json" > /dev/null &&
    grep -q 'SKIPPED: custom maintenance reason' "$out2/logs/cargo-fmt.txt"; then
    pass "skip-with-reason: recorded custom skip reason and exited nonzero"
  else
    fail "skip-with-reason" "custom skip reason not recorded properly"
  fi
fi

out2b=$work/skip-default-reason
if run_expect_nonzero "skip-default-reason" "$work/skip-default-reason.log" \
  scripts/evidence-report.sh "$out2b" --only cargo-fmt --skip cargo-fmt; then
  if jq -e '
    .verdict == "fail" and
    .counts.passed == 0 and
    .counts.failed == 0 and
    .counts.skipped_required == .counts.total and
    (.skips[] | select(.check == "cargo-fmt") | .required == true and .reason == "skipped by --skip")
  ' "$out2b/report.json" > /dev/null &&
    grep -q 'SKIPPED: skipped by --skip' "$out2b/logs/cargo-fmt.txt"; then
    pass "skip-default-reason: recorded default skip reason without :REASON and exited nonzero"
  else
    fail "skip-default-reason" "default skip reason not recorded properly"
  fi
fi

out2c=$work/skip-empty-reason
if run_expect_nonzero "skip-empty-reason" "$work/skip-empty-reason.log" \
  scripts/evidence-report.sh "$out2c" --only cargo-fmt --skip cargo-fmt:; then
  if jq -e '
    .verdict == "fail" and
    .counts.passed == 0 and
    .counts.failed == 0 and
    .counts.skipped_required == .counts.total and
    (.skips[] | select(.check == "cargo-fmt") | .required == true and .reason == "skipped by --skip")
  ' "$out2c/report.json" > /dev/null &&
    grep -q 'SKIPPED: skipped by --skip' "$out2c/logs/cargo-fmt.txt"; then
    pass "skip-empty-reason: fell back to default skip reason for empty reason and exited nonzero"
  else
    fail "skip-empty-reason" "empty skip reason fallback not recorded properly"
  fi
fi

# 3. Deliberate check failure (--only build-json-binding with no built artifacts).
out3=$work/deliberate-failure
if run_expect_nonzero "deliberate-failure" "$work/deliberate-failure.log" \
  scripts/evidence-report.sh "$out3" --only build-json-binding; then
  if jq -e '
    .schema == "barchan.evidence/1" and
    .verdict == "fail" and
    .counts.failed >= 1 and
    (.results[] | select(.check == "build-json-binding") | .status == "fail" and .category == "compiler" and .required == true)
  ' "$out3/report.json" > /dev/null &&
    [ -s "$out3/logs/build-json-binding.txt" ]; then
    pass "deliberate-failure: build-json-binding failed with non-empty log, verdict=fail and exited nonzero"
  else
    fail "deliberate-failure" "build-json-binding failure not recorded properly"
  fi
fi

# 4a. Unknown check names in --skip and --only must fail nonzero.
if run_expect_nonzero "invalid-skip" "$work/invalid-skip.log" \
  scripts/evidence-report.sh "$work/bad-skip" --skip nonexistent-check; then
  if grep -q 'nonexistent-check' "$work/invalid-skip.log" && [ ! -e "$work/bad-skip" ]; then
    pass "invalid-skip: rejected --skip nonexistent-check"
  else
    fail "invalid-skip" "did not mention nonexistent-check or created output dir"
  fi
fi

if run_expect_nonzero "invalid-only" "$work/invalid-only.log" \
  scripts/evidence-report.sh "$work/bad-only" --only nonexistent-check; then
  if grep -q 'nonexistent-check' "$work/invalid-only.log" && [ ! -e "$work/bad-only" ]; then
    pass "invalid-only: rejected --only nonexistent-check"
  else
    fail "invalid-only" "did not mention nonexistent-check or created output dir"
  fi
fi

# 4a-malformed. Malformed check names (e.g. associative array syntax) must be rejected cleanly before indexing.
if run_expect_nonzero "malformed-skip" "$work/malformed-skip.log" \
  scripts/evidence-report.sh "$work/bad-malformed-skip" --skip 'bad[0]'; then
  if grep -q 'invalid check name' "$work/malformed-skip.log" && [ ! -e "$work/bad-malformed-skip" ]; then
    pass "malformed-skip: rejected --skip 'bad[0]'"
  else
    fail "malformed-skip" "did not reject malformed --skip cleanly or created output dir: $(cat "$work/malformed-skip.log")"
  fi
fi

if run_expect_nonzero "malformed-only" "$work/malformed-only.log" \
  scripts/evidence-report.sh "$work/bad-malformed-only" --only 'bad[0]'; then
  if grep -q 'invalid check name' "$work/malformed-only.log" && [ ! -e "$work/bad-malformed-only" ]; then
    pass "malformed-only: rejected --only 'bad[0]'"
  else
    fail "malformed-only" "did not reject malformed --only cleanly or created output dir: $(cat "$work/malformed-only.log")"
  fi
fi

# 4b. Refuses an existing OUT directory.
existing=$work/existing-out
mkdir -p "$existing"
if run_expect_nonzero "existing-out" "$work/existing-out.log" \
  scripts/evidence-report.sh "$existing" --only cargo-fmt; then
  if grep -q 'already exists' "$work/existing-out.log"; then
    pass "existing-out: refused existing OUT directory"
  else
    fail "existing-out" "unexpected error output: $(cat "$work/existing-out.log")"
  fi
fi

# 4c. Refuses an unignored OUT path inside the checkout.
unignored=$root/evidence-report-unignored-test-$$
if [ -e "$unignored" ]; then
  fail "unignored-out" "probe path $unignored unexpectedly already exists"
elif run_expect_nonzero "unignored-out" "$work/unignored-out.log" \
  scripts/evidence-report.sh "$unignored" --only cargo-fmt; then
  if grep -q 'not ignored by Git' "$work/unignored-out.log" && [ ! -e "$unignored" ]; then
    pass "unignored-out: refused unignored OUT inside checkout"
  else
    rm -rf "$unignored"
    fail "unignored-out" "unexpected error or created $unignored: $(cat "$work/unignored-out.log")"
  fi
fi

# 5. The gate on two benchmark reports.
jq -n '
  def row($id; $barchan; $verdict): {
    id: $id, scope: "whole", verdict: $verdict, gas: { barchan: $barchan, solidity: 100 },
    refund: { barchan: 5, solidity: 5 },
    by_work: { barchan: { calls: 5, storage: $barchan }, solidity: { calls: 105 } } };
  { equivalence: { addresses_matched: true, calldata_matched: true, outcomes_matched: true, storage_matched: true,
      model_failures: 0 }, operations: [{}], accesses: [{}] } as $c |
  { schema: "barchan.benchmark/3", toolchain: { profile: "optimized" }, contracts: [{}],
    comparisons: { pool_over_barchan_tokens: $c, full_deployment: $c },
    targets: { all_met: false, mandatory: [row("swap"; 99; "met"), row("deposit"; 101; "missed")],
      failures: [row("refused"; 100; "met")], controls: [row("mint"; 100; "met")] } }' > "$work/run1.json"
# benchmark_gate CASE CAUSE CHANGE [CHANGE2]: apply CHANGE to the first run and CHANGE2, or CHANGE again, to the second.
# Expect the error CAUSE, or none if it is empty.
benchmark_gate() {
  local label="benchmark-gate $1" cause=$2 got
  jq "$3" "$work/run1.json" > "$work/a.json"
  jq "${4-$3}" "$work/run1.json" > "$work/b.json"
  if got=$(jq -n --slurpfile a "$work/a.json" --slurpfile b "$work/b.json" --arg profile optimized \
    -f scripts/benchmark-report.jq 2>&1); then
    if [ -z "$cause" ] && [ "$got" = true ]; then pass "$label"; else fail "$label" "accepted: $got"; fi
  elif [ -n "$cause" ] && [[ $got == *"$cause"* ]]; then
    pass "$label: refused"
  else
    fail "$label" "$got"
  fi
}
benchmark_gate equal "" .
benchmark_gate second-run "the two runs differ" . '.targets.mandatory[0].gas.barchan = 98'
benchmark_gate unequal "rows without gas: swap whole (unequal)" \
  '.targets.mandatory[0] |= (del(.gas) | .verdict = "unequal")'
benchmark_gate unavailable "rows without gas: refused whole (unavailable)" \
  '.targets.failures[0] |= (del(.gas) | .verdict = "unavailable")'
benchmark_gate wrong-verdict "verdicts disagree with the gas: deposit whole (met)" \
  '.targets.mandatory[1].verdict = "met" | .targets.all_met = true'
benchmark_gate wrong-total "all_met disagrees" '.targets.all_met = true'
benchmark_gate wrong-work "do not add up to the receipt: mint whole" '.targets.controls[0].by_work.barchan.calls = 6'

if [ "$failures" -gt 0 ]; then
  echo "test-evidence-report: $failures failure(s)" >&2
  exit 1
fi
echo "test-evidence-report: ok"
