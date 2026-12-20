#!/bin/bash
# RFC 0017: run the wave's checks on one revision and record what each layer showed, with artifact digests.
#
#   eval "$(scripts/setup-toolchain.sh --env)"
#   scripts/evidence-report.sh OUT [--failure-cases]
#
# OUT must not exist. The script builds and tests every example with Rattle into OUT/artifacts, runs the
# translator suites, the ignored Anvil suites and the Lean checks, and writes OUT/summary.tsv (one line per
# check), OUT/digests.tsv (the SHA-256 of every published artifact) and OUT/logs/. With --failure-cases it also
# runs scripts/failure-cases.sh, which clears rattle/scratch/ and .toolchain/failure-cases/ and briefly
# replaces rattle/COMPILER_HASH; run it alone in its checkout. A failed check is recorded and the script
# continues, then exits nonzero.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 1

die() {
  echo "error: $*" >&2
  exit 1
}
[ $# -ge 1 ] || die "usage: scripts/evidence-report.sh OUT [--failure-cases]"
out=$1
failure_cases=false
[ "${2-}" = --failure-cases ] && failure_cases=true
[ ! -e "$out" ] || die "$out already exists"
mkdir -p "$out/artifacts" "$out/logs" "$out/lean" || exit 1
out=$(cd "$out" && pwd)
logs=$out/logs
summary=$out/summary.tsv
bin=$root/target/debug/rattle-evm
failed=0

examples=(counter add_two steps stored_counter stored_add_two caller_a caller_b quote quote_alt
  balance_math balance_math_alt ledger ledger_alt token token_alt word_math word_math_alt
  managed_token managed_token_alt)

# record NAME STATUS DETAIL: one line of summary.tsv.
record() {
  printf '%s\t%s\t%s\n' "$1" "$2" "$3" >> "$summary"
  [ "$2" = pass ] || failed=$((failed + 1))
  printf '%-40s %s  %s\n' "$1" "$2" "$3"
}

# check NAME COMMAND...: runs the command with its output in logs/NAME.txt and records its exit status.
check() {
  local name=$1
  shift
  if "$@" > "$logs/$name.txt" 2>&1; then
    record "$name" pass "$(tail -1 "$logs/$name.txt" | cut -c1-200)"
  else
    record "$name" fail "exit $?: $(tail -1 "$logs/$name.txt" | cut -c1-200)"
  fi
}

printf 'check\tstatus\tdetail\n' > "$summary"
{
  echo "revision $(git rev-parse HEAD)"
  echo "dirty $(git status --porcelain | wc -l) paths"
  echo "rattle $(git -C vendor/rattle rev-parse HEAD)"
  echo "compiler_hash $(cat rattle/COMPILER_HASH)"
  echo "lean $(cat verification/lean-toolchain)"
  echo "date $(date -u +%Y-%m-%dT%H:%M:%SZ)"
} > "$out/revision.txt"

cargo build --locked --quiet || die "cargo build failed"
check doctor "$bin" doctor

# 1. Rattle source and guard proofs, the host run where one exists, and the EVM matrix on Anvil.
for e in "${examples[@]}"; do
  check "test-$e" "$bin" test "rattle/examples/$e" --out "$out/artifacts"
done

# 2. The translator without Rattle, and the ignored suites with solc and Anvil.
check cargo-fmt cargo fmt --all -- --check
check cargo-clippy cargo clippy --locked --all-targets -- -D warnings
check cargo-test cargo test --locked
check cargo-test-ignored cargo test --locked -- --ignored
check shellcheck shellcheck scripts/*.sh verification/*.sh

# 3. Lean: the RFC 0005 theorems on translated and on proved runtimes, and the negative controls.
translated=$out/translated
mkdir -p "$translated"
check translate-counter "$bin" translate tests/fixtures/real-counter.txt --out "$translated"
check translate-add_two "$bin" translate tests/fixtures/add_two.txt --out "$translated"
check lean-translated-counter verification/check.sh "$translated/counter" --clean --out "$out/lean/translated-counter"
check lean-translated-add_two verification/check.sh "$translated/add_two" --out "$out/lean/translated-add_two"
check lean-proved-counter verification/check.sh "$out/artifacts/counter" --out "$out/lean/proved-counter"
check lean-proved-add_two verification/check.sh "$out/artifacts/add_two" --out "$out/lean/proved-add_two"
check lean-mutants verification/mutants.sh "$translated/counter" "$translated/add_two"

# 4. Rejections: broken inputs, substituted MIR and declarations. Optional; see the header.
if $failure_cases; then
  check failure-cases scripts/failure-cases.sh
  git diff --quiet rattle/COMPILER_HASH || record compiler-pin-restored fail "rattle/COMPILER_HASH differs"
fi

# The digests of everything each build published.
printf 'example\tfile\tsha256\n' > "$out/digests.tsv"
for e in "${examples[@]}"; do
  dir=$out/artifacts/$e
  [ -d "$dir" ] || continue
  for f in "$dir"/*; do
    printf '%s\t%s\t%s\n' "$e" "$(basename "$f")" "$(sha256sum < "$f" | cut -d' ' -f1)"
  done >> "$out/digests.tsv"
done

echo "checks failed: $failed"
echo "report: $out"
exit $((failed > 0))
