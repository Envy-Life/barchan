#!/bin/bash
# RFC 0017, RFC 0018 and RFC 0019: run every check on one revision and record what each layer showed, with artifact
# digests.
#
#   eval "$(scripts/setup-toolchain.sh --env)"
#   scripts/evidence-report.sh OUT
#
# OUT must not exist, and must lie outside the checkout unless Git ignores it. The script builds and tests
# every example with Rattle into OUT/artifacts, recording the token deployments in OUT/records, and runs the
# pools' multi-contract SCENARIOS again through test-deployments (RFC 0018). It runs the translator suites, the ignored Anvil suites, the documentation check, every Lean check of
# verification/README.md#commands including token-mutants.sh (about 30 minutes) and pool-mutants.sh, and scripts/failure-cases.sh,
# which clears rattle/scratch/ and .toolchain/failure-cases/, so run it alone in its checkout. It compares the
# regenerated Anvil and replay evidence in OUT/evidence with verification/evidence/. It writes OUT/summary.tsv
# (one line per check, with the counts its log reports and OUT written as `$OUT`), OUT/digests.tsv (the SHA-256
# of every published artifact), OUT/revision.txt and OUT/logs/. A rerun on the same revision differs only in
# the date and in timings, which no file but the logs records. A failed check is recorded and the script
# continues, then exits nonzero.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 1

# shellcheck source=verification/lib.sh
source verification/lib.sh
[ $# -eq 1 ] || die "usage: scripts/evidence-report.sh OUT"
out=$1
out=$(realpath -m -- "$out")
[ ! -e "$out" ] || die "$out already exists"
# Output inside the checkout would count as local changes in revision.txt, and a tracked path could be
# overwritten by a later run.
case $out/ in
  "$root"/*) git check-ignore -q "$out" || die "$out is inside the checkout and not ignored by Git; choose a path outside it" ;;
esac
mkdir -p "$out/artifacts" "$out/logs" "$out/lean" "$out/records" || exit 1
logs=$out/logs
summary=$out/summary.tsv
bin=$root/target/debug/rattle-evm
failed=0

# The token deployments that the Lean replay checks.
recorded=(token token_alt)
# Every crate under rattle/examples/, in name order.
examples=()
for dir in rattle/examples/*/; do
  examples+=("$(basename "$dir")")
done

# record NAME STATUS DETAIL: one line of summary.tsv, with the output root written as `$OUT`.
record() {
  local detail=${3//"$out"/\$OUT}
  printf '%s\t%s\t%s\n' "$1" "$2" "$detail" >> "$summary"
  [ "$2" = pass ] || failed=$((failed + 1))
  printf '%-40s %s  %s\n' "$1" "$2" "$detail"
}

# cargo_totals LOG: the passed and ignored tests over every `test result:` line of a cargo test log.
cargo_totals() {
  awk '/^test result:/ { for (i = 1; i < NF; i++) { if ($(i + 1) ~ /^passed/) p += $i; if ($(i + 1) ~ /^ignored/) g += $i } }
    END { printf "%d passed, %d ignored", p, g }' "$1"
}

# last_line PATTERN LOG: the last line of LOG that matches PATTERN, else its last line.
last_line() {
  { grep -E "$1" "$2" || tail -1 "$2"; } | tail -1 | cut -c1-200
}

# detail NAME LOG: what summary.tsv records of a check's log. The counts the evidence README cites come from here.
detail() {
  case $1 in
    cargo-test | cargo-test-ignored) cargo_totals "$2" ;;
    failure-cases) echo "$(grep -c '^PASS' "$2") PASS, $(grep -c '^FAIL' "$2") FAIL" ;;
    lean-translated-* | lean-proved-*) last_line '^proved:' "$2" ;;
    opcodes) last_line '^agree:' "$2" ;;
    lean-mutants | token-mutants | pool-mutants) echo "$(grep -c '^ok ' "$2") ok, $(grep -c '^FAIL' "$2") FAIL" ;;
    # Cargo's own summary lines (could not compile, build failed, N warnings generated) are not lints.
    cargo-clippy)
      echo "$(grep -E '^(warning|error)(\[|: )' "$2" |
        grep -cvE 'could not compile|build failed|aborting due to|generated [0-9]+ warning') warnings or errors" ;;
    # A pool's test prints one line per artifact set it builds; its own comes last.
    test-* | deployments-*) last_line '^EVM tests:' "$2" ;;
    rustdoc) echo "$(grep -cE '^(warning|error)' "$2") warnings or errors" ;;
    cargo-fmt | shellcheck) if [ -s "$2" ]; then echo "$(wc -l < "$2") lines of output"; else echo "no output"; fi ;;
    *) tail -1 "$2" | cut -c1-200 ;;
  esac
}

# check NAME COMMAND...: runs the command with its output in logs/NAME.txt and records its exit status.
check() {
  local name=$1 status=0
  shift
  "$@" > "$logs/$name.txt" 2>&1 || status=$?
  if [ $status -eq 0 ]; then
    record "$name" pass "$(detail "$name" "$logs/$name.txt")"
  else
    record "$name" fail "exit $status: $(detail "$name" "$logs/$name.txt")"
  fi
}

# build_json_binding: every checked build.json records the verified MIR, the harness theorem and the .rtm.
# shellcheck disable=SC2329 # run through check
build_json_binding() {
  local e sha='^[0-9a-f]{64}$' missing=0
  for e in "${examples[@]}"; do
    jq -e --arg sha "$sha" '(.proof.status == "proved")
      and (.proof.crate.verified_mir.sha256 | test($sha)) and (.proof.crate.verified_mir.target | type == "string")
      and (.proof.crate.harness.sha256 | test($sha)) and (.proof.crate.harness.target | type == "string")
      and (.inputs.crate_mir.sha256 | test($sha))' "$out/artifacts/$e/build.json" > /dev/null ||
      { echo "$e: build.json lacks the verified MIR, harness or .rtm"; missing=$((missing + 1)); }
  done
  echo "$((${#examples[@]} - missing)) of ${#examples[@]} build.json files record the binding"
  [ "$missing" -eq 0 ]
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

# 1. Rattle source and guard proofs, the host run where one exists, and the EVM matrix on Anvil. `test pool`
# builds the tokens it deploys from their own crates into the same root, and deploys the double from Solidity,
# by its SETS file.
for e in "${examples[@]}"; do
  record_args=()
  if [[ " ${recorded[*]} " == *" $e "* ]]; then record_args=(--record "$out/records/$e-deployment.json"); fi
  check "test-$e" "$bin" test "rattle/examples/$e" --out "$out/artifacts" "${record_args[@]}"
done
check build-json-binding build_json_binding

# RFC 0018: the same multi-contract SCENARIOS through test-deployments, from the published pool and token
# directories and the double's Solidity, and once more with the hand-written reference pool in the pool's place.
art=$out/artifacts
tokens=(--set token "$art/token" rattle/examples/token/ORACLE --set token_alt "$art/token_alt" rattle/examples/token_alt/ORACLE
  --solidity-set double tests/fixtures/pool/TokenDouble.sol tests/fixtures/pool/double.ORACLE)
for e in pool pool_alt; do
  check "deployments-$e" "$bin" test-deployments --set "$e" "$art/$e" "rattle/examples/$e/ORACLE" "${tokens[@]}" \
    "rattle/examples/$e/SCENARIOS"
done
check deployments-reference-pool "$bin" test-deployments \
  --solidity-set pool tests/fixtures/pool/ReferencePool.sol rattle/examples/pool/ORACLE "${tokens[@]}" rattle/examples/pool/SCENARIOS

# 2. The translator without Rattle, and the ignored suites with solc and Anvil.
check cargo-fmt cargo fmt --all -- --check
check cargo-clippy cargo clippy --locked --all-targets -- -D warnings
check cargo-test cargo test --locked
check cargo-test-ignored cargo test --locked -- --ignored
check shellcheck shellcheck -x scripts/*.sh verification/*.sh
check rustdoc env RUSTDOCFLAGS="-D warnings" cargo doc --locked --no-deps
check check-docs python3 -I scripts/check-docs.py

# 3. Lean: the RFC 0005 theorems on translated and on proved runtimes.
translated=$out/translated
mkdir -p "$translated"
check translate-counter "$bin" translate tests/fixtures/real-counter.txt --out "$translated"
check translate-add_two "$bin" translate tests/fixtures/add_two.txt --out "$translated"
check lean-translated-counter verification/check.sh "$translated/counter" --clean --out "$out/lean/translated-counter"
check lean-translated-add_two verification/check.sh "$translated/add_two" --out "$out/lean/translated-add_two"
check lean-proved-counter verification/check.sh "$out/artifacts/counter" --out "$out/lean/proved-counter"
check lean-proved-add_two verification/check.sh "$out/artifacts/add_two" --out "$out/lean/proved-add_two"

# 4. Lean, RFC 0008: the Wave 1 runtimes and the token on proved builds, the negative controls for RFC 0005 and
# Wave 1 together, the model against Anvil, the token
# deployments replayed, and the regenerated evidence compared with verification/evidence/.
wave1=(stored_counter stored_add_two caller_a caller_b)
for e in "${wave1[@]}"; do
  check "lean-proved-$e" verification/check.sh "$out/artifacts/$e" --out "$out/lean/proved-$e"
done
check lean-mutants verification/mutants.sh "$translated/counter" "$translated/add_two" \
  "${wave1[@]/#/$out/artifacts/}"
evidence=$out/evidence
mkdir -p "$evidence"
check anvil-counter verification/anvil-compare.sh "$translated/counter" --out "$evidence/anvil-counter" \
  --source tests/fixtures/real-counter.txt
check anvil-add_two verification/anvil-compare.sh "$translated/add_two" --out "$evidence/anvil-add_two" \
  --source tests/fixtures/add_two.txt
for e in "${wave1[@]}"; do
  check "anvil-$e" verification/anvil-compare.sh "$out/artifacts/$e" --out "$evidence/anvil-$e"
done
check opcodes verification/opcodes.sh --out "$evidence/opcodes"
for e in "${recorded[@]}"; do
  check "replay-$e" verification/replay.sh "$out/artifacts/$e" --record "$out/records/$e-deployment.json" \
    --out "$evidence/replay-$e"
done
check lean-proved-token verification/check.sh "$out/artifacts/token" \
  --deployment "$out/records/token-deployment.json" --out "$out/lean/proved-token"
check compare-evidence verification/compare-evidence.sh "$evidence"
check token-mutants verification/token-mutants.sh "$out/artifacts/token" "$out/records/token-deployment.json" \
  "$out/artifacts/token_alt" "$out/records/token_alt-deployment.json"

# 5. Lean, RFC 0018: the swap theorems on the proved pool, and the pool's negative controls.
check lean-proved-pool verification/check.sh "$art/pool" --out "$out/lean/proved-pool"
check pool-mutants verification/pool-mutants.sh "$art/pool" "$art/pool_alt" "$art/token"

# 6. Rejections: broken inputs, substituted MIR and declarations.
check failure-cases scripts/failure-cases.sh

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
