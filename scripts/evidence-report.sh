#!/bin/bash
# RFC 0017–0027: run every check on one revision and record what each layer
# showed, with artifact digests, tool versions, hardware/cache state, timings, peak memory and benchmarks.
#
#   eval "$(scripts/setup-toolchain.sh --env)"
#   scripts/evidence-report.sh OUT [--skip CHECK[:REASON]]... [--only CHECK]...
#
# OUT must not exist, and must lie outside the checkout unless Git ignores it. The script builds and tests
# every example with Rattle into OUT/artifacts, recording the token and pool deployments in OUT/records, runs
# the pools' multi-contract SCENARIOS through test-deployments (RFC 0018/0024) and the full Solidity reference
# deployment, and runs two equivalent-work `barchan benchmark` passes to check reproducibility (RFC 0020).
# It runs the translator suites, the ignored Anvil suites, the documentation check, every Lean check of
# verification/README.md#commands including token-mutants.sh, pool-mutants.sh, check.sh --swap (both token
# orders), swap-mutants.sh, check.sh --exchange (both token orders), exchange-mutants.sh, check.sh --vault
# (over both tokens) and vault-mutants.sh, and
# scripts/failure-cases.sh, which clears rattle/scratch/ and .toolchain/failure-cases/, so run it alone in its
# checkout. It compares the regenerated Anvil and replay evidence in OUT/evidence with verification/evidence/.
#
# RFC 0025: it also tests counter, add_two, token, token_alt and pool with `--profile optimized` into
# OUT/artifacts-optimized, binds counterOpt_correct and addTwoOpt_correct with check.sh, runs opt-mutants.sh,
# and runs the optimized benchmark twice. The default artifacts, digests.tsv and benchmarks/run*.json keep their
# meaning, so they stay comparable with earlier reports.
#
# Outputs written under OUT:
#   revision.txt   Git/Rattle/Lean pins and UTC timestamp
#   tools.txt      Exact versions of rustc, cargo, solc, anvil, bazel, lean, lake, shellcheck, python3, jq
#   hardware.txt   OS/kernel, CPU, RAM, LEAN_NUM_THREADS and initial cache state
#   summary.tsv    One line per check (`check`, `status` in {pass, fail, skip}, `detail` with OUT as `$OUT`)
#   timings.tsv    Wall time (seconds) and peak RSS (KiB) per check, tagged by category and required flag
#   digests.tsv    SHA-256 of every published artifact file
#   digests-optimized.tsv  The same for OUT/artifacts-optimized
#   bytes-optimized.tsv    SHA-256 and length of the decoded creation and runtime bytes of each optimized build
#   benchmarks/    `run1.json`, `run1.md`, `run2.json` from `barchan benchmark`, and `optimized-run1.json`,
#                  `optimized-run1.md`, `optimized-run2.json` from `barchan benchmark --profile optimized`
#   report.json    Structured `barchan.evidence/1` summary with counts, verdict, skips and category rollups
#   logs/          Full stdout+stderr (or skip note) for every check
#
# Every check in the report is required. Passing `--skip CHECK[:REASON]` or `--only CHECK` skips the
# excluded checks, records them in `summary.tsv`, `timings.tsv` and `report.json`, sets `verdict` to `"fail"`,
# and exits nonzero. Any failed check or unknown filter name also yields `verdict: "fail"` and a nonzero exit.
set -uo pipefail
export LC_NUMERIC=C
root=$(cd "$(dirname "$0")/.." && pwd -P)
cd "$root" || exit 1

# shellcheck source=verification/lib.sh
source verification/lib.sh

usage="usage: scripts/evidence-report.sh OUT [--skip CHECK[:REASON]]... [--only CHECK]..."
out=""
declare -A skip_reasons=()
declare -A skip_matched=()
declare -A only_set=()
declare -A only_matched=()

while [ $# -gt 0 ]; do
  case $1 in
    --skip)
      [ $# -ge 2 ] || die "$usage"
      spec=$2
      shift 2
      name=${spec%%:*}
      [ -n "$name" ] || die "--skip requires a check name"
      [[ $name =~ ^[A-Za-z0-9_-]+$ ]] || die "invalid check name in --skip: $name"
      if [[ $spec == *:* ]]; then
        reason=${spec#*:}
        [ -n "$reason" ] || reason="skipped by --skip"
      else
        reason="skipped by --skip"
      fi
      skip_reasons[$name]=$reason
      ;;
    --only)
      [ $# -ge 2 ] || die "$usage"
      name=$2
      shift 2
      [ -n "$name" ] || die "--only requires a check name"
      [[ $name =~ ^[A-Za-z0-9_-]+$ ]] || die "invalid check name in --only: $name"
      only_set[$name]=1
      ;;
    -h | --help)
      echo "$usage"
      exit 0
      ;;
    -*)
      die "unknown option $1 ($usage)"
      ;;
    *)
      [ -z "$out" ] || die "$usage"
      out=$1
      shift
      ;;
  esac
done

[ -n "$out" ] || die "$usage"
require_tools jq awk realpath sha256sum xxd
out=$(realpath -m -- "$out")
[ ! -e "$out" ] || die "$out already exists"
# Output inside the checkout would count as local changes in revision.txt, and a tracked path could be
# overwritten by a later run.
case $out/ in
  "$root"/*) git check-ignore -q "$out" || die "$out is inside the checkout and not ignored by Git; choose a path outside it" ;;
esac

# The token deployments that the Lean replay checks.
recorded=(token token_alt)
# Wave 1 stateful/caller examples checked individually in Lean and Anvil.
wave1=(stored_counter stored_add_two caller_a caller_b)
# RFC 0025: the crates built with `--profile optimized`. counter and add_two have optimized theorems; the
# other three are what the optimized benchmark deploys.
optimized=(counter add_two token token_alt pool)
declare -A optimized_theorem=([counter]=counterOpt_correct [add_two]=addTwoOpt_correct)
# Every crate under rattle/examples/, in name order. RFC 0030: a crate with a contract.barchan is a program, which
# has no plan oracle, so it is built here and tested by the ignored lang_* suites. A crate with other .barchan files
# is a library that programs import, and is proved through them.
examples=()
programs=()
# RFC 0033: the programs with a SPEC, which Lean proves about both profiles' bytes.
specified=()
for dir in rattle/examples/*/; do
  if [ -f "$dir/contract.barchan" ]; then
    programs+=("$(basename "$dir")")
    if [ -f "$dir/SPEC" ]; then specified+=("$(basename "$dir")"); fi
  elif ! compgen -G "$dir*.barchan" > /dev/null; then
    examples+=("$(basename "$dir")")
  fi
done

# Every required check executed by this script, used to validate --skip / --only filters upfront before any
# build or slow check runs.
known_checks=(doctor)
for e in "${examples[@]}"; do
  known_checks+=("test-$e")
done
for e in "${programs[@]}"; do
  known_checks+=("build-$e")
done
known_checks+=(
  build-json-binding
  deployments-pool
  deployments-pool_alt
  deployments-reference-pool
  deployments-reference-full
  benchmark-run-1
  benchmark-run-2
  benchmark-reproducibility
)
for e in "${optimized[@]}"; do
  known_checks+=("test-optimized-$e")
done
for e in "${specified[@]}"; do
  known_checks+=("build-optimized-$e")
done
known_checks+=(
  benchmark-optimized-run-1
  benchmark-optimized-run-2
  benchmark-optimized-reproducibility
  cargo-fmt
  cargo-clippy
  cargo-test
  cargo-test-unoptimized
  cargo-test-ignored
  cargo-msrv
  shellcheck
  rustdoc
  check-docs
  check-names
  dropin
  translate-counter
  translate-add_two
  lean-translated-counter
  lean-translated-add_two
  lean-proved-counter
  lean-proved-add_two
  lean-proved-counter-optimized
  lean-proved-add_two-optimized
  opt-mutants
  lean-proved-quote
  lean-proved-quote_alt
  auto-mutants
)
for e in "${wave1[@]}"; do
  known_checks+=("lean-proved-$e")
done
known_checks+=(lean-mutants anvil-counter anvil-add_two)
for e in "${wave1[@]}"; do
  known_checks+=("anvil-$e")
done
known_checks+=(opcodes)
for e in "${recorded[@]}"; do
  known_checks+=("replay-$e")
done
known_checks+=(
  lean-proved-token
  lean-proved-token_alt
  compare-evidence
  token-mutants
  lean-proved-pool
  pool-mutants
  lean-proved-swap
  lean-proved-swap-swapped
  lean-proved-swap-optimized
  lean-proved-swap-optimized-swapped
  swap-mutants
  lean-proved-exchange
  lean-proved-exchange-swapped
  lean-proved-exchange-optimized
  lean-proved-exchange-optimized-swapped
  exchange-mutants
  lean-proved-vault
  lean-proved-vault-token_alt
  vault-mutants
)
for e in "${specified[@]}"; do
  known_checks+=("lean-spec-$e" "lean-spec-$e-optimized")
done
known_checks+=(
  spec-mutants
  spec-replay
  failure-cases
  first-contract
  installed-prefix
)

declare -A known_check_set=()
for name in "${known_checks[@]}"; do
  known_check_set[$name]=1
done
if [ "${#skip_reasons[@]}" -gt 0 ]; then
  for name in "${!skip_reasons[@]}"; do
    [ -n "${known_check_set[$name]+x}" ] || die "unknown check in --skip: $name"
  done
fi
if [ "${#only_set[@]}" -gt 0 ]; then
  for name in "${!only_set[@]}"; do
    [ -n "${known_check_set[$name]+x}" ] || die "unknown check in --only: $name"
  done
fi

# Capture initial cache state and provenance before any build or check runs.
rev_commit=$(git rev-parse HEAD)
rev_dirty=$(git status --porcelain | wc -l | tr -d ' ')
rev_rattle=$(git -C vendor/rattle rev-parse HEAD 2>/dev/null || echo unavailable)
rev_compiler_hash=$(cat rattle/COMPILER_HASH 2>/dev/null || echo unavailable)
rev_lean=$(cat verification/lean-toolchain 2>/dev/null || echo unavailable)
rev_date=$(date -u +%Y-%m-%dT%H:%M:%SZ)

cache_rattle_compiler_path="${XDG_CACHE_HOME:-$HOME/.cache}/barchan/rattle-$rev_rattle"
if [ -d "$root/verification/.lake/build" ]; then cache_lake_build=true; else cache_lake_build=false; fi
if [ -d "$cache_rattle_compiler_path" ]; then cache_rattle_compiler=true; else cache_rattle_compiler=false; fi
if [ -d "$root/rattle/gen" ]; then cache_rattle_gen=true; else cache_rattle_gen=false; fi

mkdir -p "$out/artifacts" "$out/artifacts-optimized" "$out/logs" "$out/lean" "$out/records" "$out/benchmarks" || exit 1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
: > "$work/results.jsonl"
: > "$work/skips.jsonl"

logs=$out/logs
summary=$out/summary.tsv
timings=$out/timings.tsv
bin=$root/target/debug/barchan
passed=0
failed=0
skipped=0
skipped_required=0

# category_of CHECK: map each check to compiler, proof, evm, or translator.
category_of() {
  case $1 in
    test-* | build-* | failure-cases | first-contract | installed-prefix) echo compiler ;;
    lean-* | *-mutants | replay-* | spec-replay | opcodes | anvil-* | compare-evidence) echo proof ;;
    deployments-* | benchmark-* | cargo-test-ignored | dropin) echo evm ;;
    doctor | cargo-* | shellcheck | rustdoc | check-docs | check-names | translate-*) echo translator ;;
    *) die "no category defined for check $1" ;;
  esac
}

# check_needs_bin CHECK: whether the check invokes target/debug/barchan.
check_needs_bin() {
  case $1 in
    build-json-binding) return 1 ;;
    doctor | test-* | build-* | deployments-* | benchmark-run-* | benchmark-optimized-run-* | translate-* | auto-mutants | spec-mutants | failure-cases | first-contract) return 0 ;;
    *) return 1 ;;
  esac
}

# should_run CHECK: return 0 iff CHECK is selected under --skip / --only.
should_run() {
  local name=$1
  if [ -n "${skip_reasons[$name]+x}" ]; then
    return 1
  fi
  if [ "${#only_set[@]}" -gt 0 ] && [ -z "${only_set[$name]+x}" ]; then
    return 1
  fi
  return 0
}

# tool_version CMD ARGS...: print the first non-empty version line or `unavailable`.
tool_version() {
  local cmd=$1
  shift
  if [ -x "$cmd" ] || command -v "$cmd" > /dev/null 2>&1; then
    local out_v
    out_v=$("$cmd" "$@" 2>&1 | head -1)
    if [ -n "$out_v" ]; then echo "$out_v"; else echo "unavailable"; fi
  else
    echo "unavailable"
  fi
}

# lean_tool_version NAME: resolve pinned Lean/Lake binaries the same way verification/lib.sh does.
lean_tool_version() {
  local name=$1
  if [ -x "$root/.toolchain/elan/bin/$name" ]; then
    (cd "$root/verification" && ELAN_HOME="$root/.toolchain/elan" "$root/.toolchain/elan/bin/$name" --version 2>&1 | head -1)
  elif [ -x "$root/.toolchain/lean/bin/$name" ]; then
    "$root/.toolchain/lean/bin/$name" --version 2>&1 | head -1
  elif command -v "$name" > /dev/null 2>&1; then
    (cd "$root/verification" && "$name" --version 2>&1 | head -1)
  else
    echo "unavailable"
  fi
}

solc_bin=${BARCHAN_SOLC:-solc}
anvil_bin=${BARCHAN_ANVIL:-anvil}
bazel_bin=${BARCHAN_BAZEL:-bazel}

tool_rustc=$(tool_version rustc --version)
tool_cargo=$(tool_version cargo --version)
if [ -x "$solc_bin" ] || command -v "$solc_bin" > /dev/null 2>&1; then
  out_v=$("$solc_bin" --version 2>&1 || true)
  tool_solc=$(printf '%s\n' "$out_v" | grep -m1 '^Version:' || true)
  [ -n "$tool_solc" ] || tool_solc=$(printf '%s\n' "$out_v" | tail -1)
  [ -n "$tool_solc" ] || tool_solc="unavailable"
else
  tool_solc="unavailable"
fi
tool_anvil=$(tool_version "$anvil_bin" --version)
tool_bazel=$(tool_version "$bazel_bin" --version)
tool_lean=$(lean_tool_version lean)
tool_lake=$(lean_tool_version lake)
if command -v shellcheck > /dev/null 2>&1; then
  out_v=$(shellcheck --version 2>&1 || true)
  tool_shellcheck=$(printf '%s\n' "$out_v" | grep -m1 '^version:' || true)
  [ -n "$tool_shellcheck" ] || tool_shellcheck=$(printf '%s\n' "$out_v" | head -1)
  [ -n "$tool_shellcheck" ] || tool_shellcheck="unavailable"
else
  tool_shellcheck="unavailable"
fi
tool_python3=$(tool_version python3 --version)
tool_jq=$(tool_version jq --version)

hw_os_kernel=$(uname -srm)
hw_cpu_model=$(awk -F': *' '/^model name/ { print $2; exit }' /proc/cpuinfo 2>/dev/null || echo unknown)
[ -n "$hw_cpu_model" ] || hw_cpu_model="unknown"
hw_cpu_cores=$(nproc 2>/dev/null || echo 0)
[[ $hw_cpu_cores =~ ^[0-9]+$ ]] || hw_cpu_cores=0
hw_mem_total_kib=$(awk '/^MemTotal:/ { print $2; exit }' /proc/meminfo 2>/dev/null || echo 0)
[[ $hw_mem_total_kib =~ ^[0-9]+$ ]] || hw_mem_total_kib=0
hw_mem_available_kib=$(awk '/^MemAvailable:/ { print $2; exit }' /proc/meminfo 2>/dev/null || echo 0)
[[ $hw_mem_available_kib =~ ^[0-9]+$ ]] || hw_mem_available_kib=0
hw_lean_num_threads=${LEAN_NUM_THREADS:-unset}

# record_result NAME CATEGORY REQUIRED STATUS WALL_S PEAK_RSS_KIB DETAIL:
# appends one row to summary.tsv, timings.tsv and results.jsonl (and skips.jsonl when STATUS=skip).
record_result() {
  local name=$1 category=$2 required=$3 status=$4 wall_s=$5 peak_rss_kib=$6 detail=$7
  detail=${detail//"$out"/\$OUT}
  detail=${detail//$'\t'/ }
  detail=${detail//$'\r'/ }
  detail=${detail//$'\n'/ }
  wall_s=$(awk -v v="$wall_s" 'BEGIN { printf "%.2f", v + 0 }')
  peak_rss_kib=$(awk -v v="$peak_rss_kib" 'BEGIN { printf "%d", v + 0 }')
  printf '%s\t%s\t%s\n' "$name" "$status" "$detail" >> "$summary"
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$name" "$category" "$required" "$status" "$wall_s" "$peak_rss_kib" >> "$timings"
  jq -cn \
    --arg check "$name" \
    --arg category "$category" \
    --argjson required "$required" \
    --arg status "$status" \
    --argjson wall_s "$wall_s" \
    --argjson peak_rss_kib "$peak_rss_kib" \
    --arg detail "$detail" \
    --arg log "logs/$name.txt" \
    '{check: $check, category: $category, required: $required, status: $status, wall_s: $wall_s, peak_rss_kib: $peak_rss_kib, detail: $detail, log: $log}' \
    >> "$work/results.jsonl" || die "failed to record result for $name"
  case $status in
    pass) passed=$((passed + 1)) ;;
    fail) failed=$((failed + 1)) ;;
    skip)
      skipped=$((skipped + 1))
      if [ "$required" = true ]; then skipped_required=$((skipped_required + 1)); fi
      jq -cn \
        --arg check "$name" \
        --argjson required "$required" \
        --arg reason "$detail" \
        '{check: $check, required: $required, reason: $reason}' \
        >> "$work/skips.jsonl" || die "failed to record result for $name"
      ;;
  esac
  printf '%-40s %-4s [%s %ss %sKiB]  %s\n' "$name" "$status" "$category" "$wall_s" "$peak_rss_kib" "$detail"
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
    cargo-test | cargo-test-unoptimized | cargo-test-ignored) cargo_totals "$2" ;;
    failure-cases | first-contract | installed-prefix) echo "$(grep -c '^PASS' "$2") PASS, $(grep -c '^FAIL' "$2") FAIL" ;;
    lean-translated-* | lean-proved-*) last_line '^proved:' "$2" ;;
    opcodes) last_line '^agree:' "$2" ;;
    lean-mutants | token-mutants | pool-mutants | swap-mutants | exchange-mutants | vault-mutants | opt-mutants | auto-mutants)
      local n_ok n_skip n_fail
      n_ok=$(grep -c '^ok ' "$2" || true)
      n_skip=$(grep -c '^skip ' "$2" || true)
      n_fail=$(grep -c '^FAIL' "$2" || true)
      if [ "$n_skip" -gt 0 ]; then
        echo "$n_ok ok, $n_skip skip, $n_fail FAIL"
      else
        echo "$n_ok ok, $n_fail FAIL"
      fi ;;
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

# check NAME COMMAND...: runs COMMAND with its output in logs/NAME.txt, measures wall time & peak RSS, and
# records pass/fail/skip. Every check is required.
check() {
  local name=$1 category required=true status=0 wall_s="0.00" peak_rss_kib="0"
  shift
  category=$(category_of "$name")

  if [ -n "${skip_reasons[$name]+x}" ]; then skip_matched[$name]=1; fi
  if [ -n "${only_set[$name]+x}" ]; then only_matched[$name]=1; fi

  if [ -n "${skip_reasons[$name]+x}" ]; then
    local reason=${skip_reasons[$name]}
    printf 'SKIPPED: %s\n' "$reason" > "$logs/$name.txt"
    record_result "$name" "$category" "$required" skip "0.00" "0" "$reason"
    return 0
  fi
  if [ "${#only_set[@]}" -gt 0 ] && [ -z "${only_set[$name]+x}" ]; then
    local reason="omitted by --only"
    printf 'SKIPPED: %s\n' "$reason" > "$logs/$name.txt"
    record_result "$name" "$category" "$required" skip "0.00" "0" "$reason"
    return 0
  fi

  local time_file=$work/time-$name.txt
  local cmd_type
  cmd_type=$(type -t "$1" 2>/dev/null || true)
  if [ -x /usr/bin/time ] && [ "$cmd_type" != function ] && [ "$cmd_type" != builtin ]; then
    /usr/bin/time -q -f '%e %M' -o "$time_file" "$@" > "$logs/$name.txt" 2>&1 || status=$?
    if [ -s "$time_file" ]; then
      local line w m
      line=$(tail -1 "$time_file")
      read -r w m <<< "$line"
      if [[ $w =~ ^[0-9]+(\.[0-9]+)?$ ]]; then wall_s=$w; fi
      if [[ $m =~ ^[0-9]+$ ]]; then peak_rss_kib=$m; fi
    fi
  else
    local start_s=$SECONDS
    "$@" > "$logs/$name.txt" 2>&1 || status=$?
    wall_s=$((SECONDS - start_s))
    peak_rss_kib=0
  fi

  if [ $status -eq 0 ]; then
    record_result "$name" "$category" "$required" pass "$wall_s" "$peak_rss_kib" "$(detail "$name" "$logs/$name.txt")"
  else
    record_result "$name" "$category" "$required" fail "$wall_s" "$peak_rss_kib" "exit $status: $(detail "$name" "$logs/$name.txt")"
  fi
}

# declares_items CRATE: whether a source of the crate's build declares a function that Rattle proves. Only a program can
# have none, and the sources say so, not the build's own status.
declares_items() {
  [ -f "rattle/examples/$1/contract.barchan" ] || return 0
  local sources
  sources=$(jq -r '.inputs | keys[] | select(endswith(".barchan"))' "$out/artifacts/$1/build.json") && [ -n "$sources" ] || return 0
  (cd "rattle/examples/$1" && xargs -d '\n' cat -- <<< "$sources" | grep -qE '^[[:space:]]*item[[:space:]]')
}

# build_json_binding: every checked build.json records the verified MIR, the harness theorem and the .rtm. One of a
# program without items must claim no proof.
# shellcheck disable=SC2329 # run through check
build_json_binding() {
  local e sha='^[0-9a-f]{64}$' missing=0 without=0
  for e in "${examples[@]}" "${programs[@]}"; do
    if ! declares_items "$e"; then
      without=$((without + 1))
      jq -e '(.proof | .status == "unproved" and (has("crate") | not))
        and .coverage.rattle_source_proof == {status: "none", items: []}
        and (.inputs | (has("mir_export") or has("crate_mir")) | not)' "$out/artifacts/$e/build.json" > /dev/null ||
        { echo "$e: build.json claims a proof, but its sources declare no items"; missing=$((missing + 1)); }
      continue
    fi
    jq -e --arg sha "$sha" '(.proof.status == "proved")
      and (.proof.crate.verified_mir.sha256 | test($sha)) and (.proof.crate.verified_mir.target | type == "string")
      and (.proof.crate.harness.sha256 | test($sha)) and (.proof.crate.harness.target | type == "string")
      and (.inputs.crate_mir.sha256 | test($sha))' "$out/artifacts/$e/build.json" > /dev/null ||
      { echo "$e: build.json lacks the verified MIR, harness or .rtm"; missing=$((missing + 1)); }
  done
  local total=$((${#examples[@]} + ${#programs[@]}))
  echo "$((total - missing)) of $total build.json files are right: $((total - without)) record the binding, and $without have no items and claim no proof"
  [ "$missing" -eq 0 ]
}

# benchmark_reproducibility PREFIX PROFILE: assert benchmarks/PREFIXrun1.json and PREFIXrun2.json are equal,
# record PROFILE, and have identical contract digests, byte lengths, deployment gasUsed, and per-operation
# gasUsed across both comparisons.
# shellcheck disable=SC2329 # run through check
benchmark_reproducibility() {
  local r1=$out/benchmarks/${1}run1.json r2=$out/benchmarks/${1}run2.json profile=$2
  [ -f "$r1" ] || { echo "missing $r1"; return 1; }
  [ -f "$r2" ] || { echo "missing $r2"; return 1; }
  jq -e -n --slurpfile a "$r1" --slurpfile b "$r2" --arg profile "$profile" '
    ($a[0]) as $x | ($b[0]) as $y |
    $x == $y and
    $x.schema == "barchan.benchmark/2" and
    $x.toolchain.profile == $profile and
    $y.schema == "barchan.benchmark/2" and
    $x.toolchain == $y.toolchain and
    ($x.contracts | length) > 0 and
    $x.contracts == $y.contracts and
    ($x.comparisons.pool_over_barchan_tokens.equivalence |
      .addresses_matched and .calldata_matched and .outcomes_matched and .storage_matched and .model_failures == 0) and
    ($x.comparisons.full_deployment.equivalence |
      .addresses_matched and .calldata_matched and .outcomes_matched and .storage_matched and .model_failures == 0) and
    ($x.comparisons.pool_over_barchan_tokens.operations | length) > 0 and
    ($x.comparisons.full_deployment.operations | length) > 0 and
    ([$x.comparisons[].accesses | length] | all(. > 0)) and
    ($x.targets.mandatory | length) > 0 and
    ($x.targets.all_met == ($x.targets.mandatory | all(.verdict == "met"))) and
    $x.comparisons.pool_over_barchan_tokens.operations == $y.comparisons.pool_over_barchan_tokens.operations and
    $x.comparisons.full_deployment.operations == $y.comparisons.full_deployment.operations
  ' > /dev/null || {
    echo "${1}run1.json and ${1}run2.json differed, or failed the schema, $profile profile, equivalence, contract or operation checks"
    diff -u "$r1" "$r2" | head -80 || true
    return 1
  }
  local n_contracts n_ops
  n_contracts=$(jq '.contracts | length' "$r1")
  n_ops=$(jq '.comparisons.full_deployment.operations | length' "$r1")
  echo "reproduced ($profile): $n_contracts contracts and $n_ops operations per comparison match in digests, lengths and gasUsed"
}

printf 'check\tstatus\tdetail\n' > "$summary"
printf 'check\tcategory\trequired\tstatus\twall_s\tpeak_rss_kib\n' > "$timings"
{
  echo "revision $rev_commit"
  echo "dirty $rev_dirty paths"
  echo "rattle $rev_rattle"
  echo "compiler_hash $rev_compiler_hash"
  echo "lean $rev_lean"
  echo "date $rev_date"
} > "$out/revision.txt"

{
  echo "rustc $tool_rustc"
  echo "cargo $tool_cargo"
  echo "solc $tool_solc"
  echo "anvil $tool_anvil"
  echo "bazel $tool_bazel"
  echo "lean $tool_lean"
  echo "lake $tool_lake"
  echo "shellcheck $tool_shellcheck"
  echo "python3 $tool_python3"
  echo "jq $tool_jq"
  echo "rattle $rev_rattle"
  echo "compiler_hash $rev_compiler_hash"
} > "$out/tools.txt"

{
  echo "os_kernel $hw_os_kernel"
  echo "cpu_model $hw_cpu_model"
  echo "cpu_cores $hw_cpu_cores"
  echo "mem_total_kib $hw_mem_total_kib"
  echo "mem_available_kib $hw_mem_available_kib"
  echo "lean_num_threads $hw_lean_num_threads"
  echo "cache_lake_build $cache_lake_build"
  echo "cache_rattle_compiler $cache_rattle_compiler"
  echo "cache_rattle_compiler_path $cache_rattle_compiler_path"
  echo "cache_rattle_gen $cache_rattle_gen"
} > "$out/hardware.txt"

needs_bin=0
for name in "${known_checks[@]}"; do
  if should_run "$name" && check_needs_bin "$name"; then
    needs_bin=1
    break
  fi
done
if [ "$needs_bin" -eq 1 ]; then
  cargo build --locked --quiet || die "cargo build failed"
fi

check doctor "$bin" doctor

# 1. Rattle source and guard proofs, the host run where one exists, and the EVM matrix on Anvil. `test pool`
# builds the tokens it deploys from their own crates into the same root, and deploys the double from Solidity,
# by its SETS file.
for e in "${examples[@]}"; do
  record_args=()
  if [[ " ${recorded[*]} " == *" $e "* ]]; then record_args=(--record "$out/records/$e-deployment.json"); fi
  check "test-$e" "$bin" test "rattle/examples/$e" --out "$out/artifacts" "${record_args[@]}"
done
for e in "${programs[@]}"; do
  check "build-$e" "$bin" build "rattle/examples/$e" --out "$out/artifacts"
done
check build-json-binding build_json_binding

# 1b. RFC 0018 & RFC 0020: multi-contract SCENARIOS through test-deployments (recording the pool deployment
# addresses for Stage 5b), the hand-written Solidity references (pool-only and full deployment), and two
# equivalent-work benchmark runs checked for exact digest and gas reproducibility.
art=$out/artifacts
tokens=(--set token "$art/token" rattle/examples/token/ORACLE --set token_alt "$art/token_alt" rattle/examples/token_alt/ORACLE
  --solidity-set double tests/fixtures/pool/TokenDouble.sol tests/fixtures/pool/double.ORACLE)
check deployments-pool "$bin" test-deployments --set pool "$art/pool" rattle/examples/pool/ORACLE "${tokens[@]}" \
  --record "$out/records/pool-deployment.json" rattle/examples/pool/SCENARIOS
check deployments-pool_alt "$bin" test-deployments --set pool_alt "$art/pool_alt" rattle/examples/pool_alt/ORACLE "${tokens[@]}" \
  rattle/examples/pool_alt/SCENARIOS
check deployments-reference-pool "$bin" test-deployments \
  --solidity-set pool tests/fixtures/pool/ReferencePool.sol rattle/examples/pool/ORACLE "${tokens[@]}" rattle/examples/pool/SCENARIOS
check deployments-reference-full "$bin" test-deployments \
  --solidity-set pool tests/fixtures/pool/ReferencePool.sol rattle/examples/pool/ORACLE \
  --solidity-set token tests/fixtures/token/ReferenceToken.sol rattle/examples/token/ORACLE \
  --solidity-set token_alt tests/fixtures/token/ReferenceToken.sol rattle/examples/token/ORACLE \
  --solidity-set double tests/fixtures/pool/TokenDouble.sol tests/fixtures/pool/double.ORACLE \
  rattle/examples/pool/SCENARIOS

check benchmark-run-1 "$bin" benchmark \
  --pool "$art/pool" \
  --token "$art/token" \
  --token-alt "$art/token_alt" \
  --reference-pool tests/fixtures/pool/ReferencePool.sol \
  --reference-token tests/fixtures/token/ReferenceToken.sol \
  --access-harness tests/fixtures/benchmark/AccessHarness.sol \
  --out "$out/benchmarks/run1.json" \
  --markdown "$out/benchmarks/run1.md"
check benchmark-run-2 "$bin" benchmark \
  --pool "$art/pool" \
  --token "$art/token" \
  --token-alt "$art/token_alt" \
  --reference-pool tests/fixtures/pool/ReferencePool.sol \
  --reference-token tests/fixtures/token/ReferenceToken.sol \
  --access-harness tests/fixtures/benchmark/AccessHarness.sol \
  --out "$out/benchmarks/run2.json"
check benchmark-reproducibility benchmark_reproducibility "" default

# 1c. RFC 0025: the optimized profile. The same Anvil call matrices and scenarios as the default builds, into a
# separate root so the default digests stay comparable, and the optimized benchmark twice.
opt=$out/artifacts-optimized
for e in "${optimized[@]}"; do
  check "test-optimized-$e" "$bin" test "rattle/examples/$e" --profile optimized --out "$opt"
done
for e in "${specified[@]}"; do
  check "build-optimized-$e" "$bin" build "rattle/examples/$e" --profile optimized --out "$opt"
done
for run in 1 2; do
  markdown=()
  if [ "$run" = 1 ]; then markdown=(--markdown "$out/benchmarks/optimized-run1.md"); fi
  check "benchmark-optimized-run-$run" "$bin" benchmark --profile optimized \
    --pool "$opt/pool" \
    --token "$opt/token" \
    --token-alt "$opt/token_alt" \
    --reference-pool tests/fixtures/pool/ReferencePool.sol \
    --reference-token tests/fixtures/token/ReferenceToken.sol \
    --access-harness tests/fixtures/benchmark/AccessHarness.sol \
    --out "$out/benchmarks/optimized-run$run.json" "${markdown[@]}"
done
check benchmark-optimized-reproducibility benchmark_reproducibility optimized- optimized

# 2. The translator without Rattle, and the ignored suites with solc and Anvil.
check cargo-fmt cargo fmt --all -- --check
check cargo-clippy cargo clippy --locked --all-targets -- -D warnings
check cargo-test cargo test --locked
# As ci.yml runs them: an unoptimized build needs the most stack.
check cargo-test-unoptimized env CARGO_PROFILE_DEV_OPT_LEVEL=0 CARGO_TARGET_DIR=target/unoptimized cargo test --locked --no-fail-fast
check cargo-test-ignored scripts/ignored-tests.sh
msrv=$(sed -n 's/^rust-version = "\(.*\)"$/\1/p' Cargo.toml)
check cargo-msrv env CARGO_TARGET_DIR=target/msrv cargo "+$msrv" check --locked --all-targets
check shellcheck shellcheck -x scripts/*.sh verification/*.sh examples/foundry-first-contract/run.sh \
  verification/evidence/rfc-0025/*.sh verification/evidence/rfc-0025/exchange/*.sh verification/evidence/rfc-0028/*.sh
check rustdoc env RUSTDOCFLAGS="-D warnings" cargo doc --locked --no-deps
check check-docs python3 -I scripts/check-docs.py
check check-names python3 -I scripts/check-names.py
# RFC 0029: the drop-in check, which anvil.yml runs too. It needs Node 22 or later and npm.
check dropin python3 -I compat/run-dropin.py --out "$out/dropin"

# 3. Lean: the RFC 0005 theorems on translated and on proved runtimes.
translated=$out/translated
mkdir -p "$translated"
check translate-counter "$bin" translate tests/fixtures/real-counter.txt --out "$translated"
check translate-add_two "$bin" translate tests/fixtures/add_two.txt --out "$translated"
check lean-translated-counter verification/check.sh "$translated/counter" --clean --out "$out/lean/translated-counter"
check lean-translated-add_two verification/check.sh "$translated/add_two" --out "$out/lean/translated-add_two"
check lean-proved-counter verification/check.sh "$out/artifacts/counter" --out "$out/lean/proved-counter"
check lean-proved-add_two verification/check.sh "$out/artifacts/add_two" --out "$out/lean/proved-add_two"

# 3b. Lean, RFC 0025: the optimized runtimes bind only their own theorems, and the profile's negative controls
# (stale and swapped bytes, mutated constants, relabelled profiles) on these builds and the default schema 4 ones.
for e in counter add_two; do
  # shellcheck disable=SC2016 # the inner shell expands them
  check "lean-proved-$e-optimized" bash -c 'r=$(verification/check.sh "$1" --out "$2") || exit
    printf "%s\n" "$r"
    grep -q "^proved: BarchanVerify.Proof.$3 " <<< "$r" || { echo "expected proved: BarchanVerify.Proof.$3"; exit 1; }' \
    _ "$opt/$e" "$out/lean/proved-$e-optimized" "${optimized_theorem[$e]}"
done
check opt-mutants verification/opt-mutants.sh "$opt/counter" "$opt/add_two" "$out/artifacts/counter" \
  "$out/artifacts/add_two" "$art/pool" "$art/token" "$art/token_alt" "$opt/pool" "$opt/token" "$opt/token_alt"

# 3c. Lean, RFC 0026: automatic kernel-checked runtime proofs across pure u8, stored-counter, and piecewise u16.
check lean-proved-quote verification/check.sh "$out/artifacts/quote" --out "$out/lean/proved-quote"
check lean-proved-quote_alt verification/check.sh "$out/artifacts/quote_alt" --out "$out/lean/proved-quote_alt"
check auto-mutants verification/auto-mutants.sh

# 4. Lean, RFC 0008: the Wave 1 runtimes and the token on proved builds, the negative controls for RFC 0005 and
# Wave 1 together, the model against Anvil, the token deployments replayed, and the regenerated evidence
# compared with verification/evidence/.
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
check lean-proved-token_alt verification/check.sh "$out/artifacts/token_alt" \
  --deployment "$out/records/token_alt-deployment.json" --out "$out/lean/proved-token_alt"
check compare-evidence verification/compare-evidence.sh "$evidence"
check token-mutants verification/token-mutants.sh "$out/artifacts/token" "$out/records/token-deployment.json" \
  "$out/artifacts/token_alt" "$out/records/token_alt-deployment.json"

# 5. Lean, RFC 0018: the swap theorems on the proved pool, and the pool's negative controls.
check lean-proved-pool verification/check.sh "$art/pool" --out "$out/lean/proved-pool"
check pool-mutants verification/pool-mutants.sh "$art/pool" "$art/pool_alt" "$art/token"

# 5b. Lean, RFC 0020: three-contract swap settlement on the proved pool and tokens, in both token orders,
# bound to the measured deployment addresses from the pool deployment record (falling back to distinct
# synthetic addresses only if `deployments-pool` was skipped or failed), plus the swap negative controls.
pool_addr=""
token_x_addr=""
token_y_addr=""
if [ -f "$out/records/pool-deployment.json" ]; then
  pool_addr=$(jq -r '[.steps[] | select(.kind == "deploy" and .contract == "P" and .address != null)][0].address // empty' "$out/records/pool-deployment.json" 2>/dev/null || true)
  token_x_addr=$(jq -r '[.steps[] | select(.kind == "deploy" and .contract == "X" and .address != null)][0].address // empty' "$out/records/pool-deployment.json" 2>/dev/null || true)
  token_y_addr=$(jq -r '[.steps[] | select(.kind == "deploy" and .contract == "Y" and .address != null)][0].address // empty' "$out/records/pool-deployment.json" 2>/dev/null || true)
fi
if [ -z "$pool_addr" ] || [ -z "$token_x_addr" ] || [ -z "$token_y_addr" ]; then
  echo "note: records/pool-deployment.json addresses unavailable; falling back to synthetic swap/exchange addresses" >&2
  : "${pool_addr:=0x1111111111111111111111111111111111111111}"
  : "${token_x_addr:=0x2222222222222222222222222222222222222222}"
  : "${token_y_addr:=0x3333333333333333333333333333333333333333}"
fi

check lean-proved-swap verification/check.sh --swap "$art/pool" "$art/token" "$art/token_alt" \
  --pool-addr "$pool_addr" --token-x-addr "$token_x_addr" --token-y-addr "$token_y_addr" \
  --out "$out/lean/proved-swap"
check lean-proved-swap-swapped verification/check.sh --swap "$art/pool" "$art/token_alt" "$art/token" \
  --pool-addr "$pool_addr" --token-x-addr "$token_y_addr" --token-y-addr "$token_x_addr" \
  --out "$out/lean/proved-swap-swapped"
check lean-proved-swap-optimized verification/check.sh --swap "$opt/pool" "$opt/token" "$opt/token_alt" \
  --pool-addr "$pool_addr" --token-x-addr "$token_x_addr" --token-y-addr "$token_y_addr" \
  --out "$out/lean/proved-swap-optimized"
check lean-proved-swap-optimized-swapped verification/check.sh --swap "$opt/pool" "$opt/token_alt" "$opt/token" \
  --pool-addr "$pool_addr" --token-x-addr "$token_y_addr" --token-y-addr "$token_x_addr" \
  --out "$out/lean/proved-swap-optimized-swapped"
check swap-mutants verification/swap-mutants.sh "$art/pool" "$art/token" "$art/token_alt" "$art/pool_alt"

# 5c. Lean, RFC 0024 (default builds) and RFC 0033 (optimized builds): full three-contract exchange lifecycle from deployment through every endpoint and
# finite history, in both token orders, plus constructor/rounding/share-debit negative controls.
check lean-proved-exchange verification/check.sh --exchange "$art/pool" "$art/token" "$art/token_alt" \
  --pool-addr "$pool_addr" --token-x-addr "$token_x_addr" --token-y-addr "$token_y_addr" \
  --out "$out/lean/proved-exchange"
check lean-proved-exchange-swapped verification/check.sh --exchange "$art/pool" "$art/token_alt" "$art/token" \
  --pool-addr "$pool_addr" --token-x-addr "$token_y_addr" --token-y-addr "$token_x_addr" \
  --out "$out/lean/proved-exchange-swapped"
check lean-proved-exchange-optimized verification/check.sh --exchange "$opt/pool" "$opt/token" "$opt/token_alt" \
  --pool-addr "$pool_addr" --token-x-addr "$token_x_addr" --token-y-addr "$token_y_addr" \
  --out "$out/lean/proved-exchange-optimized"
check lean-proved-exchange-optimized-swapped verification/check.sh --exchange "$opt/pool" "$opt/token_alt" "$opt/token" \
  --pool-addr "$pool_addr" --token-x-addr "$token_y_addr" --token-y-addr "$token_x_addr" \
  --out "$out/lean/proved-exchange-optimized-swapped"
check exchange-mutants verification/exchange-mutants.sh "$art/pool" "$art/token" "$art/token_alt" "$art/pool_alt" \
  "$opt/pool" "$opt/token" "$opt/token_alt"

# 5d. Lean, RFC 0033: the vault over each token, from deployment through every finite admitted history, plus
# rounding, substituted-asset, wrong-byte and constructor negative controls. No deployment record covers a
# vault, so the addresses are fixed ones.
vault_addr=0x1111111111111111111111111111111111111111
asset_addr=0x2222222222222222222222222222222222222222
check lean-proved-vault verification/check.sh --vault "$art/vault" "$art/token" \
  --vault-addr "$vault_addr" --token-addr "$asset_addr" --out "$out/lean/proved-vault"
check lean-proved-vault-token_alt verification/check.sh --vault "$art/vault" "$art/token_alt" \
  --vault-addr "$vault_addr" --token-addr "$asset_addr" --out "$out/lean/proved-vault-token_alt"
check vault-mutants verification/vault-mutants.sh "$art/vault" "$art/vault_alt" "$art/token" "$art/token_alt"

# 5e. Lean, RFC 0033: each program with a SPEC against it, creation and runtime bytes of both profiles. The search
# starts from nothing and the kernel checks what it finds.
for e in "${specified[@]}"; do
  check "lean-spec-$e" verification/spec.sh "$art/$e" --spec "rattle/examples/$e/SPEC" --out "$out/lean/spec-$e"
  check "lean-spec-$e-optimized" verification/spec.sh "$opt/$e" --spec "rattle/examples/$e/SPEC" \
    --out "$out/lean/spec-$e-optimized"
done

check spec-mutants verification/spec-mutants.sh
# The same specifications against the contracts on Anvil: sampled calls, so evidence that each says what is meant.
specified_builds=()
for e in "${specified[@]}"; do specified_builds+=("$art/$e" "$opt/$e"); done
check spec-replay verification/spec-replay.sh "${specified_builds[@]}" --out "$out/spec-replay"

# 6. Rejections: broken inputs, substituted MIR and declarations, plus RFC 0023 standalone workflow.
check failure-cases scripts/failure-cases.sh
check first-contract scripts/first-contract-check.sh

# 7. A clean installation, outside the checkout and without its caches.
check installed-prefix scripts/installed-prefix-check.sh

# The digests of everything each build published.
printf 'example\tfile\tsha256\n' > "$out/digests.tsv"
for e in "${examples[@]}" "${programs[@]}"; do
  dir=$out/artifacts/$e
  [ -d "$dir" ] || continue
  for f in "$dir"/*; do
    [ -f "$f" ] || continue
    printf '%s\t%s\t%s\n' "$e" "$(basename "$f")" "$(sha256sum < "$f" | cut -d' ' -f1)"
  done >> "$out/digests.tsv"
done

# RFC 0025: the same for the optimized builds, and the decoded creation and runtime bytes of each.
printf 'example\tfile\tsha256\n' > "$out/digests-optimized.tsv"
printf 'example\tprofile\tcreation_sha256\tcreation_bytes\truntime_sha256\truntime_bytes\n' > "$out/bytes-optimized.tsv"
for e in "${optimized[@]}" "${specified[@]}"; do
  dir=$opt/$e
  [ -d "$dir" ] || continue
  for f in "$dir"/*; do
    [ -f "$f" ] || continue
    printf '%s\t%s\t%s\n' "$e" "$(basename "$f")" "$(sha256sum < "$f" | cut -d' ' -f1)"
  done >> "$out/digests-optimized.tsv"
  [ -f "$dir/creation.hex" ] && [ -f "$dir/runtime.hex" ] || continue
  row=$e$'\t'$(jq -r '.evm.profile // "default"' "$dir/build.json" 2>/dev/null || echo unknown)
  for f in creation runtime; do
    hex=$(tr -d '\n' < "$dir/$f.hex")
    hex=${hex#0x}
    row+=$'\t'$(xxd -r -p <<< "$hex" | sha256sum | cut -d' ' -f1)$'\t'$((${#hex} / 2))
  done
  printf '%s\n' "$row" >> "$out/bytes-optimized.tsv"
done

# Verify every --skip / --only filter matched a check that actually ran or skipped.
unknown_filters=0
if [ "${#skip_reasons[@]}" -gt 0 ]; then
  for name in "${!skip_reasons[@]}"; do
    if [ -z "${skip_matched[$name]+x}" ]; then
      echo "error: --skip filter never matched a check: $name" >&2
      unknown_filters=$((unknown_filters + 1))
    fi
  done
fi
if [ "${#only_set[@]}" -gt 0 ]; then
  for name in "${!only_set[@]}"; do
    if [ -z "${only_matched[$name]+x}" ]; then
      echo "error: --only filter never matched a check: $name" >&2
      unknown_filters=$((unknown_filters + 1))
    fi
  done
fi

if [ "$failed" -eq 0 ] && [ "$skipped_required" -eq 0 ] && [ "$unknown_filters" -eq 0 ]; then
  verdict="pass"
else
  verdict="fail"
fi

if [ -f "$out/benchmarks/run1.json" ]; then bench_run1_present=true; else bench_run1_present=false; fi
if [ -f "$out/benchmarks/run1.md" ]; then bench_run1_md_present=true; else bench_run1_md_present=false; fi
if [ -f "$out/benchmarks/run2.json" ]; then bench_run2_present=true; else bench_run2_present=false; fi
if [ -f "$out/benchmarks/optimized-run1.json" ]; then bench_opt_run1_present=true; else bench_opt_run1_present=false; fi
if [ -f "$out/benchmarks/optimized-run1.md" ]; then bench_opt_run1_md_present=true; else bench_opt_run1_md_present=false; fi
if [ -f "$out/benchmarks/optimized-run2.json" ]; then bench_opt_run2_present=true; else bench_opt_run2_present=false; fi

jq -n \
  --slurpfile results "$work/results.jsonl" \
  --slurpfile skips "$work/skips.jsonl" \
  --rawfile digests "$out/digests.tsv" \
  --rawfile digests_optimized "$out/digests-optimized.tsv" \
  --rawfile bytes_optimized "$out/bytes-optimized.tsv" \
  --arg verdict "$verdict" \
  --argjson passed "$passed" \
  --argjson failed "$failed" \
  --argjson skipped "$skipped" \
  --argjson skipped_required "$skipped_required" \
  --arg rev_commit "$rev_commit" \
  --argjson rev_dirty "$rev_dirty" \
  --arg rev_rattle "$rev_rattle" \
  --arg rev_compiler_hash "$rev_compiler_hash" \
  --arg rev_lean "$rev_lean" \
  --arg rev_date "$rev_date" \
  --arg tool_rustc "$tool_rustc" \
  --arg tool_cargo "$tool_cargo" \
  --arg tool_solc "$tool_solc" \
  --arg tool_anvil "$tool_anvil" \
  --arg tool_bazel "$tool_bazel" \
  --arg tool_lean "$tool_lean" \
  --arg tool_lake "$tool_lake" \
  --arg tool_shellcheck "$tool_shellcheck" \
  --arg tool_python3 "$tool_python3" \
  --arg tool_jq "$tool_jq" \
  --arg hw_os_kernel "$hw_os_kernel" \
  --arg hw_cpu_model "$hw_cpu_model" \
  --argjson hw_cpu_cores "$hw_cpu_cores" \
  --argjson hw_mem_total_kib "$hw_mem_total_kib" \
  --argjson hw_mem_available_kib "$hw_mem_available_kib" \
  --arg hw_lean_num_threads "$hw_lean_num_threads" \
  --argjson cache_lake_build "$cache_lake_build" \
  --argjson cache_rattle_compiler "$cache_rattle_compiler" \
  --arg cache_rattle_compiler_path "$cache_rattle_compiler_path" \
  --argjson cache_rattle_gen "$cache_rattle_gen" \
  --argjson bench_run1_present "$bench_run1_present" \
  --argjson bench_run1_md_present "$bench_run1_md_present" \
  --argjson bench_run2_present "$bench_run2_present" \
  --argjson bench_opt_run1_present "$bench_opt_run1_present" \
  --argjson bench_opt_run1_md_present "$bench_opt_run1_md_present" \
  --argjson bench_opt_run2_present "$bench_opt_run2_present" \
  '{
    schema: "barchan.evidence/1",
    verdict: $verdict,
    counts: {
      total: ($results | length),
      passed: $passed,
      failed: $failed,
      skipped: $skipped,
      skipped_required: $skipped_required
    },
    revision: {
      commit: $rev_commit,
      dirty_paths: $rev_dirty,
      rattle: $rev_rattle,
      compiler_hash: $rev_compiler_hash,
      lean_toolchain: $rev_lean,
      date: $rev_date
    },
    tools: {
      rustc: $tool_rustc,
      cargo: $tool_cargo,
      solc: $tool_solc,
      anvil: $tool_anvil,
      bazel: $tool_bazel,
      lean: $tool_lean,
      lake: $tool_lake,
      shellcheck: $tool_shellcheck,
      python3: $tool_python3,
      jq: $tool_jq,
      rattle: $rev_rattle,
      compiler_hash: $rev_compiler_hash
    },
    hardware: {
      os_kernel: $hw_os_kernel,
      cpu_model: $hw_cpu_model,
      cpu_cores: $hw_cpu_cores,
      mem_total_kib: $hw_mem_total_kib,
      mem_available_kib: $hw_mem_available_kib,
      lean_num_threads: $hw_lean_num_threads
    },
    cache_state: {
      lake_build_existed: $cache_lake_build,
      rattle_compiler_cache_existed: $cache_rattle_compiler,
      rattle_compiler_cache_path: $cache_rattle_compiler_path,
      rattle_gen_existed: $cache_rattle_gen
    },
    results: $results,
    skips: $skips,
    timing_summary: (
      ["compiler", "proof", "evm", "translator"]
      | map(
          . as $cat
          | ($results | map(select(.category == $cat))) as $items
          | {
              key: $cat,
              value: {
                wall_s: ((($items | map(.wall_s) | add // 0) * 100) | round / 100),
                max_peak_rss_kib: ($items | map(.peak_rss_kib) | max // 0),
                checks: ($items | length)
              }
            }
        )
      | from_entries
    ),
    artifacts: (
      $digests
      | split("\n")
      | .[1:]
      | map(select(length > 0) | split("\t") | {example: .[0], file: .[1], sha256: .[2]})
    ),
    artifacts_optimized: (
      $digests_optimized
      | split("\n")
      | .[1:]
      | map(select(length > 0) | split("\t") | {example: .[0], file: .[1], sha256: .[2]})
    ),
    bytes_optimized: (
      $bytes_optimized
      | split("\n")
      | .[1:]
      | map(select(length > 0) | split("\t")
          | {example: .[0], profile: .[1], creation_sha256: .[2], creation_bytes: (.[3] | tonumber),
             runtime_sha256: .[4], runtime_bytes: (.[5] | tonumber)})
    ),
    benchmarks: {
      run1_json: "benchmarks/run1.json",
      run1_markdown: "benchmarks/run1.md",
      run2_json: "benchmarks/run2.json",
      run1_present: $bench_run1_present,
      run1_markdown_present: $bench_run1_md_present,
      run2_present: $bench_run2_present,
      optimized_run1_json: "benchmarks/optimized-run1.json",
      optimized_run1_markdown: "benchmarks/optimized-run1.md",
      optimized_run2_json: "benchmarks/optimized-run2.json",
      optimized_run1_present: $bench_opt_run1_present,
      optimized_run1_markdown_present: $bench_opt_run1_md_present,
      optimized_run2_present: $bench_opt_run2_present
    }
  }' > "$out/report.json" || die "failed to write $out/report.json"

echo "checks failed: $failed"
echo "required checks skipped: $skipped_required"
echo "verdict: $verdict"
echo "report: $out"
[ "$verdict" = pass ]
