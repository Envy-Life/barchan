#!/bin/bash
# RFC 0025: measure the costs of the optimized profile against the default one on this checkout.
#
#   eval "$(scripts/setup-toolchain.sh --env)"
#   verification/evidence/rfc-0025/measure.sh OUT [--runs N] [--base CHECKOUT] [SECTION...]
#
# SECTION is any of bench, warm, clean, tests, lean, proofs (default: all, in that order). Run it on an
# otherwise quiet machine; nothing runs in parallel. Every timed command is wrapped in `/usr/bin/time -v`,
# whose peak RSS is that of the largest single process (Bazel's server and Anvil are separate processes and
# are not included).
#
#   bench   N runs of `rattle-evm benchmark` per profile, each on fresh Anvil nodes and gated by the tool on the
#           independent model; all runs of a profile must produce identical JSON.
#   warm    N warm unchanged rebuilds of counter, token and pool per profile, and N rebuilds of pool after a
#           comment-only CONTRACT edit (reverted afterwards).
#   clean   N times per profile: `bazel clean` in rattle/, then build counter (pays the Bazel bootstrap; the
#           Rattle compiler cache in ~/.cache/rattle-evm is kept) and then pool (a cold crate after it).
#   tests   N runs of `rattle-evm test` per profile for counter and pool.
#   lean    N clean `lake build`s of verification/ here and, with --base, in CHECKOUT (e.g. a worktree of
#           origin/main without Proof/OptCorrect.lean); the base uses this checkout's pinned Lean.
#   proofs  N runs of check.sh on the optimized counter (warm), check.sh --clean on it, and opt-mutants.sh.
#
# Writes OUT/timings.tsv (section, measurement, profile, run, wall_s, peak_rss_kib, exit), OUT/summary.tsv
# (min/median/max per measurement and profile), OUT/env.txt (revision, tools, hardware, load) and the logs.
set -uo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
cd "$root" || exit 1
# shellcheck source=verification/lib.sh
source verification/lib.sh
require_tools jq awk realpath

usage="usage: verification/evidence/rfc-0025/measure.sh OUT [--runs N] [--base CHECKOUT] [SECTION...]"
out="" runs=3 base="" sections=()
while (($#)); do
  case $1 in
    --runs) runs=${2:?$usage}; shift 2 ;;
    --base) base=$(cd "${2:?$usage}" && pwd -P); shift 2 ;;
    bench | warm | clean | tests | lean | proofs) sections+=("$1"); shift ;;
    -*) die "$usage" ;;
    *) [ -z "$out" ] || die "$usage"; out=$1; shift ;;
  esac
done
[ -n "$out" ] || die "$usage"
((${#sections[@]})) || sections=(bench warm clean tests lean proofs)
out=$(realpath -m -- "$out")
[ ! -e "$out" ] || die "$out already exists"
mkdir -p "$out/logs" "$out/bench" || exit 1
bin=$root/target/debug/rattle-evm
bazel_bin=${RATTLE_EVM_BAZEL:-bazel}
cargo build --locked --quiet || die "cargo build failed"
use_pinned_lean

{
  echo "revision $(git rev-parse HEAD)"
  echo "dirty $(git status --porcelain | wc -l | tr -d ' ') paths"
  echo "date $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "sections ${sections[*]} runs $runs"
  [ -z "$base" ] || echo "base $base $(git -C "$base" rev-parse HEAD)"
  echo "$("$bin" --version) (debug build)"
  echo "rustc $(rustc --version)"
  "${RATTLE_EVM_SOLC:-solc}" --version | sed -n 's/^Version: /solc /p'
  echo "anvil $(anvil --version | head -1)"
  echo "bazel $("$bazel_bin" --version)"
  echo "lean $(cd verification && lean --version)"
  echo "kernel $(uname -srm)"
  echo "cpu $(awk -F': *' '/^model name/ { print $2; exit }' /proc/cpuinfo) ($(nproc) threads)"
  echo "mem_total_kib $(awk '/^MemTotal:/ { print $2 }' /proc/meminfo)"
  echo "mem_available_kib_start $(awk '/^MemAvailable:/ { print $2 }' /proc/meminfo)"
  echo "load_start $(cut -d' ' -f1-3 /proc/loadavg)"
  echo "lean_num_threads ${LEAN_NUM_THREADS:-unset}"
  echo "rattle_compiler_cache" "${XDG_CACHE_HOME:-$HOME/.cache}"/rattle-evm/rattle-*
} > "$out/env.txt"

failures=0
printf 'section\tmeasurement\tprofile\trun\twall_s\tpeak_rss_kib\texit\n' > "$out/timings.tsv"
# timed SECTION MEASUREMENT PROFILE RUN COMMAND...: run COMMAND under /usr/bin/time -v and record it.
timed() {
  local section=$1 name=$2 profile=$3 run=$4 status=0 log
  shift 4
  log=$out/logs/$section-$name-$profile-$run.txt
  /usr/bin/time -v -o "$log.time" "$@" > "$log" 2>&1 || status=$?
  local wall rss
  wall=$(awk -F': ' '/Elapsed \(wall clock\)/ { n = split($2, t, ":"); s = 0; for (i = 1; i <= n; i++) s = s * 60 + t[i]; print s }' "$log.time")
  rss=$(awk -F': ' '/Maximum resident set size/ { print $2 }' "$log.time")
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$section" "$name" "$profile" "$run" "$wall" "$rss" "$status" >> "$out/timings.tsv"
  printf '%-7s %-28s %-9s run %s: %8.2f s %9s KiB exit %s\n' "$section" "$name" "$profile" "$run" "$wall" "$rss" "$status"
  return "$status"
}

art=$out/artifacts
build_set() {
  local p
  for p in default optimized; do
    for c in counter token token_alt pool; do
      "$bin" build "rattle/examples/$c" --profile "$p" --out "$art/$p" > "$out/logs/setup-$p-$c.txt" 2>&1 ||
        die "build $c --profile $p failed"
    done
  done
}

section_bench() {
  local p i
  for p in default optimized; do
    for i in $(seq "$runs"); do
      timed bench benchmark "$p" "$i" "$bin" benchmark --profile "$p" --pool "$art/$p/pool" --token "$art/$p/token" \
        --token-alt "$art/$p/token_alt" --reference-pool tests/fixtures/pool/ReferencePool.sol \
        --reference-token tests/fixtures/token/ReferenceToken.sol --out "$out/bench/$p-run$i.json" \
        --markdown "$out/bench/$p-run$i.md"
    done
    for i in $(seq 2 "$runs"); do
      cmp -s "$out/bench/$p-run1.json" "$out/bench/$p-run$i.json" ||
        { echo "FAIL bench $p run $i differs from run 1"; failures=$((failures + 1)); }
    done
  done
}

section_warm() {
  local p i c contract=rattle/examples/pool/CONTRACT
  for p in default optimized; do
    for c in counter token pool; do
      for i in $(seq "$runs"); do
        timed warm "build-unchanged-$c" "$p" "$i" "$bin" build "rattle/examples/$c" --profile "$p" --out "$art/$p"
      done
    done
    cp "$contract" "$out/CONTRACT.orig"
    trap 'cp "$out/CONTRACT.orig" rattle/examples/pool/CONTRACT' EXIT
    for i in $(seq "$runs"); do
      echo "# RFC 0025 timing edit $p $i" >> "$contract"
      timed warm build-contract-edit-pool "$p" "$i" "$bin" build rattle/examples/pool --profile "$p" --out "$out/edit-$p-$i"
      cp "$out/CONTRACT.orig" "$contract"
    done
    trap - EXIT
    git diff --quiet -- "$contract" || die "$contract was not restored"
  done
}

section_clean() {
  local p i
  for i in $(seq "$runs"); do
    for p in default optimized; do
      (cd rattle && "$bazel_bin" clean) > "$out/logs/clean-bazel-$p-$i.txt" 2>&1 || die "bazel clean failed"
      timed clean build-clean-counter "$p" "$i" "$bin" build rattle/examples/counter --profile "$p" --out "$out/clean-$p-$i"
      timed clean build-cold-pool "$p" "$i" "$bin" build rattle/examples/pool --profile "$p" --out "$out/clean-$p-$i"
    done
  done
}

section_tests() {
  local p i c
  for p in default optimized; do
    for c in counter pool; do
      for i in $(seq "$runs"); do
        timed tests "test-$c" "$p" "$i" "$bin" test "rattle/examples/$c" --profile "$p" --out "$out/test-$p-$i"
      done
    done
  done
}

section_lean() {
  local i dir label
  for i in $(seq "$runs"); do
    for label in head base; do
      if [ "$label" = head ]; then dir=$root/verification; else [ -n "$base" ] || continue; dir=$base/verification; fi
      rm -rf "$dir/.lake"
      timed lean lake-build-clean "$label" "$i" env -C "$dir" lake build
      grep -E 'OptCorrect|Built rattle-verify' "$out/logs/lean-lake-build-clean-$label-$i.txt" || true
    done
  done
}

section_proofs() {
  local i
  for i in $(seq "$runs"); do
    timed proofs check-optimized-counter optimized "$i" verification/check.sh "$art/optimized/counter" --out "$out/check-$i"
  done
  for i in $(seq "$runs"); do
    timed proofs check-clean-optimized-counter optimized "$i" verification/check.sh "$art/optimized/counter" --clean \
      --out "$out/check-clean-$i"
  done
  for i in $(seq "$runs"); do
    timed proofs opt-mutants optimized "$i" verification/opt-mutants.sh "$art/optimized/counter" "$art/optimized/add_two" \
      "$art/default/counter" "$art/default/add_two" "$art/default/pool" "$art/default/token" "$art/default/token_alt"
  done
}

build_set
for p in default optimized; do
  "$bin" build rattle/examples/add_two --profile "$p" --out "$art/$p" > "$out/logs/setup-$p-add_two.txt" 2>&1 ||
    die "build add_two --profile $p failed"
done
for s in "${sections[@]}"; do "section_$s"; done

python3 -I - "$out/timings.tsv" > "$out/summary.tsv" <<'PY'
import csv, statistics, sys
groups = {}
for row in csv.DictReader(open(sys.argv[1]), delimiter="\t"):
    groups.setdefault((row["section"], row["measurement"], row["profile"]), []).append(row)
print("section\tmeasurement\tprofile\truns\tfailed\twall_min\twall_median\twall_max\trss_min_kib\trss_max_kib")
for key, rows in sorted(groups.items()):
    wall = [float(r["wall_s"]) for r in rows]
    rss = [int(r["peak_rss_kib"]) for r in rows]
    failed = sum(r["exit"] != "0" for r in rows)
    print("\t".join(key), len(rows), failed, f"{min(wall):.2f}", f"{statistics.median(wall):.2f}", f"{max(wall):.2f}",
          min(rss), max(rss), sep="\t")
PY
echo "load_end $(cut -d' ' -f1-3 /proc/loadavg)" >> "$out/env.txt"
column -t -s$'\t' "$out/summary.tsv"
echo "failures (benchmark JSON differences): $failures"
[ "$failures" -eq 0 ] && ! awk -F'\t' 'NR > 1 && $7 != 0 { bad = 1 } END { exit !bad }' "$out/timings.tsv"
