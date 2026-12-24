#!/bin/bash
# RFC 0022: run a reproducible differential testing campaign and controlled fault-injection self-checks.
#
#   scripts/diff-campaign.sh <OUT_DIR> [--seed SEED] [--count N] [--anvil-limit M] [--rattle-limit R]
#                                      [--profile default|optimized]
#
# Defaults: --seed 20261221 --count 2500 --anvil-limit 500 --rattle-limit 12 --profile default.
# Sources scripts/setup-toolchain.sh --env when BARCHAN_SOLC or BARCHAN_ANVIL is unset.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"

die() { echo "error: $*" >&2; exit 1; }
usage() { sed -n '2,8s/^# \{0,1\}//p' "$0"; }

is_uint() { [[ $1 =~ ^[0-9]+$ ]]; }

seed=20261221
count=2500
anvil_limit=500
rattle_limit=12
profile=default
out_dir=""

while (($# > 0)); do
  case $1 in
    --seed)
      (($# >= 2)) || die "--seed requires a value"
      is_uint "$2" || die "--seed must be a non-negative integer: $2"
      seed=$2
      shift 2
      ;;
    --count)
      (($# >= 2)) || die "--count requires a value"
      is_uint "$2" || die "--count must be a non-negative integer: $2"
      count=$2
      shift 2
      ;;
    --anvil-limit)
      (($# >= 2)) || die "--anvil-limit requires a value"
      is_uint "$2" || die "--anvil-limit must be a non-negative integer: $2"
      anvil_limit=$2
      shift 2
      ;;
    --rattle-limit)
      (($# >= 2)) || die "--rattle-limit requires a value"
      is_uint "$2" || die "--rattle-limit must be a non-negative integer: $2"
      rattle_limit=$2
      shift 2
      ;;
    --profile)
      (($# >= 2)) || die "--profile requires a value"
      [[ $2 == default || $2 == optimized ]] || die "--profile must be default or optimized: $2"
      profile=$2
      shift 2
      ;;
    -h | --help)
      usage
      exit 0
      ;;
    -*)
      die "unknown option: $1"
      ;;
    *)
      [[ -z $out_dir ]] || die "unexpected positional argument: $1"
      out_dir=$1
      shift
      ;;
  esac
done

[[ -n $out_dir ]] || { usage >&2; exit 2; }
out_dir=$(realpath -m -- "$out_dir")
mkdir -p "$out_dir"

if [[ -z ${BARCHAN_SOLC:-} || -z ${BARCHAN_ANVIL:-} ]] ||
  { ((rattle_limit > 0)) && [[ -z ${BARCHAN_BAZEL:-} ]]; }; then
  eval "$("$root/scripts/setup-toolchain.sh" --env)"
fi

require_tool() {
  local label=$1 path=$2
  if [[ -x $path ]] || command -v "$path" > /dev/null 2>&1; then
    return 0
  fi
  die "missing $label ($path); run scripts/setup-toolchain.sh first"
}

require_tool solc "$BARCHAN_SOLC"
require_tool anvil "$BARCHAN_ANVIL"
if ((rattle_limit > 0)); then
  require_tool bazel "$BARCHAN_BAZEL"
fi

cargo build --locked --release --bin barchan
target_dir=${CARGO_TARGET_DIR:-$root/target}
bin=$target_dir/release/barchan

# run_fault_check FAULT DIR REPRO_FILE: runs controlled fault injection, verifies detection & reduction, then replays standalone.
run_fault_check() {
  local fault=$1 dir=$2 repro_file=$3
  rm -rf "$dir"
  echo "==> Running controlled fault self-check ($fault)"
  if "$bin" diff \
    --seed "$seed" \
    --count 30 \
    --mode fast \
    --anvil-limit 30 \
    --profile "$profile" \
    --fault "$fault" \
    --out "$dir"; then
    die "controlled $fault fault injection did not trigger a disagreement"
  fi
  local matches=()
  shopt -s nullglob
  matches=("$dir"/repro_*_"$fault".json)
  shopt -u nullglob
  ((${#matches[@]} == 1)) || die "expected 1 $fault reproducer in $dir, found ${#matches[@]}"
  local repro=${matches[0]}
  printf '%s\n' "$repro" > "$repro_file"
  echo "==> Replaying saved $fault reproducer standalone: $repro"
  "$bin" replay "$repro" --expect-disagreement
}

log_dir=$(mktemp -d)
cleanup() {
  rm -rf "$log_dir"
}
trap cleanup EXIT

# 1. Main seeded differential campaign.
(
  echo "==> Running RFC 0022 differential campaign (seed=$seed, count=$count, anvil_limit=$anvil_limit, rattle_limit=$rattle_limit, profile=$profile)"
  "$bin" diff \
    --seed "$seed" \
    --count "$count" \
    --mode anvil \
    --anvil-limit "$anvil_limit" \
    --rattle-limit "$rattle_limit" \
    --profile "$profile" \
    --out "$out_dir/campaign"
) > "$log_dir/step1.log" 2>&1 &
pid1=$!

# 2. Controlled wrong-result fault injection, shrinking, and standalone replay.
(
  run_fault_check wrong-result "$out_dir/fault-wrong-result" "$log_dir/step2.repro"
) > "$log_dir/step2.log" 2>&1 &
pid2=$!

# 3. Controlled wrong-admission fault injection, shrinking, and standalone replay.
(
  run_fault_check wrong-admission "$out_dir/fault-wrong-admission" "$log_dir/step3.repro"
) > "$log_dir/step3.log" 2>&1 &
pid3=$!

rc1=0
wait "$pid1" || rc1=$?
rc2=0
wait "$pid2" || rc2=$?
rc3=0
wait "$pid3" || rc3=$?

cat "$log_dir/step1.log"
cat "$log_dir/step2.log"
cat "$log_dir/step3.log"

if ((rc1 != 0 || rc2 != 0 || rc3 != 0)); then
  exit $((rc1 != 0 ? rc1 : (rc2 != 0 ? rc2 : rc3)))
fi

wr_repro=$(< "$log_dir/step2.repro")
wa_repro=$(< "$log_dir/step3.repro")

echo ""
echo "RFC 0022 differential campaign summary:"
echo "  campaign report (md):   $out_dir/campaign/report.md"
echo "  campaign report (json): $out_dir/campaign/report.json"
echo "  wrong-result repro:     $wr_repro"
echo "  wrong-admission repro:  $wa_repro"
