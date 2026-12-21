#!/bin/bash
# RFC 0025: rerun the exchange evidence in this directory from the repository and compare it with the copy
# committed here.
#
#   eval "$(scripts/setup-toolchain.sh --env)"
#   s=$(mktemp -d)
#   for p in default optimized; do
#     for c in token token_alt pool; do target/debug/rattle-evm build "rattle/examples/$c" --profile "$p" --out "$s/$p"; done
#   done
#   verification/evidence/rfc-0025/exchange/run.sh "$s/default" "$s/optimized" "$s/exchange"
#
# DEFAULT_DIR and OPT_DIR hold token/, token_alt/ and pool/ built with each profile. OUT must not exist. Each
# Anvil script runs on its own fresh loopback node started with --steps-tracing. The Lean files are checked
# with the repository's verification/ project after their embedded optimized runtimes are compared with
# OPT_DIR's runtime.hex. Exits 0 only when every script succeeds and every output equals the committed copy.
set -euo pipefail
dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
# shellcheck source=verification/lib.sh
source "$dir/../../../lib.sh"
usage="usage: verification/evidence/rfc-0025/exchange/run.sh DEFAULT_DIR OPT_DIR OUT"
(($# == 3)) || die "$usage"
def=$(cd "$1" && pwd -P)
opt=$(cd "$2" && pwd -P)
out=$(fresh_out "$3")
require_tools python3 jq
require_anvil
mkdir -p "$out"

for c in token token_alt pool; do
  [[ $(jq -r '.evm.profile // "default"' "$def/$c/build.json") == default ]] || die "$def/$c is not a default build"
  [[ $(jq -r '.evm.profile // "default"' "$opt/$c/build.json") == optimized ]] || die "$opt/$c is not an optimized build"
done

# Each Python script gets a fresh node, so contract addresses and gas do not depend on the order they run in.
anvil_pid=""
trap '[[ -z $anvil_pid ]] || kill "$anvil_pid" 2>/dev/null || true' EXIT
with_node() {
  local log=$out/anvil-$1.log port="" _
  shift
  anvil --host 127.0.0.1 --port 0 --hardfork cancun --steps-tracing >"$log" 2>&1 &
  anvil_pid=$!
  for _ in $(seq 100); do
    port=$(sed -n 's/^Listening on 127\.0\.0\.1:\([0-9]*\)$/\1/p' "$log" | head -1)
    [[ -z $port ]] || break
    sleep 0.1
  done
  [[ -n $port ]] || { cat "$log" >&2; die "could not start anvil on loopback"; }
  local status=0
  "$@" "http://127.0.0.1:$port" || status=$?
  kill "$anvil_pid" 2>/dev/null || true
  wait "$anvil_pid" 2>/dev/null || true
  anvil_pid=""
  return "$status"
}
compare() { python3 -I "$dir/exchange_compare.py" "$1" "$def" "$opt" "$out/exchange_results.json" >"$out/exchange_compare.out"; }
cover() { python3 -I "$dir/path_cover.py" "$1" "$def" "$opt" >"$out/path_cover.out"; }
borrow() { python3 -I "$dir/borrow_anvil.py" "$1" "$def" "$opt" >"$out/borrow_anvil.out"; }
opsem() { python3 -I "$dir/opsem.py" "$1" >"$out/opsem.out"; }

failures=0
step() {
  local name=$1
  shift
  if "$@"; then echo "ok   $name"; else echo "FAIL $name"; failures=$((failures + 1)); fi
}

# The runtimes, then the creation code: a creation scan runs past the init code into the appended runtime
# unless an INVALID separates them.
args=()
for c in pool token token_alt; do args+=("$c-optimized=$opt/$c/runtime.hex"); done
for c in pool token token_alt; do args+=("$c-default=$def/$c/runtime.hex"); done
for c in pool token token_alt; do args+=("$c-optimized-creation=$opt/$c/creation.hex"); done
for c in pool token token_alt; do args+=("$c-default-creation=$def/$c/creation.hex"); done
scan() { python3 -I "$dir/opscan.py" "${args[@]}" >"$out/opscan.txt"; }
step opscan scan
step exchange_compare with_node compare compare
step path_cover with_node cover cover
step borrow_anvil with_node borrow borrow
step opsem with_node opsem opsem

# The Lean reproducers describe the optimized bytes they embed: require those to be OPT_DIR's.
for f in Repro25.lean Repro25Eval.lean; do
  for pair in tokenOpt:token poolOpt:pool; do
    want=$(tr -d '\n' <"$opt/${pair#*:}/runtime.hex")
    if [[ $(python3 -I "$dir/lean_bytes.py" "$dir/$f" "${pair%%:*}") == "${want#0x}" ]]; then
      echo "ok   $f ${pair%%:*} equals $opt/${pair#*:}/runtime.hex"
    else
      echo "FAIL $f ${pair%%:*} differs from $opt/${pair#*:}/runtime.hex"; failures=$((failures + 1))
    fi
  done
done
use_pinned_lean
lean_check() {
  (cd "$here" && lake build RattleVerify.Multi RattleVerify.Keccak RattleVerify.PoolBytes RattleVerify.TokenBytes \
    RattleVerify.TokenAltBytes >/dev/null && lake env lean "$dir/Repro25.lean") >"$out/repro25.out" 2>&1 &&
    echo "Repro25.lean: kernel-checked, no errors" >>"$out/repro25.out"
}
step Repro25.lean lean_check
lean_eval() { (cd "$here" && lake env lean "$dir/Repro25Eval.lean") >"$out/repro25_eval.out" 2>&1; }
step Repro25Eval.lean lean_eval

for f in exchange_compare.out exchange_results.json opscan.txt path_cover.out borrow_anvil.out opsem.out repro25.out repro25_eval.out; do
  if [[ ! -f $dir/$f ]]; then
    echo "FAIL $f has no committed copy"; failures=$((failures + 1))
  elif cmp -s "$dir/$f" "$out/$f"; then
    echo "same $f"
  else
    echo "DIFF $f"; diff -u "$dir/$f" "$out/$f" | head -20 || true; failures=$((failures + 1))
  fi
done
echo "failures: $failures"
((failures == 0))
