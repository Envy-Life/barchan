#!/usr/bin/env bash
# Negative and positive controls for RFC 0020's three-contract swap settlement proof binding.
#
#   verification/swap-mutants.sh <pool-dir> <token-dir> <token-alt-dir> <pool-alt-dir>
#
# Exercises:
#   1. Positive controls: (pool, token, token_alt) and (pool, token_alt, token) with three
#      distinct nonzero addresses produce valid reports bound to the matching theorems.
#   2. Mutated and substituted runtimes at every position (pool, token_x, token_y) after
#      resealing build.json digests, plus pool_alt in the pool position (ABI_MISMATCH).
#   3. Kernel rejection on a 1-byte mutated token_alt runtime (balance root 0x03 -> 0x04 in
#      transfer at 0x02b3) inside an isolated copy of the proof project with regenerated decode
#      facts, followed by clean restoration verifying TokenAltCorrect still builds.
#   4. Address controls: equal pairs (pool==x, pool==y, x==y), zero address (ADDRESS_MISMATCH),
#      and malformed or uppercase addresses (ADDRESS_FORMAT).
#   5. Plan, digest, and report-path controls: mutated token_alt storage root (PLAN_MISMATCH),
#      swapped pool reserve roots (PLAN_MISMATCH), tampered non-state pool EVM.json metadata
#      (PLAN_MISMATCH), unresealed stale digest (DIGEST_MISMATCH), and --out pointing inside
#      token_alt through a symlink (refused, exit 1, nothing written).
#
# Exit 0 only when every control behaves as expected.
set -euo pipefail

# shellcheck source=verification/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

usage="usage: swap-mutants.sh <pool-dir> <token-dir> <token-alt-dir> <pool-alt-dir>"
(($# == 4)) || die "$usage"
pool=$(cd "$1" && pwd -P)
token=$(cd "$2" && pwd -P)
token_alt=$(cd "$3" && pwd -P)
pool_alt=$(cd "$4" && pwd -P)

use_pinned_lean
require_tools jq python3 sha256sum realpath

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
prepared_env=$work/env
"$here/check.sh" --prepare-env "$prepared_env" >"$work/build.log" 2>&1 || { cat "$work/build.log" >&2; exit 1; }
verify=$here/.lake/build/bin/barchan-verify
failures=0

addr_p="0x1111111111111111111111111111111111111111"
addr_x="0x2222222222222222222222222222222222222222"
addr_y="0x3333333333333333333333333333333333333333"
addr_zero="0x0000000000000000000000000000000000000000"

report() {
  if (($1)); then echo "ok   $2"; else echo "FAIL $2"; failures=$((failures + 1)); fi
}

# swap_check_code <pool> <x> <y> <p_addr> <x_addr> <y_addr> [out-dir]:
# runs check.sh --swap and prints `exit 0`, the MISMATCH code (on exit 2), or `exit N: <last line of stderr>`.
swap_check_code() {
  local p=$1 x=$2 y=$3 pa=$4 xa=$5 ya=$6
  local out_dir=${7:-"$work/report-$RANDOM-$RANDOM"}
  local status=0 err
  err=$("$here/check.sh" --prepared-env "$prepared_env" --swap "$p" "$x" "$y" \
    --pool-addr "$pa" --token-x-addr "$xa" --token-y-addr "$ya" \
    --out "$out_dir" 2>&1 >/dev/null) || status=$?
  if ((status == 2)); then
    grep -oE '^MISMATCH [A-Z_]+' <<<"$err" | head -1 | cut -d' ' -f2
  elif ((status == 0)); then
    echo "exit 0"
  else
    echo "exit $status: $(tail -n 1 <<<"$err")"
  fi
}

# patch_byte <runtime.hex> <offset-hex> <old-byte-hex> <new-byte-hex>
patch_byte() {
  python3 - "$1" "$2" "$3" "$4" <<'PY'
import sys
path, off_s, old_s, new_s = sys.argv[1:]
off = int(off_s, 16)
old = int(old_s, 16)
new = int(new_s, 16)
rt = bytearray.fromhex(open(path).read().strip().removeprefix("0x"))
assert rt[off] == old, f"{path}: byte 0x{off:x} is 0x{rt[off]:02x}, expected 0x{old:02x}"
rt[off] = new
open(path, "w").write("0x" + rt.hex() + "\n")
PY
}

# literal_token_alt <TokenAltBytes.lean> <runtime.hex>: replace the literal, keeping header.
literal_token_alt() {
  python3 - "$@" <<'PY'
import re, sys
path, rt = sys.argv[1:]
src = open(path).read()
b = bytes.fromhex(open(rt).read().strip().removeprefix("0x"))
rows = [", ".join(f"0x{x:02x}" for x in b[i:i + 16]) for i in range(0, len(b), 16)]
lst = "[\n  " + ",\n  ".join(rows) + "]"
src, n = re.subn(r"(def tokenAlt : List UInt8 := )\[[^\]]*\]", lambda m: m.group(1) + lst, src)
assert n == 1, "tokenAlt"
open(path, "w").write(src)
PY
}

# --- 1. Positive controls -----------------------------------------------------------------------
rep1=$work/pos-token-tokenAlt
got=$(swap_check_code "$pool" "$token" "$token_alt" "$addr_p" "$addr_x" "$addr_y" "$rep1")
ok=0
if [[ $got == "exit 0" ]] && jq -e '
  .result == "proved" and
  .theorem == "BarchanVerify.Proof.SwapSettlement.swapXForY_settlement_token_tokenAlt" and
  (.theorems | length) == 10 and
  .contracts.pool.crate == "pool" and
  .contracts.token_x.crate == "token" and
  .contracts.token_y.crate == "token_alt" and
  .contracts.pool.address == "0x1111111111111111111111111111111111111111" and
  .contracts.token_x.address == "0x2222222222222222222222222222222222222222" and
  .contracts.token_y.address == "0x3333333333333333333333333333333333333333"
' "$rep1/report.json" >/dev/null 2>&1; then
  ok=1
fi
report $ok "positive (pool, token, token_alt): check.sh --swap $got (expected exit 0 + valid report.json)"

rep2=$work/pos-tokenAlt-token
got=$(swap_check_code "$pool" "$token_alt" "$token" "$addr_p" "$addr_x" "$addr_y" "$rep2")
ok=0
if [[ $got == "exit 0" ]] && jq -e '
  .result == "proved" and
  .theorem == "BarchanVerify.Proof.SwapSettlement.swapXForY_settlement_tokenAlt_token" and
  (.theorems | length) == 10 and
  .contracts.token_x.crate == "token_alt" and
  .contracts.token_y.crate == "token"
' "$rep2/report.json" >/dev/null 2>&1; then
  ok=1
fi
report $ok "positive (pool, token_alt, token): check.sh --swap $got (expected exit 0 + valid report.json)"

# --- 2. Mutated & substituted runtimes at every position (digests resealed) ---------------------
# Pool position: 1-byte mutation in pool/runtime.hex (0x09ac reserveX root 0x02 -> 0x03).
d=$work/pool-mut1
cp -r "$pool" "$d"
patch_byte "$d/runtime.hex" 0x09ac 0x02 0x03
reseal "$d"
got=$(swap_check_code "$d" "$token" "$token_alt" "$addr_p" "$addr_x" "$addr_y")
report "$([[ $got == RUNTIME_NOT_PROVED ]] && echo 1 || echo 0)" \
  "pool-1byte-mutated: $got (expected RUNTIME_NOT_PROVED)"

# Pool position: pool_alt directory -> ABI_MISMATCH.
got=$(swap_check_code "$pool_alt" "$token" "$token_alt" "$addr_p" "$addr_x" "$addr_y")
report "$([[ $got == ABI_MISMATCH ]] && echo 1 || echo 0)" \
  "pool-pos-pool_alt-dir: $got (expected ABI_MISMATCH)"

# Pool position: pool_alt runtime copied into pool dir + resealed -> RUNTIME_NOT_PROVED.
d=$work/pool-with-pool_alt-rt
cp -r "$pool" "$d"
cp "$pool_alt/runtime.hex" "$d/runtime.hex"
reseal "$d"
got=$(swap_check_code "$d" "$token" "$token_alt" "$addr_p" "$addr_x" "$addr_y")
report "$([[ $got == RUNTIME_NOT_PROVED ]] && echo 1 || echo 0)" \
  "pool-pos-pool_alt-runtime: $got (expected RUNTIME_NOT_PROVED)"

# Pool position: token runtime copied into pool dir + resealed -> RUNTIME_NOT_PROVED.
d=$work/pool-with-token-rt
cp -r "$pool" "$d"
cp "$token/runtime.hex" "$d/runtime.hex"
reseal "$d"
got=$(swap_check_code "$d" "$token" "$token_alt" "$addr_p" "$addr_x" "$addr_y")
report "$([[ $got == RUNTIME_NOT_PROVED ]] && echo 1 || echo 0)" \
  "pool-pos-token-runtime: $got (expected RUNTIME_NOT_PROVED)"

# Token X position: 1-byte mutation in token/runtime.hex (0x02b3 balance root 0x01 -> 0x03).
d=$work/token-x-mut1
cp -r "$token" "$d"
patch_byte "$d/runtime.hex" 0x02b3 0x01 0x03
reseal "$d"
got=$(swap_check_code "$pool" "$d" "$token_alt" "$addr_p" "$addr_x" "$addr_y")
report "$([[ $got == RUNTIME_NOT_PROVED ]] && echo 1 || echo 0)" \
  "token_x-1byte-mutated: $got (expected RUNTIME_NOT_PROVED)"

# Token X position: token_alt runtime copied into token dir + resealed -> RUNTIME_NOT_PROVED.
d=$work/token-x-with-alt-rt
cp -r "$token" "$d"
cp "$token_alt/runtime.hex" "$d/runtime.hex"
reseal "$d"
got=$(swap_check_code "$pool" "$d" "$token_alt" "$addr_p" "$addr_x" "$addr_y")
report "$([[ $got == RUNTIME_NOT_PROVED ]] && echo 1 || echo 0)" \
  "token_x-pos-token_alt-runtime: $got (expected RUNTIME_NOT_PROVED)"

# Token Y position: 1-byte mutation in token_alt/runtime.hex (0x02b3 balance root 0x03 -> 0x04).
d_alt_mut=$work/token-y-mut1
cp -r "$token_alt" "$d_alt_mut"
patch_byte "$d_alt_mut/runtime.hex" 0x02b3 0x03 0x04
reseal "$d_alt_mut"
got=$(swap_check_code "$pool" "$token" "$d_alt_mut" "$addr_p" "$addr_x" "$addr_y")
report "$([[ $got == RUNTIME_NOT_PROVED ]] && echo 1 || echo 0)" \
  "token_y-1byte-mutated: $got (expected RUNTIME_NOT_PROVED)"

# Token Y position: token runtime copied into token_alt dir + resealed -> RUNTIME_NOT_PROVED.
d=$work/token-y-with-token-rt
cp -r "$token_alt" "$d"
cp "$token/runtime.hex" "$d/runtime.hex"
reseal "$d"
got=$(swap_check_code "$pool" "$token" "$d" "$addr_p" "$addr_x" "$addr_y")
report "$([[ $got == RUNTIME_NOT_PROVED ]] && echo 1 || echo 0)" \
  "token_y-pos-token-runtime: $got (expected RUNTIME_NOT_PROVED)"

# --- 3. Kernel rejection on mutated token_alt runtime (isolated proof project copy) -------------
kernel=$work/kernel
copy_proof_project "$kernel"
cp "$kernel/BarchanVerify/TokenAltBytes.lean" "$work/TokenAltBytes.orig"
cp "$kernel/BarchanVerify/Proof/TokenAltDecode.lean" "$work/TokenAltDecode.orig"

# Verify literal rewrite and token-alt-decode-facts round-trip cleanly before mutating.
literal_token_alt "$kernel/BarchanVerify/TokenAltBytes.lean" "$token_alt/runtime.hex"
cmp -s "$kernel/BarchanVerify/TokenAltBytes.lean" "$work/TokenAltBytes.orig" ||
  { echo "FAIL literal_token_alt does not reproduce TokenAltBytes.lean" >&2; exit 1; }
"$verify" token-alt-decode-facts "$token_alt/runtime.hex" | cmp -s - "$work/TokenAltDecode.orig" ||
  { echo "FAIL token-alt-decode-facts does not reproduce TokenAltDecode.lean" >&2; exit 1; }

# Apply the 1-byte token_alt mutation (balance root 0x03 -> 0x04 in transfer) and rebuild.
literal_token_alt "$kernel/BarchanVerify/TokenAltBytes.lean" "$d_alt_mut/runtime.hex"
"$verify" token-alt-decode-facts "$d_alt_mut/runtime.hex" >"$kernel/BarchanVerify/Proof/TokenAltDecode.lean"
if (cd "$kernel" && lake build BarchanVerify.Proof.TokenAltCorrect >"$work/kernel-mut.log" 2>&1); then
  report 0 "kernel-token_alt-mutated: KERNEL ACCEPTS (expected failure)"
else
  # A build that dies for another reason logs no error in a proof about these bytes.
  at=$(grep -oE 'error: BarchanVerify/[A-Za-z/]+\.lean:[0-9]+' "$work/kernel-mut.log" | head -1 | sed 's/^error: //' || true)
  [[ $at == BarchanVerify/Proof/TokenAlt* ]] || cat "$work/kernel-mut.log" >&2
  report "$([[ $at == BarchanVerify/Proof/TokenAlt* ]] && echo 1 || echo 0)" \
    "kernel-token_alt-mutated: kernel rejects at ${at:-nowhere} (expected BarchanVerify/Proof/TokenAlt*)"
fi

# Restore unmodified files in the isolated copy and verify TokenAltCorrect builds cleanly again.
cp "$work/TokenAltBytes.orig" "$kernel/BarchanVerify/TokenAltBytes.lean"
cp "$work/TokenAltDecode.orig" "$kernel/BarchanVerify/Proof/TokenAltDecode.lean"
if (cd "$kernel" && lake build BarchanVerify.Proof.TokenAltCorrect >"$work/kernel-restore.log" 2>&1); then
  report 1 "kernel-token_alt-restored: unmodified TokenAltCorrect builds cleanly"
else
  cat "$work/kernel-restore.log" >&2
  report 0 "kernel-token_alt-restored: unmodified TokenAltCorrect failed to build"
fi

# --- 4. Address controls ------------------------------------------------------------------------
got=$(swap_check_code "$pool" "$token" "$token_alt" "$addr_p" "$addr_p" "$addr_y")
report "$([[ $got == ADDRESS_MISMATCH ]] && echo 1 || echo 0)" \
  "addr-pool-eq-token_x: $got (expected ADDRESS_MISMATCH)"

got=$(swap_check_code "$pool" "$token" "$token_alt" "$addr_p" "$addr_x" "$addr_p")
report "$([[ $got == ADDRESS_MISMATCH ]] && echo 1 || echo 0)" \
  "addr-pool-eq-token_y: $got (expected ADDRESS_MISMATCH)"

got=$(swap_check_code "$pool" "$token" "$token_alt" "$addr_p" "$addr_x" "$addr_x")
report "$([[ $got == ADDRESS_MISMATCH ]] && echo 1 || echo 0)" \
  "addr-token_x-eq-token_y: $got (expected ADDRESS_MISMATCH)"

got=$(swap_check_code "$pool" "$token" "$token_alt" "$addr_p" "$addr_zero" "$addr_y")
report "$([[ $got == ADDRESS_MISMATCH ]] && echo 1 || echo 0)" \
  "addr-zero: $got (expected ADDRESS_MISMATCH)"

got=$(swap_check_code "$pool" "$token" "$token_alt" "0x1234" "$addr_x" "$addr_y")
report "$([[ $got == ADDRESS_FORMAT ]] && echo 1 || echo 0)" \
  "addr-short: $got (expected ADDRESS_FORMAT)"

got=$(swap_check_code "$pool" "$token" "$token_alt" "$addr_p" "0xAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" "$addr_y")
report "$([[ $got == ADDRESS_FORMAT ]] && echo 1 || echo 0)" \
  "addr-uppercase: $got (expected ADDRESS_FORMAT)"

# --- 5. Plan, digest, and report-path controls --------------------------------------------------
# token_alt with mutated storage root (7 -> 8) in EVM.json + build.json, resealed -> PLAN_MISMATCH.
d=$work/token-alt-bad-root
cp -r "$token_alt" "$d"
for f in EVM.json build.json; do
  state=$([[ $f == EVM.json ]] && echo .state || echo .wrapper.state)
  jq "(${state}[] | select(.name == \"supply\") | .root) = 8" \
    "$d/$f" >"$d/$f.tmp" && mv "$d/$f.tmp" "$d/$f"
done
reseal "$d"
got=$(swap_check_code "$pool" "$token" "$d" "$addr_p" "$addr_x" "$addr_y")
report "$([[ $got == PLAN_MISMATCH ]] && echo 1 || echo 0)" \
  "token_alt-mutated-root: $got (expected PLAN_MISMATCH)"

# pool with swapped reserve roots (2 <-> 3) in EVM.json + build.json, resealed -> PLAN_MISMATCH.
d=$work/pool-swapped-roots
cp -r "$pool" "$d"
for f in EVM.json build.json; do
  state=$([[ $f == EVM.json ]] && echo .state || echo .wrapper.state)
  jq "(${state}[] | select(.name == \"reserveX\") | .root) = 3 | (${state}[] | select(.name == \"reserveY\") | .root) = 2" \
    "$d/$f" >"$d/$f.tmp" && mv "$d/$f.tmp" "$d/$f"
done
reseal "$d"
got=$(swap_check_code "$d" "$token" "$token_alt" "$addr_p" "$addr_x" "$addr_y")
report "$([[ $got == PLAN_MISMATCH ]] && echo 1 || echo 0)" \
  "pool-swapped-roots: $got (expected PLAN_MISMATCH)"

# pool with tampered non-state EVM.json metadata (event name) + resealed -> PLAN_MISMATCH.
d=$work/pool-tampered-meta
cp -r "$pool" "$d"
for f in EVM.json build.json; do
  events=$([[ $f == EVM.json ]] && echo .events || echo .wrapper.events)
  jq "(${events}[] | select(.name == \"Swap\") | .name) = \"SwapTampered\"" \
    "$d/$f" >"$d/$f.tmp" && mv "$d/$f.tmp" "$d/$f"
done
reseal "$d"
got=$(swap_check_code "$d" "$token" "$token_alt" "$addr_p" "$addr_x" "$addr_y")
report "$([[ $got == PLAN_MISMATCH ]] && echo 1 || echo 0)" \
  "pool-tampered-plan-metadata: $got (expected PLAN_MISMATCH)"

# Stale digest in token_alt (unresealed) -> DIGEST_MISMATCH.
d=$work/token-alt-stale
cp -r "$token_alt" "$d"
patch_byte "$d/runtime.hex" 0x02b3 0x03 0x04
got=$(swap_check_code "$pool" "$token" "$d" "$addr_p" "$addr_x" "$addr_y")
report "$([[ $got == DIGEST_MISMATCH ]] && echo 1 || echo 0)" \
  "token_alt-stale-digest: $got (expected DIGEST_MISMATCH)"

# Report --out pointing inside token_alt via a symlink -> refused (exit 1, nothing written).
d=$work/token-alt-target
cp -r "$token_alt" "$d"
ln -s "$d" "$work/alt-link"
before_count=$(find "$d" -mindepth 1 | wc -l)
got=$(swap_check_code "$pool" "$token" "$d" "$addr_p" "$addr_x" "$addr_y" "$work/alt-link/injected-report")
after_count=$(find "$d" -mindepth 1 | wc -l)
ok=0
if [[ $got == "exit 1: error: the results must not be written inside "* && $before_count == "$after_count" && ! -e "$d/injected-report" ]]; then
  ok=1
fi
report $ok "out-inside-token_alt-symlink: $got, files $before_count->$after_count (expected exit 1, nothing written)"

# Existing report directory cannot be reused or overwritten -> REPORT_EXISTS.
got=$(swap_check_code "$pool" "$token" "$token_alt" "$addr_p" "$addr_x" "$addr_y" "$rep1")
report "$([[ $got == REPORT_EXISTS ]] && echo 1 || echo 0)" \
  "report-reuse: $got (expected REPORT_EXISTS)"

if ((failures)); then echo "$failures control(s) misbehaved" >&2; exit 1; fi
echo "all swap controls behave as expected"
