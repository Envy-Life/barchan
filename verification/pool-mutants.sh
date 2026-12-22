#!/usr/bin/env bash
# Negative controls for the RFC 0018 pool swap theorems.
#
#   verification/pool-mutants.sh <pool-dir> <pool_alt-dir> <token-dir>
#
# Two runtime mutants of the pool, each a bug the swap theorems exclude:
#
#   fee-less        swap_quote and swap_settle multiply by 1000 where they multiply by 997
#                   (the four PUSH2 0x03e5 at 0x0cc8, 0x0cd1, 0x0dcc and 0x0dd5 → 0x03e8)
#   swapped-slots   swapXForY writes x + d to reserveY and y − out to reserveX
#                   (0x09ab PUSH1 0x02 ↔ 0x09b2 PUSH1 0x03)
#
# and two substituted runtimes: pool_alt's bytes and the token's bytes in the pool build. Each must
# (a) fail check.sh with RUNTIME_NOT_PROVED and (b) break the kernel proof when its bytes replace
# the literal in a copy of the proof project. The copy regenerates the decode facts from the new
# bytes, so the failure is in the path proofs, not in a stale fact. The configuration controls:
# the pool_alt build (its endpoints are listed in another order: ABI_MISMATCH), a resealed abi.json
# change on the proved pool (ABI_MISMATCH), and the pool build with reserveX and reserveY at swapped
# roots (PLAN_MISMATCH). Exit 0 only when every control
# behaves as expected. The kernel controls rebuild the pool decode
# facts and swap proofs, up to LEAN_NUM_THREADS (default 4) at once.
set -euo pipefail

# shellcheck source=verification/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"
usage="usage: pool-mutants.sh <pool-dir> <pool_alt-dir> <token-dir>"
(($# == 3)) || die "$usage"
pool=$(cd "$1" && pwd); pool_alt=$(cd "$2" && pwd); token=$(cd "$3" && pwd)

use_pinned_lean
require_tools jq python3 sha256sum realpath
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
prepared_env=$work/env
"$here/check.sh" --prepare-env "$prepared_env" >"$work/build.log" 2>&1 || { cat "$work/build.log" >&2; exit 1; }
verify=$here/.lake/build/bin/barchan-verify
failures=0

# mutate <dir> <name>: rewrite runtime.hex with mutant <name>. The creation code is left as built;
# no theorem covers it.
mutate() {
  python3 - "$1" "$2" <<'PY'
import sys
d, name = sys.argv[1], sys.argv[2]
rt = bytearray.fromhex(open(f"{d}/runtime.hex").read().strip().removeprefix("0x"))
def patch(off, old, new):
    assert rt[off:off + len(old)] == bytes(old), f"{name}: byte 0x{off:x} is {rt[off:off+len(old)].hex()}"
    rt[off:off + len(old)] = bytes(new)
if name == "fee-less":
    for off in (0x0cc8, 0x0cd1, 0x0dcc, 0x0dd5):
        patch(off, [0x61, 0x03, 0xe5], [0x61, 0x03, 0xe8])
elif name == "swapped-slots":
    patch(0x09ab, [0x60, 0x02], [0x60, 0x03]); patch(0x09b2, [0x60, 0x03], [0x60, 0x02])
else:
    sys.exit(f"unknown mutant {name}")
open(f"{d}/runtime.hex", "w").write("0x" + rt.hex() + "\n")
PY
}

# literal <PoolBytes.lean> <runtime.hex>: replace the chunked literal, keeping the module comment.
literal() {
  python3 - "$@" <<'PY'
import sys
path, rt = sys.argv[1:]
src = open(path).read()
head = src[:src.index("namespace BarchanVerify.Runtimes")]
b = bytes.fromhex(open(rt).read().strip().removeprefix("0x"))
CH = 512
chunks = [b[i:i + CH] for i in range(0, len(b), CH)]
out = [head + "namespace BarchanVerify.Runtimes\n"]
for k, c in enumerate(chunks):
    rows = ",\n".join("  " + ", ".join(f"0x{x:02x}" for x in c[i:i + 16]) for i in range(0, len(c), 16))
    out.append(f"/-- Bytes {k * CH:#06x} to {k * CH + len(c) - 1:#06x} of the pool runtime. -/\n"
               f"def poolChunk{k} : List UInt8 := [\n{rows}]\n")
n = len(chunks)
cat = " ++ (".join(f"poolChunk{k}" for k in range(n)) + ")" * (n - 1)
out.append(f"/-- RFC 0018's `pool` runtime, {len(b)} bytes. -/\ndef pool : List UInt8 :=\n  {cat}\n\n"
           "end BarchanVerify.Runtimes\n")
open(path, "w").write("\n".join(out))
PY
}

# The literal the kernel controls rewrite must round-trip.
cp "$here/BarchanVerify/PoolBytes.lean" "$work/PoolBytes.lean"
literal "$work/PoolBytes.lean" "$pool/runtime.hex"
cmp -s "$work/PoolBytes.lean" "$here/BarchanVerify/PoolBytes.lean" ||
  { echo "FAIL the literal rewrite does not reproduce PoolBytes.lean" >&2; exit 1; }
"$verify" pool-decode-facts "$pool/runtime.hex" | cmp -s - "$here/BarchanVerify/Proof/PoolDecode.lean" ||
  { echo "FAIL pool-decode-facts does not reproduce PoolDecode.lean" >&2; exit 1; }

# kernel_rejects <runtime.hex> <kernel>: the swap proofs in the project copy <kernel> fail over these bytes.
# Prints the first error location.
kernel_rejects() {
  local kernel=$2
  literal "$kernel/BarchanVerify/PoolBytes.lean" "$1"
  "$verify" pool-decode-facts "$1" >"$kernel/BarchanVerify/Proof/PoolDecode.lean"
  if (cd "$kernel" && lake build BarchanVerify.Proof.PoolCorrect >"$kernel.log" 2>&1); then
    return 1
  fi
  # Only an error counts: a build that dies for another reason may still have logged a warning's location.
  local at
  at=$(sed -nE '/^error: BarchanVerify/{s|^error: ([A-Za-z/]+\.lean:[0-9]+).*|\1|p;q}' "$kernel.log")
  [[ -n $at ]] && echo "$at"
}

# check_code <dir>: the MISMATCH code check.sh exits 2 with, or `exit N`.
check_code() {
  local status=0 err out
  out=$(mktemp -u "$work/report-XXXXXX")
  err=$("$here/check.sh" --prepared-env "$prepared_env" "$1" --out "$out" 2>&1 >/dev/null) || status=$?
  if ((status == 2)); then grep -oE '^MISMATCH [A-Z_]+' <<<"$err" | head -1 | cut -d' ' -f2
  else echo "exit $status"; fi
}

report() {
  if (($1)); then echo "ok   $2"; else echo "FAIL $2"; failures=$((failures + 1)); fi
}

# The proved build itself must bind.
got=$(check_code "$pool")
report "$([[ $got == "exit 0" ]] && echo 1 || echo 0)" "pool: check.sh $got (expected exit 0)"

# kernel_control <name> <kernel>: one runtime, on its own copies.
kernel_control() {
  local m=$1 d=$work/$1 ok=1 got line at
  cp -r "$pool" "$d"
  case $m in
    pool_alt-runtime) cp "$pool_alt/runtime.hex" "$d/runtime.hex" ;;
    token-runtime) cp "$token/runtime.hex" "$d/runtime.hex" ;;
    *) mutate "$d" "$m" ;;
  esac
  reseal "$d"
  got=$(check_code "$d")
  line="$m: check.sh $got"
  [[ $got == RUNTIME_NOT_PROVED ]] || ok=0
  if at=$(kernel_rejects "$d/runtime.hex" "$2"); then line+="; kernel rejects ($at)"
  else line+="; KERNEL ACCEPTS"; ok=0; fi
  report $ok "$line"
}
run_kernel_controls fee-less swapped-slots pool_alt-runtime token-runtime

got=$(check_code "$pool_alt")
report "$([[ $got == ABI_MISMATCH ]] && echo 1 || echo 0)" "pool_alt: check.sh $got (expected ABI_MISMATCH)"

# A resealed ABI change on the proved pool (swapXForY marked payable) must fail ABI_MISMATCH.
d=$work/abi-payable
cp -r "$pool" "$d"
jq '(.[] | select(.name == "swapXForY") | .stateMutability) = "payable"' \
  "$d/abi.json" >"$d/abi.json.tmp" && mv "$d/abi.json.tmp" "$d/abi.json"
reseal "$d"
got=$(check_code "$d")
report "$([[ $got == ABI_MISMATCH ]] && echo 1 || echo 0)" "abi-payable: check.sh $got (expected ABI_MISMATCH)"

# The plan with the reserve roots exchanged, in EVM.json and build.json alike.
d=$work/swapped-plan
cp -r "$pool" "$d"
for f in EVM.json build.json; do
  state=$([[ $f == EVM.json ]] && echo .state || echo .wrapper.state)
  jq "(${state}[] | select(.name == \"reserveX\") | .root) = 3 | (${state}[] | select(.name == \"reserveY\") | .root) = 2" \
    "$d/$f" >"$d/$f.tmp" && mv "$d/$f.tmp" "$d/$f"
done
reseal "$d"
got=$(check_code "$d")
report "$([[ $got == PLAN_MISMATCH ]] && echo 1 || echo 0)" "swapped-plan: check.sh $got (expected PLAN_MISMATCH)"

if ((failures)); then echo "$failures control(s) misbehaved" >&2; exit 1; fi
echo "all pool controls behave as expected"
