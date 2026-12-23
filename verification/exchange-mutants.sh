#!/usr/bin/env bash
# Negative controls for the full three-contract exchange lifecycle proof
# (`verification/check.sh --exchange`): RFC 0024's for default builds and RFC 0033's for optimized ones.
#
#   verification/exchange-mutants.sh <pool-dir> <token-dir> <token_alt-dir> <pool_alt-dir> \
#     [<opt-pool-dir> <opt-token-dir> <opt-token_alt-dir>]
#
# The last three are real `--profile optimized` builds. Without them the optimized controls (7) are
# reported as skipped.
#
# Verifies:
#   1. Both token orders (`(pool, token, token_alt)` and `(pool, token_alt, token)`) bind cleanly
#      with exact creation and runtime bytes, reporting `schema: "barchan.exchange-proof/1"`.
#   2. A changed pool constructor (dropping the `x != y` duplicate-token check, resealed with
#      fresh SHA-256 digests in `build.json`) is rejected by both `check.sh --exchange`
#      (`CREATION_MISMATCH`) and the Lean kernel (`lake build BarchanVerify.Proof.PoolCreate`)
#      even after updating `PoolCreateBytes.lean` and regenerating the constructor decode tree.
#   3. A changed `addLiquidity` rounding rule (`join_terms`: `total - 2` instead of `total - 1`,
#      resealed) is rejected by both `check.sh --exchange` (`RUNTIME_NOT_PROVED`) and the Lean
#      kernel (`lake build BarchanVerify.Proof.PoolLiqFns`) even after updating `PoolBytes.lean`
#      and regenerating `PoolDecode.lean`.
#   4. A changed share debit (`debit_shares`: `ADD` instead of `SUB`, resealed) is rejected by
#      both `check.sh --exchange` (`RUNTIME_NOT_PROVED`) and the Lean kernel
#      (`lake build BarchanVerify.Proof.PoolLiqFns`) even after updating `PoolBytes.lean` and
#      regenerating `PoolDecode.lean`.
#   5. A changed `token_alt` constructor (supply root `7 -> 8`, resealed) is rejected by both
#      `check.sh --exchange` (`CREATION_MISMATCH`) and the Lean kernel
#      (`lake build BarchanVerify.Proof.TokenAltCreate`) even after updating
#      `TokenAltCreateBytes.lean` and regenerating the constructor decode tree.
#   6. Additional creation/runtime/ABI/address/plan/digest/output-path negative controls.
#   7. Optimized builds: both token orders prove; a mixed profile, a substituted peer at the expected
#      address, a mutated creation byte, a mutated runtime byte and swapped storage roots are each
#      rejected. A substituted peer, swapped roots, and one mutation each of the pool constructor, the
#      token_alt constructor and the pool runtime must also fail in the Lean kernel, after the byte
#      literals and decode facts are regenerated from the mutated bytes.
#
# Every artifact directory stays untouched; all copies live in a temporary directory.
set -euo pipefail

# shellcheck source=verification/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

(($# == 4 || $# == 7)) || die "usage: verification/exchange-mutants.sh <pool-dir> <token-dir> <token_alt-dir> <pool_alt-dir> [<opt-pool-dir> <opt-token-dir> <opt-token_alt-dir>]"
pool=$(cd "$1" && pwd -P)
token=$(cd "$2" && pwd -P)
token_alt=$(cd "$3" && pwd -P)
pool_alt=$(cd "$4" && pwd -P)
optimized=0
if (($# == 7)); then
  optimized=1
  opt_pool=$(cd "$5" && pwd -P)
  opt_token=$(cd "$6" && pwd -P)
  opt_token_alt=$(cd "$7" && pwd -P)
fi

use_pinned_lean
require_tools jq sha256sum xxd python3 realpath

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

exchange_check_code() {
  local p=$1 x=$2 y=$3 ap=$4 ax=$5 ay=$6 status=0 err out
  out=$(mktemp -u "$work/report-XXXXXX")
  err=$("$here/check.sh" --prepared-env "$prepared_env" --exchange "$p" "$x" "$y" \
    --pool-addr "$ap" --token-x-addr "$ax" --token-y-addr "$ay" \
    --out "$out" 2>&1 >/dev/null) || status=$?
  if ((status == 2)); then
    grep -oE '^MISMATCH [A-Z_]+' <<<"$err" | head -1 | cut -d' ' -f2
  else
    echo "exit $status"
  fi
}

dir_sums() {
  (cd "$1" && find . -mindepth 1 -maxdepth 1 -type f -printf '%f\0' | sort -z | xargs -0 sha256sum --) >"$2"
}

bind_exchange_code() {
  local p=$1 x=$2 y=$3 ap=$4 ax=$5 ay=$6 status=0 err
  local sums
  sums=$(mktemp -d "$work/sums-XXXXXX")
  dir_sums "$p" "$sums/pool"
  dir_sums "$x" "$sums/token_x"
  dir_sums "$y" "$sums/token_y"
  err=$("$verify" bind-exchange \
    "$p" "$sums/pool" \
    "$x" "$sums/token_x" \
    "$y" "$sums/token_y" \
    "$ap" "$ax" "$ay" 2>&1 >/dev/null) || status=$?
  case $status in
    0) echo bound ;;
    2) grep -oE '^MISMATCH [A-Z_]+' <<<"$err" | head -1 | cut -d' ' -f2 ;;
    *) echo "exit $status" ;;
  esac
}

# run_kernel_mutant <lake-target> <expected-proof-file> <log-file> <label> <got-code> <expected-code>
# Fails closed unless lake build fails with an error in <expected-proof-file> AND the binder returned
# <expected-code>.
run_kernel_mutant() {
  local target=$1 expected_file=$2 log=$3 label=$4 got=$5 expected_code=$6 ok=1 at=""
  [[ $got == "$expected_code" ]] || ok=0
  if (cd "$kernel" && lake build "$target" >"$log" 2>&1); then
    report 0 "$label: binder=$got; KERNEL ACCEPTS"
    return
  fi
  at=$(grep -E 'error:' "$log" | grep -oE 'BarchanVerify/[A-Za-z0-9_/]+\.lean:[0-9]+' | head -1 || true)
  if [[ -z $at || ${at%%:*} != "$expected_file" ]]; then
    cat "$log" >&2
    report 0 "$label: binder=$got; kernel build failed unexpectedly (got '${at:-none}', expected '$expected_file')"
    return
  fi
  report $ok "$label: binder=$got; kernel rejects ($at)"
}

# patch_byte <hex-file> <byte-offset> <old-byte-hex> <new-byte-hex>
patch_byte() {
  python3 - "$1" "$2" "$3" "$4" <<'PY'
import sys
path, off, old, new = sys.argv[1], int(sys.argv[2], 0), int(sys.argv[3], 0), int(sys.argv[4], 0)
raw = open(path).read().strip()
b = bytearray.fromhex(raw.removeprefix("0x"))
assert b[off] == old, f"{path}[{off:#x}] = {b[off]:#x}, expected {old:#x}"
b[off] = new
open(path, "w").write("0x" + b.hex() + "\n")
PY
}

# rewrite_pool_runtime <PoolBytes.lean> <runtime.hex>
rewrite_pool_runtime() {
  python3 - "$1" "$2" <<'PY'
import sys
path, hexfile = sys.argv[1], sys.argv[2]
b = bytes.fromhex(open(hexfile).read().strip().removeprefix("0x"))
CH = 512
chunks = [b[i:i + CH] for i in range(0, len(b), CH)]
src = open(path).read()
head = src[:src.index("/-- Bytes 0x0000")]
out = [head.rstrip() + "\n"]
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

# rewrite_prefix_and_trees <BytesFile.lean> <ProofFile.lean> <def-name> <creation.hex> <prefix-len>
# Rewrites the creation prefix literal in <BytesFile.lean> and regenerates instrTree/destTree
# in <ProofFile.lean> from the prefix bytes (stopping before the final 0xfe delimiter).
rewrite_prefix_and_trees() {
  python3 - "$1" "$2" "$3" "$4" "$5" <<'PY'
import re, sys
bytes_path, proof_path, def_name, hexfile, pref_len = (
    sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
)
raw = bytes.fromhex(open(hexfile).read().strip().removeprefix("0x"))
pref = raw[:pref_len]
assert len(pref) == pref_len and pref[-1] == 0xfe, (
    f"{hexfile}: expected {pref_len}-byte prefix ending in 0xfe"
)

# 1. Rewrite prefix array in BytesFile.lean
rows = ",\n".join("  " + ", ".join(f"0x{x:02x}" for x in pref[i:i + 16]) for i in range(0, len(pref), 16))
bsrc = open(bytes_path).read()
pat = rf"(def {re.escape(def_name)} : List UInt8 := \[\n).*?(\]\n)"
new_bsrc, n = re.subn(pat, rf"\g<1>{rows}\g<2>", bsrc, count=1, flags=re.S)
assert n == 1, f"failed to rewrite {def_name} in {bytes_path}"
open(bytes_path, "w").write(new_bsrc)

# 2. Decode constructor prefix (before trailing 0xfe) and build balanced InstrTree & DestTree
OPCODES = {
    0x00: ".stop", 0x01: ".add", 0x02: ".mul", 0x03: ".sub", 0x04: ".div", 0x05: ".sdiv",
    0x06: ".mod", 0x07: ".smod", 0x08: ".addmod", 0x09: ".mulmod", 0x0a: ".exp",
    0x0b: ".signextend", 0x10: ".lt", 0x11: ".gt", 0x12: ".slt", 0x13: ".sgt", 0x14: ".eq",
    0x15: ".iszero", 0x16: ".and", 0x17: ".or", 0x18: ".xor", 0x19: ".not_", 0x1a: ".byte",
    0x1b: ".shl", 0x1c: ".shr", 0x1d: ".sar", 0x20: ".keccak256", 0x30: ".address", 0x32: ".origin",
    0x33: ".caller", 0x34: ".callvalue", 0x35: ".calldataload", 0x36: ".calldatasize",
    0x37: ".calldatacopy", 0x38: ".codesize", 0x39: ".codecopy", 0x50: ".pop", 0x51: ".mload",
    0x52: ".mstore", 0x53: ".mstore8", 0x54: ".sload", 0x55: ".sstore", 0x56: ".jump",
    0x57: ".jumpi", 0x5b: ".jumpdest", 0x5e: ".mcopy", 0x5f: ".push 0 0", 0xf3: ".return_",
    0xfd: ".revert",
}
entries, dests = [], []
pc = 0
stop = pref_len - 1  # trailing 0xfe
while pc < stop:
    op = pref[pc]
    if op == 0x5b:
        dests.append(pc)
    if 0x60 <= op <= 0x7f:
        w = op - 0x5f
        imm = pref[pc + 1:pc + 1 + w].hex()
        term = f".push {w} 0x{imm}#256"
        entries.append((pc, term))
        pc += 1 + w
    elif 0x80 <= op <= 0x8f:
        entries.append((pc, f".dup {op - 0x7f}"))
        pc += 1
    elif 0x90 <= op <= 0x9f:
        entries.append((pc, f".swap {op - 0x8f}"))
        pc += 1
    elif 0xa0 <= op <= 0xa4:
        entries.append((pc, f".log {op - 0xa0}"))
        pc += 1
    else:
        term = OPCODES.get(op, f".unsupported 0x{op:02x}")
        entries.append((pc, term))
        pc += 1

def render_instr(arr):
    if not arr:
        return ".leaf"
    m = len(arr) // 2
    pc_m, t_m = arr[m]
    return f"(.node 0x{pc_m:04x} ({t_m}) {render_instr(arr[:m])} {render_instr(arr[m+1:])})"

def render_dest(arr):
    if not arr:
        return ".leaf"
    m = len(arr) // 2
    return f"(.node 0x{arr[m]:04x} {render_dest(arr[:m])} {render_dest(arr[m+1:])})"

psrc = open(proof_path).read()
psrc, n1 = re.subn(r"(def instrTree : InstrTree :=\n  )[^\n]+", r"\g<1>" + render_instr(entries), psrc, count=1)
psrc, n2 = re.subn(r"(def destTree : DestTree :=\n  )[^\n]+", r"\g<1>" + render_dest(dests), psrc, count=1)
assert n1 == 1 and n2 == 1, f"failed to rewrite decode trees in {proof_path}"
open(proof_path, "w").write(psrc)
PY
}

# rewrite_chunks <BytesFile.lean> <chunk-def-prefix> <runtime.hex>
# Replaces the bytes of every `<prefix>N` chunk literal in place, keeping the chunk sizes.
rewrite_chunks() {
  python3 - "$1" "$2" "$3" <<'PY'
import re, sys
path, prefix, hexfile = sys.argv[1:4]
raw = bytes.fromhex(open(hexfile).read().strip().removeprefix("0x"))
src, at = open(path).read(), 0
def chunk(m):
    global at
    n = len(re.findall(r"0x[0-9a-f]{2}", m[2]))
    c = raw[at:at + n]
    at += n
    rows = ",\n".join("  " + ", ".join(f"0x{x:02x}" for x in c[i:i + 16]) for i in range(0, n, 16))
    return m[1] + rows + m[3]
src = re.sub(rf"(def {re.escape(prefix)}\d+ : List UInt8 := \[\n)(.*?)(\])", chunk, src, flags=re.S)
assert at == len(raw), f"{path}: {prefix} holds {at} bytes, {hexfile} {len(raw)}"
open(path, "w").write(src)
PY
}

# --- 1. Positive controls: both token orders ----------------------------------------------------
out_ab=$work/ok-token-token_alt
if "$here/check.sh" --prepared-env "$prepared_env" --exchange "$pool" "$token" "$token_alt" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y" \
    --out "$out_ab" >"$work/ok-ab.log" 2>&1; then
  ok=1
  jq -e \
    --arg ap "$addr_p" --arg ax "$addr_x" --arg ay "$addr_y" \
    '.schema == "barchan.exchange-proof/1"
     and .result == "proved"
     and .kind == "exchange"
     and .theorem == "BarchanVerify.Proof.ExchangeLifecycle.exchange_lifecycle_token_tokenAlt"
     and (.theorems | length) >= 20
     and .contracts.pool.crate == "pool"
     and .contracts.pool.address == $ap
     and .contracts.pool.creation_bytes == 5212
     and .contracts.pool.runtime_bytes == 5101
     and .contracts.token_x.crate == "token"
     and .contracts.token_x.address == $ax
     and .contracts.token_x.creation_bytes == 1602
     and .contracts.token_y.crate == "token_alt"
     and .contracts.token_y.address == $ay
     and .contracts.token_y.creation_bytes == 1604' \
    "$out_ab/report.json" >/dev/null || ok=0
  report $ok "positive (pool, token, token_alt): check.sh --exchange exit 0 and report.json valid"
else
  cat "$work/ok-ab.log" >&2
  report 0 "positive (pool, token, token_alt): check.sh --exchange failed"
fi

out_ba=$work/ok-token_alt-token
if "$here/check.sh" --prepared-env "$prepared_env" --exchange "$pool" "$token_alt" "$token" \
    --pool-addr "$addr_p" --token-x-addr "$addr_y" --token-y-addr "$addr_x" \
    --out "$out_ba" >"$work/ok-ba.log" 2>&1; then
  ok=1
  jq -e \
    --arg ap "$addr_p" --arg ax "$addr_y" --arg ay "$addr_x" \
    '.schema == "barchan.exchange-proof/1"
     and .result == "proved"
     and .theorem == "BarchanVerify.Proof.ExchangeLifecycle.exchange_lifecycle_tokenAlt_token"
     and .contracts.pool.address == $ap
     and .contracts.token_x.crate == "token_alt"
     and .contracts.token_x.address == $ax
     and .contracts.token_y.crate == "token"
     and .contracts.token_y.address == $ay' \
    "$out_ba/report.json" >/dev/null || ok=0
  report $ok "positive (pool, token_alt, token): check.sh --exchange exit 0 and report.json valid"
else
  cat "$work/ok-ba.log" >&2
  report 0 "positive (pool, token_alt, token): check.sh --exchange failed"
fi

# --- 2. Originals of the files the kernel-rejection controls rewrite ----------------------------
cp "$here/BarchanVerify/PoolBytes.lean" "$work/PoolBytes.orig"
cp "$here/BarchanVerify/Proof/PoolDecode.lean" "$work/PoolDecode.orig"
cp "$here/BarchanVerify/PoolCreateBytes.lean" "$work/PoolCreateBytes.orig"
cp "$here/BarchanVerify/Proof/PoolCreate.lean" "$work/PoolCreate.orig"
cp "$here/BarchanVerify/TokenAltCreateBytes.lean" "$work/TokenAltCreateBytes.orig"
cp "$here/BarchanVerify/Proof/TokenAltCreate.lean" "$work/TokenAltCreate.orig"

# Verify byte-identical round-trip rewrites on unmodified files before mutating anything.
cp "$work/PoolBytes.orig" "$work/PoolBytes.rt"
rewrite_pool_runtime "$work/PoolBytes.rt" "$pool/runtime.hex"
cmp -s "$work/PoolBytes.rt" "$work/PoolBytes.orig" ||
  die "rewrite_pool_runtime does not round-trip PoolBytes.lean"
"$verify" pool-decode-facts "$pool/runtime.hex" | cmp -s - "$work/PoolDecode.orig" ||
  die "pool-decode-facts does not round-trip PoolDecode.lean"

cp "$work/PoolCreateBytes.orig" "$work/PoolCreateBytes.rt"
cp "$work/PoolCreate.orig" "$work/PoolCreate.rt"
rewrite_prefix_and_trees "$work/PoolCreateBytes.rt" "$work/PoolCreate.rt" \
  poolCreationPrefix "$pool/creation.hex" 111
cmp -s "$work/PoolCreateBytes.rt" "$work/PoolCreateBytes.orig" ||
  die "rewrite_prefix_and_trees does not round-trip PoolCreateBytes.lean"
cmp -s "$work/PoolCreate.rt" "$work/PoolCreate.orig" ||
  die "rewrite_prefix_and_trees does not round-trip PoolCreate.lean"

cp "$work/TokenAltCreateBytes.orig" "$work/TokenAltCreateBytes.rt"
cp "$work/TokenAltCreate.orig" "$work/TokenAltCreate.rt"
rewrite_prefix_and_trees "$work/TokenAltCreateBytes.rt" "$work/TokenAltCreate.rt" \
  tokenAltCreationPrefix "$token_alt/creation.hex" 141
cmp -s "$work/TokenAltCreateBytes.rt" "$work/TokenAltCreateBytes.orig" ||
  die "rewrite_prefix_and_trees does not round-trip TokenAltCreateBytes.lean"
cmp -s "$work/TokenAltCreate.rt" "$work/TokenAltCreate.orig" ||
  die "rewrite_prefix_and_trees does not round-trip TokenAltCreate.lean"

# --- 3. RFC 0024 required mutants: constructors first, then runtime controls --------------------
# require_round_trip <file>...: the rewritten files of kernel_control's project equal the unmodified ones.
require_round_trip() {
  local f
  for f in "$@"; do
    cmp -s "$kdir/$f.lean" "$work/$(basename "$f").orig" || die "the rewrite does not round-trip $f.lean"
  done
}

# kernel_control <name> <kernel>: constructor and runtime mutants, each group on its own copy of the project.
kernel_control() {
  local kernel=$2 kdir=$2/BarchanVerify got
  case $1 in
  constructors)
    # 3a. Changed pool constructor: byte 0x3c EQ (0x14) -> LT (0x10) so x == y no longer reverts.
    # Uses full check.sh --exchange as the representative negative control proving exit-2 propagation.
    d_ctor=$work/mut-pool-constructor
    cp -r "$pool" "$d_ctor"
    patch_byte "$d_ctor/creation.hex" 0x3c 0x14 0x10
    reseal "$d_ctor"
    got=$(exchange_check_code "$d_ctor" "$token" "$token_alt" "$addr_p" "$addr_x" "$addr_y")
    rewrite_prefix_and_trees "$kernel/BarchanVerify/PoolCreateBytes.lean" "$kernel/BarchanVerify/Proof/PoolCreate.lean" \
      poolCreationPrefix "$d_ctor/creation.hex" 111
    run_kernel_mutant BarchanVerify.Proof.PoolCreate BarchanVerify/Proof/PoolCreate.lean "$work/k-ctor.log" \
      "changed-constructor (pool creation EQ->LT)" "$got" CREATION_MISMATCH
    cp "$work/PoolCreateBytes.orig" "$kernel/BarchanVerify/PoolCreateBytes.lean"
    cp "$work/PoolCreate.orig" "$kernel/BarchanVerify/Proof/PoolCreate.lean"

    # 3d. Changed token_alt constructor: byte 0x2e supply root 0x07 -> 0x08.
    d_talt_ctor=$work/mut-talt-constructor
    cp -r "$token_alt" "$d_talt_ctor"
    patch_byte "$d_talt_ctor/creation.hex" 0x2e 0x07 0x08
    reseal "$d_talt_ctor"
    got=$(bind_exchange_code "$pool" "$token" "$d_talt_ctor" "$addr_p" "$addr_x" "$addr_y")
    rewrite_prefix_and_trees "$kernel/BarchanVerify/TokenAltCreateBytes.lean" "$kernel/BarchanVerify/Proof/TokenAltCreate.lean" \
      tokenAltCreationPrefix "$d_talt_ctor/creation.hex" 141
    run_kernel_mutant BarchanVerify.Proof.TokenAltCreate BarchanVerify/Proof/TokenAltCreate.lean "$work/k-talt.log" \
      "changed-token_alt-constructor (root 7->8)" "$got" CREATION_MISMATCH
    cp "$work/TokenAltCreateBytes.orig" "$kernel/BarchanVerify/TokenAltCreateBytes.lean"
    cp "$work/TokenAltCreate.orig" "$kernel/BarchanVerify/Proof/TokenAltCreate.lean"

    # Verify clean rebuild of both restored constructor proof targets before runtime mutants dirty PoolBytes.
    # (PoolLiqFns was already built clean in $here and cmp -s verified exact PoolBytes/PoolDecode round-trip.)
    if (cd "$kernel" && lake build BarchanVerify.Proof.PoolCreate BarchanVerify.Proof.TokenAltCreate >"$work/k-restore.log" 2>&1); then
      report 1 "kernel-restored: unmodified PoolCreate and TokenAltCreate rebuild cleanly"
    else
      cat "$work/k-restore.log" >&2
      report 0 "kernel-restored: unmodified PoolCreate/TokenAltCreate failed to rebuild"
    fi
    ;;
  rounding-rule)
    # 3b. Changed rounding rule: join_terms byte 0x0f94 PUSH1 0x01 -> 0x02 (total - 2 breaks ceilDiv).
    d_round=$work/mut-rounding-rule
    cp -r "$pool" "$d_round"
    patch_byte "$d_round/runtime.hex" 0x0f94 0x01 0x02
    reseal "$d_round"
    got=$(bind_exchange_code "$d_round" "$token" "$token_alt" "$addr_p" "$addr_x" "$addr_y")
    rewrite_pool_runtime "$kernel/BarchanVerify/PoolBytes.lean" "$d_round/runtime.hex"
    "$verify" pool-decode-facts "$d_round/runtime.hex" >"$kernel/BarchanVerify/Proof/PoolDecode.lean"
    run_kernel_mutant BarchanVerify.Proof.PoolLiqFns BarchanVerify/Proof/PoolLiqFns.lean "$work/k-round.log" \
      "changed-rounding-rule (join_terms 0x0f94 1->2)" "$got" RUNTIME_NOT_PROVED
    ;;
  share-debit)
    # 3c. Changed share debit: debit_shares byte 0x1304 SUB (0x03) -> ADD (0x01) (credits instead of debits).
    d_debit=$work/mut-share-debit
    cp -r "$pool" "$d_debit"
    patch_byte "$d_debit/runtime.hex" 0x1304 0x03 0x01
    reseal "$d_debit"
    got=$(bind_exchange_code "$d_debit" "$token" "$token_alt" "$addr_p" "$addr_x" "$addr_y")
    rewrite_pool_runtime "$kernel/BarchanVerify/PoolBytes.lean" "$d_debit/runtime.hex"
    "$verify" pool-decode-facts "$d_debit/runtime.hex" >"$kernel/BarchanVerify/Proof/PoolDecode.lean"
    run_kernel_mutant BarchanVerify.Proof.PoolLiqFns BarchanVerify/Proof/PoolLiqFns.lean "$work/k-debit.log" \
      "changed-share-debit (debit_shares 0x1304 SUB->ADD)" "$got" RUNTIME_NOT_PROVED
    ;;
  # The optimized lifecycle. The first two mutants change only the statement that ties bytes to roots.
  opt-lifecycle)
    sed -i 's/^  token := Runtimes\.tokenOpt$/  token := Runtimes.tokenAltOpt/' "$kdir/Proof/ExchangeLifecycleOpt.lean"
    ! cmp -s "$kdir/Proof/ExchangeLifecycleOpt.lean" "$work/ExchangeLifecycleOpt.orig" || die "the peer mutant changed nothing"
    run_kernel_mutant BarchanVerify.Proof.ExchangeLifecycleOpt BarchanVerify/Proof/ExchangeLifecycleOpt.lean \
      "$work/k-opt-peer.log" "opt-substituted-peer (token_alt runtime as token)" "$peer_got" RUNTIME_NOT_PROVED
    cp "$work/ExchangeLifecycleOpt.orig" "$kdir/Proof/ExchangeLifecycleOpt.lean"
    sed -i 's/Runtimes\.tokenOpt TokenCorrect\.roots 200 2000/Runtimes.tokenOpt TokenAltCorrect.rootsAlt 200 2000/' \
      "$kdir/Proof/ExchangeLifecycleOpt.lean"
    ! cmp -s "$kdir/Proof/ExchangeLifecycleOpt.lean" "$work/ExchangeLifecycleOpt.orig" || die "the roots mutant changed nothing"
    run_kernel_mutant BarchanVerify.Proof.ExchangeLifecycleOpt BarchanVerify/Proof/ExchangeLifecycleOpt.lean \
      "$work/k-opt-roots.log" "opt-swapped-roots (token at token_alt's roots)" "$roots_got" PLAN_MISMATCH
    cp "$work/ExchangeLifecycleOpt.orig" "$kdir/Proof/ExchangeLifecycleOpt.lean"
    ;;
  opt-constructors)
    # Each rewrite must reproduce the unmodified files before it is trusted with a mutant.
    rewrite_prefix_and_trees "$kdir/PoolOptCreateBytes.lean" "$kdir/Proof/PoolOptCreate.lean" \
      poolOptCreationPrefix "$opt_pool/creation.hex" 82
    rewrite_prefix_and_trees "$kdir/TokenAltOptCreateBytes.lean" "$kdir/Proof/TokenAltOptCreate.lean" \
      tokenAltOptCreationPrefix "$opt_token_alt/creation.hex" 118
    require_round_trip PoolOptCreateBytes TokenAltOptCreateBytes Proof/PoolOptCreate Proof/TokenAltOptCreate

    rewrite_prefix_and_trees "$kdir/PoolOptCreateBytes.lean" "$kdir/Proof/PoolOptCreate.lean" \
      poolOptCreationPrefix "$d_opt_ctor/creation.hex" 82
    run_kernel_mutant BarchanVerify.Proof.PoolOptCreate BarchanVerify/Proof/PoolOptCreate.lean \
      "$work/k-opt-ctor.log" "opt-mutated-creation (pool EQ->LT)" "$ctor_got" CREATION_MISMATCH
    cp "$work/PoolOptCreateBytes.orig" "$kdir/PoolOptCreateBytes.lean"
    cp "$work/PoolOptCreate.orig" "$kdir/Proof/PoolOptCreate.lean"

    rewrite_prefix_and_trees "$kdir/TokenAltOptCreateBytes.lean" "$kdir/Proof/TokenAltOptCreate.lean" \
      tokenAltOptCreationPrefix "$d_opt_talt/creation.hex" 118
    run_kernel_mutant BarchanVerify.Proof.TokenAltOptCreate BarchanVerify/Proof/TokenAltOptCreate.lean \
      "$work/k-opt-talt.log" "opt-swapped-roots (token_alt constructor 7 <-> 3)" "$talt_got" CREATION_MISMATCH
    cp "$work/TokenAltOptCreateBytes.orig" "$kdir/TokenAltOptCreateBytes.lean"
    cp "$work/TokenAltOptCreate.orig" "$kdir/Proof/TokenAltOptCreate.lean"

    if (cd "$kernel" && lake build BarchanVerify.Proof.ExchangeLifecycleOpt >"$work/k-opt-restore.log" 2>&1); then
      report 1 "opt-kernel-restored: the unmodified optimized lifecycle rebuilds cleanly"
    else
      cat "$work/k-opt-restore.log" >&2
      report 0 "opt-kernel-restored: the unmodified optimized lifecycle failed to rebuild"
    fi
    ;;
  opt-share-debit)
    rewrite_chunks "$kdir/PoolOptBytes.lean" poolOptChunk "$opt_pool/runtime.hex"
    "$verify" pool-opt-decode-facts "$opt_pool/runtime.hex" >"$kdir/Proof/PoolOptDecode.lean"
    require_round_trip PoolOptBytes Proof/PoolOptDecode
    rewrite_chunks "$kdir/PoolOptBytes.lean" poolOptChunk "$d_opt_debit/runtime.hex"
    "$verify" pool-opt-decode-facts "$d_opt_debit/runtime.hex" >"$kdir/Proof/PoolOptDecode.lean"
    run_kernel_mutant BarchanVerify.Proof.PoolOptLiqFns BarchanVerify/Proof/PoolOptLiqFns.lean \
      "$work/k-opt-debit.log" "opt-mutated-runtime (pool debit_shares 0x0ef2 SUB->ADD)" "$debit_got" RUNTIME_NOT_PROVED
    ;;
  esac
}
run_kernel_controls constructors rounding-rule share-debit

# --- 4. Additional creation, runtime, ABI, address, plan, digest & output controls --------------
d=$work/mut-token-constructor
cp -r "$token" "$d"
patch_byte "$d/creation.hex" 0x33 0x01 0x02
reseal "$d"
got=$(bind_exchange_code "$pool" "$d" "$token_alt" "$addr_p" "$addr_x" "$addr_y")
report "$([[ $got == CREATION_MISMATCH ]] && echo 1 || echo 0)" \
  "changed-token-constructor: $got (expected CREATION_MISMATCH)"

got=$(bind_exchange_code "$pool_alt" "$token" "$token_alt" "$addr_p" "$addr_x" "$addr_y")
report "$([[ $got == ABI_MISMATCH ]] && echo 1 || echo 0)" \
  "pool_alt-dir: $got (expected ABI_MISMATCH)"

got=$(bind_exchange_code "$pool" "$token" "$token_alt" "$addr_p" "$addr_x" "$addr_x")
report "$([[ $got == ADDRESS_MISMATCH ]] && echo 1 || echo 0)" \
  "addr-token_x-eq-token_y: $got (expected ADDRESS_MISMATCH)"

got=$(bind_exchange_code "$pool" "$token" "$token_alt" "$addr_p" "$addr_zero" "$addr_y")
report "$([[ $got == ADDRESS_MISMATCH ]] && echo 1 || echo 0)" \
  "addr-zero: $got (expected ADDRESS_MISMATCH)"

got=$(bind_exchange_code "$pool" "$token" "$token_alt" "$addr_p" "0x1234" "$addr_y")
report "$([[ $got == ADDRESS_FORMAT ]] && echo 1 || echo 0)" \
  "addr-short: $got (expected ADDRESS_FORMAT)"

# Unresealed creation mutation -> DIGEST_MISMATCH.
d=$work/unresealed-ctor
cp -r "$pool" "$d"
patch_byte "$d/creation.hex" 0x3c 0x14 0x10
got=$(bind_exchange_code "$d" "$token" "$token_alt" "$addr_p" "$addr_x" "$addr_y")
report "$([[ $got == DIGEST_MISMATCH ]] && echo 1 || echo 0)" \
  "unresealed-creation-mutation: $got (expected DIGEST_MISMATCH)"

# Report reuse -> REPORT_EXISTS.
status=0
err=$("$here/check.sh" --prepared-env "$prepared_env" --exchange "$pool" "$token" "$token_alt" \
  --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y" \
  --out "$out_ab" 2>&1 >/dev/null) || status=$?
report "$([[ $status == 2 && $err == *REPORT_EXISTS* ]] && echo 1 || echo 0)" \
  "report-reuse: exit $status (expected exit 2 REPORT_EXISTS)"

# --out inside an artifact directory -> exit 1, nothing written.
d=$work/pool-for-out
cp -r "$pool" "$d"
status=0
err=$("$here/check.sh" --prepared-env "$prepared_env" --exchange "$d" "$token" "$token_alt" \
  --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y" \
  --out "$d/nested-report" 2>&1 >/dev/null) || status=$?
report "$([[ $status == 1 && $err == *"must not be written inside "* && ! -e $d/nested-report ]] && echo 1 || echo 0)" \
  "out-inside-artifact: exit $status (expected exit 1 for that reason, nothing written)"

# --- 5. RFC 0033: the same lifecycle for optimized builds ----------------------------------------
if ((optimized)); then
  # expect_bind <label> <expected-code> <pool> <token_x> <token_y>
  expect_bind() {
    local label=$1 want=$2 got
    got=$(bind_exchange_code "$3" "$4" "$5" "$addr_p" "$addr_x" "$addr_y")
    report "$([[ $got == "$want" ]] && echo 1 || echo 0)" "$label: $got (expected $want)"
  }

  # opt_positive <label> <theorem> <token_x> <token_y> <crate-x> <crate-y>
  opt_positive() {
    local out ok=1
    out=$(mktemp -u "$work/report-XXXXXX")
    "$here/check.sh" --exchange "$opt_pool" "$3" "$4" \
      --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y" \
      --out "$out" >"$work/ok-opt.log" 2>&1 || { cat "$work/ok-opt.log" >&2; ok=0; }
    ((ok)) && { jq -e --arg thm "BarchanVerify.Proof.ExchangeLifecycleOpt.$2" --arg x "$5" --arg y "$6" '
      ({token: [1402, 1285], token_alt: [1404, 1286]}) as $sizes |
      .schema == "barchan.exchange-proof/1" and .result == "proved" and .profile.name == "optimized"
      and .theorem == $thm and (.theorems | length) == 23
      and ([.theorems[] | select(test("Opt"))] | length) == 23
      and .contracts.pool.creation_bytes == 4122 and .contracts.pool.runtime_bytes == 4040
      and .contracts.token_x.crate == $x and .contracts.token_y.crate == $y
      and [.contracts.token_x | .creation_bytes, .runtime_bytes] == $sizes[$x]
      and [.contracts.token_y | .creation_bytes, .runtime_bytes] == $sizes[$y]' \
      "$out/report.json" >/dev/null || ok=0; }
    report $ok "$1: check.sh --exchange proves $2"
  }
  opt_positive "opt-positive (pool, token, token_alt)" exchange_lifecycle_token_tokenAlt_opt \
    "$opt_token" "$opt_token_alt" token token_alt
  opt_positive "opt-positive (pool, token_alt, token)" exchange_lifecycle_tokenAlt_token_opt \
    "$opt_token_alt" "$opt_token" token_alt token

  # Mixed profiles, once in each position. The first goes through check.sh for its exit status.
  got=$(exchange_check_code "$pool" "$opt_token" "$opt_token_alt" "$addr_p" "$addr_x" "$addr_y")
  report "$([[ $got == PROFILE_MISMATCH ]] && echo 1 || echo 0)" \
    "opt-mixed-default-pool: $got (expected PROFILE_MISMATCH)"
  expect_bind opt-mixed-default-token_x PROFILE_MISMATCH "$opt_pool" "$token" "$opt_token_alt"
  expect_bind opt-mixed-default-token_y PROFILE_MISMATCH "$opt_pool" "$opt_token" "$token_alt"

  # swap_roots <dir>: the plan's second and third items trade roots, in EVM.json and in the manifest.
  swap_roots() {
    local f at
    for f in EVM.json:.state build.json:.wrapper.state; do
      at=${f#*:}
      jq "${at}[1].root as \$b | ${at}[1].root = ${at}[2].root | ${at}[2].root = \$b" "$1/${f%%:*}" >"$1/tmp"
      mv "$1/tmp" "$1/${f%%:*}"
    done
  }

  # A substituted peer: the manifest and the address say one contract, the code is another one's.
  d=$work/opt-peer-runtime
  cp -r "$opt_token" "$d"
  cp "$opt_token_alt/runtime.hex" "$opt_token_alt/creation.hex" "$d/"
  reseal "$d"
  peer_got=$(exchange_check_code "$opt_pool" "$d" "$opt_token_alt" "$addr_p" "$addr_x" "$addr_y")
  report "$([[ $peer_got == RUNTIME_NOT_PROVED ]] && echo 1 || echo 0)" \
    "opt-substituted-peer (token_alt code at token_x): $peer_got (expected RUNTIME_NOT_PROVED)"
  d=$work/opt-peer-creation
  cp -r "$opt_token" "$d"
  cp "$opt_token_alt/creation.hex" "$d/"
  reseal "$d"
  expect_bind "opt-substituted-peer (token_alt creation at token_x)" CREATION_MISMATCH "$opt_pool" "$d" "$opt_token_alt"
  d=$work/opt-peer-default
  cp -r "$opt_token_alt" "$d"
  cp "$token_alt/runtime.hex" "$token_alt/creation.hex" "$d/"
  reseal "$d"
  expect_bind "opt-substituted-peer (default token_alt code at token_y)" PROFILE_RUNTIME_MISMATCH "$opt_pool" "$opt_token" "$d"
  expect_bind "opt-substituted-peer (pool at token_y)" ABI_MISMATCH "$opt_pool" "$opt_token" "$opt_pool"

  # Mutated creation bytes: the pool's duplicate-token check, the token_alt constructor's roots, and a
  # byte of the runtime that the creation code would install.
  d_opt_ctor=$work/opt-pool-constructor
  cp -r "$opt_pool" "$d_opt_ctor"
  patch_byte "$d_opt_ctor/creation.hex" 0x3e 0x14 0x10
  reseal "$d_opt_ctor"
  ctor_got=$(bind_exchange_code "$d_opt_ctor" "$opt_token" "$opt_token_alt" "$addr_p" "$addr_x" "$addr_y")
  d_opt_talt=$work/opt-talt-constructor
  cp -r "$opt_token_alt" "$d_opt_talt"
  patch_byte "$d_opt_talt/creation.hex" 0x35 0x07 0x03
  patch_byte "$d_opt_talt/creation.hex" 0x3b 0x03 0x07
  reseal "$d_opt_talt"
  talt_got=$(bind_exchange_code "$opt_pool" "$opt_token" "$d_opt_talt" "$addr_p" "$addr_x" "$addr_y")
  d=$work/opt-embedded-runtime
  cp -r "$opt_pool" "$d"
  patch_byte "$d/creation.hex" $((82 + 0x0ef2)) 0x03 0x01
  reseal "$d"
  expect_bind "opt-mutated-creation (embedded runtime byte)" CREATION_MISMATCH "$d" "$opt_token" "$opt_token_alt"

  # Mutated runtime bytes: the pool's share debit (SUB -> ADD) and token_alt's NOT.
  d_opt_debit=$work/opt-share-debit
  cp -r "$opt_pool" "$d_opt_debit"
  patch_byte "$d_opt_debit/runtime.hex" 0x0ef2 0x03 0x01
  reseal "$d_opt_debit"
  debit_got=$(bind_exchange_code "$d_opt_debit" "$opt_token" "$opt_token_alt" "$addr_p" "$addr_x" "$addr_y")
  d=$work/opt-talt-runtime
  cp -r "$opt_token_alt" "$d"
  patch_byte "$d/runtime.hex" 0x03be 0x19 0x15
  reseal "$d"
  expect_bind "opt-mutated-runtime (token_alt NOT->ISZERO)" RUNTIME_NOT_PROVED "$opt_pool" "$opt_token" "$d"

  # Swapped roots in the storage plan: token's balances and allowances trade places.
  d=$work/opt-swapped-plan
  cp -r "$opt_token" "$d"
  swap_roots "$d"
  reseal "$d"
  roots_got=$(bind_exchange_code "$opt_pool" "$d" "$opt_token_alt" "$addr_p" "$addr_x" "$addr_y")
  report "$([[ $roots_got == PLAN_MISMATCH ]] && echo 1 || echo 0)" \
    "opt-swapped-roots (token balances <-> allowances): $roots_got (expected PLAN_MISMATCH)"

  for f in PoolOptBytes PoolOptCreateBytes TokenAltOptCreateBytes Proof/PoolOptDecode Proof/PoolOptCreate \
    Proof/TokenAltOptCreate Proof/ExchangeLifecycleOpt; do
    cp "$here/BarchanVerify/$f.lean" "$work/$(basename "$f").orig"
  done
  run_kernel_controls opt-lifecycle opt-constructors opt-share-debit
else
  echo "skip optimized exchange: pass <opt-pool-dir> <opt-token-dir> <opt-token_alt-dir> to check it"
fi

if ((failures)); then echo "$failures exchange control(s) misbehaved" >&2; exit 1; fi
echo "all exchange controls behave as expected"
