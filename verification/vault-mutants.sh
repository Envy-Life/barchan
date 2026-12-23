#!/usr/bin/env bash
# Negative controls for RFC 0033's vault proof (`verification/check.sh --vault`).
#
#   verification/vault-mutants.sh <vault-dir> <vault_alt-dir> <token-dir> <token_alt-dir>
#
# Verifies:
#   1. The vault binds over `token` and over `token_alt`, with exact creation and runtime bytes and
#      `schema: "barchan.vault-proof/1"`.
#   2. A vault that rounds up: `floor` returns the quotient plus one when a remainder is left, in place,
#      so every other address is unchanged. The binder and the kernel (`floor_call`) reject it, and in the
#      model it mints 3 shares for 4 assets at 3 assets per 2 shares, where the proved vault mints 2.
#   3. A wrong byte: `decrease` adds instead of subtracting. The binder and the kernel reject it.
#   4. A wrong constructor: the zero-asset check is dropped. The binder and the kernel reject it.
#   5. A substituted asset at the expected address: code that answers 1 to every call and moves nothing.
#      The binder rejects it, the kernel proves it does not satisfy `ImplementsToken`, and in the model
#      the vault over it counts assets it does not hold.
#   6. Controls on the alternate vault, swapped directories, addresses, plan, ABI, digests and output path.
#
# Artifact directories stay untouched; all copies live in a temporary directory.
set -euo pipefail

# shellcheck source=verification/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

(($# == 4)) || die "usage: verification/vault-mutants.sh <vault-dir> <vault_alt-dir> <token-dir> <token_alt-dir>"
vault=$(cd "$1" && pwd -P)
vault_alt=$(cd "$2" && pwd -P)
token=$(cd "$3" && pwd -P)
token_alt=$(cd "$4" && pwd -P)

use_pinned_lean
require_tools jq sha256sum python3

(cd "$here" && lake build >/dev/null)
verify=$here/.lake/build/bin/barchan-verify

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
failures=0

addr_v=0x1111111111111111111111111111111111111111
addr_t=0x2222222222222222222222222222222222222222
addr_zero=0x0000000000000000000000000000000000000000

report() {
  if (($1)); then echo "ok   $2"; else echo "FAIL $2"; failures=$((failures + 1)); fi
}

mismatch_code() { grep -oE '^MISMATCH [A-Z_]+' <<<"$1" | head -1 | cut -d' ' -f2; }

dir_sums() {
  (cd "$1" && find . -mindepth 1 -maxdepth 1 -type f -printf '%f\0' | sort -z | xargs -0 sha256sum --) >"$2"
}

# bind_code <vault-dir> <token-dir> [vault-addr] [token-addr]: the binder's mismatch code, or `bound`.
bind_code() {
  local status=0 err
  dir_sums "$1" "$work/vault.sums"
  dir_sums "$2" "$work/token.sums"
  err=$("$verify" bind-vault "$1" "$work/vault.sums" "$2" "$work/token.sums" \
    "${3:-$addr_v}" "${4:-$addr_t}" 2>&1 >/dev/null) || status=$?
  case $status in 0) echo bound ;; 2) mismatch_code "$err" ;; *) echo "exit $status" ;; esac
}

# expect_bind <label> <code> <bind_code arguments...>
expect_bind() {
  local label=$1 want=$2 got
  shift 2
  got=$(bind_code "$@")
  report "$([[ $got == "$want" ]] && echo 1 || echo 0)" "$label: $got (expected $want)"
}

# patch_bytes <file> <offset> <old-hex> <new-hex>. In a .lean file the bytes are its `0x..` list items, in order.
patch_bytes() {
  python3 -I - "$@" <<'PY'
import re, sys
path, off, old, new = sys.argv[1], int(sys.argv[2], 0), bytes.fromhex(sys.argv[3]), bytes.fromhex(sys.argv[4])
assert len(old) == len(new)
src = open(path).read()
pat = r"(?<=[ \[])0x([0-9a-f]{2})(?=[,\]])" if path.endswith(".lean") else r"(?<!^)([0-9a-f]{2})"
spots = [m for m in re.finditer(pat, src)]
assert bytes(int(m[1], 16) for m in spots[off:off + len(old)]) == old, f"{path} at {off:#x} is not {old.hex()}"
for m, b in reversed(list(zip(spots[off:off + len(old)], new))):
    src = src[:m.start(1)] + f"{b:02x}" + src[m.end(1):]
open(path, "w").write(src)
PY
}

copy() { cp -r "$1" "$work/$2"; echo "$work/$2"; }

# --- 1. Positive controls -----------------------------------------------------------------------
for asset in token token_alt; do
  out=$work/ok-$asset
  if "$here/check.sh" --vault "$vault" "${!asset}" --vault-addr "$addr_v" --token-addr "$addr_t" \
    --out "$out" >"$work/ok.log" 2>&1; then
    ok=1
    jq -e --arg asset "$asset" --arg v "$addr_v" --arg t "$addr_t" \
      '.schema == "barchan.vault-proof/1" and .result == "proved" and .kind == "vault"
       and .theorem == "BarchanVerify.Proof.VaultLifecycle.vault_lifecycle"
       and .contracts.vault.crate == "vault" and .contracts.vault.address == $v
       and .contracts.vault.runtime_bytes == 2665 and .contracts.vault.creation_bytes == 2738
       and .contracts.token.crate == $asset and .contracts.token.address == $t' \
      "$out/report.json" >/dev/null || ok=0
    report $ok "positive (vault over $asset): check.sh --vault exit 0 and report.json valid"
  else
    cat "$work/ok.log" >&2
    report 0 "positive (vault over $asset): check.sh --vault failed"
  fi
done

# --- 2. A copy of the proof project whose bytes the kernel controls change ----------------------
kernel=$work/kernel
mkdir "$kernel"
(cd "$here" && tar --exclude=./reports --exclude=./evidence \
  --exclude=./.lake/build/bin --exclude='*.c.o.export*' -cf - .) | (cd "$kernel" && tar -xf -)
src=$kernel/BarchanVerify
"$verify" vault-decode-facts "$vault/runtime.hex" | cmp -s - "$src/Proof/VaultDecode.lean" ||
  die "vault-decode-facts does not reproduce VaultDecode.lean"

# kernel_mutant <lake-target> <proof-file> <label> <got> <expected-code>: the binder returned the code, and
# the build fails with its first error in <proof-file>.
kernel_mutant() {
  local at
  if (cd "$kernel" && lake build "$1" >"$work/kernel.log" 2>&1); then
    report 0 "$3: binder=$4; KERNEL ACCEPTS"
    return
  fi
  at=$(grep -E 'error:' "$work/kernel.log" | grep -oE 'BarchanVerify/[A-Za-z0-9_/]+\.lean:[0-9]+' | head -1 || true)
  [[ ${at%%:*} == "$2" ]] || cat "$work/kernel.log" >&2
  report "$([[ $4 == "$5" && ${at%%:*} == "$2" ]] && echo 1 || echo 0)" \
    "$3: binder=$4 (expected $5); kernel rejects at ${at:-nowhere} (expected $2)"
}

restore() {
  cp "$here/BarchanVerify/VaultBytes.lean" "$here/BarchanVerify/VaultCreateBytes.lean" "$src/"
  cp "$here/BarchanVerify/Proof/VaultDecode.lean" "$here/BarchanVerify/Proof/VaultCreate.lean" "$src/Proof/"
}

# runtime_mutant <dir> <label> <offset> <old> <new>
runtime_mutant() {
  local d
  d=$(copy "$vault" "$1")
  patch_bytes "$d/runtime.hex" "$3" "$4" "$5"
  reseal "$d"
  patch_bytes "$src/VaultBytes.lean" "$3" "$4" "$5"
  "$verify" vault-decode-facts "$d/runtime.hex" >"$src/Proof/VaultDecode.lean"
  kernel_mutant BarchanVerify.Proof.VaultFns BarchanVerify/Proof/VaultFns.lean "$2" \
    "$(bind_code "$d" "$token")" RUNTIME_NOT_PROVED
  restore
}

# 2a. `floor` from 0x0934, where the stack is r d n_lo n_hi q ret: return q + (r != 0) and pad. It drops the
# comparisons of q*d + r with n, which hold for every quotient the runtime divides.
round_at=0x0934
round_old=61093d918561064c565b9190808210610968571061096457808210610960571061095c57905f9056
round_new=151584019493505050505f9056$(printf '5b%.0s' $(seq 27))
runtime_mutant round-up "rounding-up vault (floor 0x0934)" "$round_at" "$round_old" "$round_new"

# 2b. `decrease` credits what it should debit.
debit_at=$(python3 -I - "$vault/runtime.hex" <<'PY'
import sys
b = bytes.fromhex(open(sys.argv[1]).read().strip().removeprefix("0x"))
pc, subs = 0, []
while pc < 0x0a5d:
    if pc >= 0x09c9 and b[pc] == 0x03:
        subs.append(pc)
    pc += b[pc] - 0x5e if 0x60 <= b[pc] <= 0x7f else 1
print(hex(subs[0]))
PY
)
runtime_mutant wrong-byte "wrong byte (decrease $debit_at SUB->ADD)" "$debit_at" 03 01

# 2c. The constructor's `asset == 0` check becomes `asset < 0`, so a vault over no asset is created.
d=$(copy "$vault" constructor)
patch_bytes "$d/creation.hex" 0x25 14 10
reseal "$d"
status=0
err=$("$here/check.sh" --vault "$d" "$token" --vault-addr "$addr_v" --token-addr "$addr_t" \
  --out "$work/bad-report" 2>&1 >/dev/null) || status=$?
report "$([[ $status == 2 && $(mismatch_code "$err") == CREATION_MISMATCH && ! -e $work/bad-report ]] && echo 1 || echo 0)" \
  "wrong constructor: check.sh --vault exit $status, $(mismatch_code "$err") and no report (expected exit 2, CREATION_MISMATCH)"
patch_bytes "$src/VaultCreateBytes.lean" 0x25 14 10
grep -q '(.node 0x0025 (.eq) ' "$src/Proof/VaultCreate.lean" || die "no EQ at 0x25 in VaultCreate.lean"
sed -i 's/(\.node 0x0025 (\.eq) /(.node 0x0025 (.lt) /' "$src/Proof/VaultCreate.lean"
kernel_mutant BarchanVerify.Proof.VaultCreate BarchanVerify/Proof/VaultCreate.lean \
  "wrong constructor (creation 0x25 EQ->LT)" "$(mismatch_code "$err")" CREATION_MISMATCH
restore

if (cd "$kernel" && lake build BarchanVerify.Proof.VaultFns BarchanVerify.Proof.VaultCreate >"$work/kernel.log" 2>&1); then
  report 1 "restored: the unmodified vault proofs build again in the same copy"
else
  cat "$work/kernel.log" >&2
  report 0 "restored: the unmodified vault proofs no longer build"
fi

# --- 3. A substituted asset ---------------------------------------------------------------------
liar=60015f5260205ff3 # returns the word 1 for any calldata and writes nothing
d=$(copy "$token" liar)
echo "0x$liar" >"$d/runtime.hex"
reseal "$d"
expect_bind "substituted asset (answers 1, moves nothing)" RUNTIME_NOT_PROVED "$vault" "$d"
expect_bind "substituted asset (the vault itself)" ABI_MISMATCH "$vault" "$vault"
d=$(copy "$token" alt-runtime)
cp "$token_alt/runtime.hex" "$d/runtime.hex"
reseal "$d"
expect_bind "substituted asset (token_alt's runtime under token's manifest)" RUNTIME_NOT_PROVED "$vault" "$d"

# --- 4. What the changed vault and the substituted asset do in the model ------------------------
lean_bytes() { sed 's/../0x&, /g; s/, $//' <<<"$1"; }
cat >"$work/Model.lean" <<EOF
import BarchanVerify.Proof.VaultExamples
open BarchanVerify Evm Proof.VaultExamples Proof.VaultLifecycle Proof.VaultSettlement Proof.Word Spec.TokenStorage

def liar : List UInt8 := [$(lean_bytes "$liar")]
def roundsUp : List UInt8 := [$(lean_bytes "$(sed 's/^0x//' "$work/round-up/runtime.hex" | tr -d '\n')")]

/-- The substituted asset does not implement the token: it answers an empty calldata. -/
theorem liar_refuted (F : Nat) : ¬ Proof.SwapSettlement.ImplementsToken liar Proof.TokenCorrect.roots F := by
  intro h
  let c : Call := ⟨0, [], 0, 0, 0, fun _ => 0⟩
  have h1 := h.2.2 c (fun _ => 0) ⟨0, fun _ => 0, fun _ _ => 0⟩ [] (F + 10) (by omega) (by decide)
    ⟨rfl, by simp, by simp⟩ (fun m hm => by cases hm)
  have h2 : runTx (F + 10) liar c (fun _ => 0) = .ok (toBytes (W 1)) (fun _ => 0) [] := by rfl
  rw [h2] at h1
  cases h1
#print axioms liar_refuted

def gas : List CallRecord → Nat → Word := fun _ _ => 0
def H := toyHash
def show_ : MTx → String
  | .ok d w _ => s!"returns {Spec.beNat d}, counts {(w VAULT (W 1)).toNat}, holds {(w TOKEN (balSlot H Proof.TokenCorrect.roots 0xa0)).toNat}"
  | .revert _ => "reverts"
  | .failed _ => "fails"
def deposit4 (code : Addr → List UInt8) (world : Addr → Storage) : String :=
  show_ (runMTx 1 code (tx H ALICE VAULT (depositCalldata 4 0xd0)) gas 3000 2000 world)
#eval IO.println s!"MODEL proved: {deposit4 (deployed H).code (after 0 H gas 3)}"
#eval IO.println s!"MODEL rounds-up: {deposit4 (updCode (deployed H).code VAULT roundsUp) (after 0 H gas 3)}"
#eval IO.println s!"MODEL substituted: {deposit4 (updCode (deployed H).code TOKEN liar) (after 0 H gas 3)}"
EOF
status=0
(cd "$here" && lake env lean "$work/Model.lean") >"$work/model.log" 2>&1 || status=$?
((status == 0)) || cat "$work/model.log" >&2
report "$( ((status == 0)) && grep -q "'liar_refuted' .*\[" "$work/model.log" && ! grep -q sorryAx "$work/model.log" && echo 1 || echo 0)" \
  "substituted asset: the kernel proves it does not satisfy ImplementsToken"
expect_model() {
  local got
  got=$(sed -n "s/^MODEL $1: //p" "$work/model.log")
  report "$([[ $got == "$2" ]] && echo 1 || echo 0)" "model, deposit 4 at 3 assets for 2 shares, $1: $got (expected $2)"
}
expect_model proved "returns 2, counts 7, holds 7"
expect_model rounds-up "returns 3, counts 7, holds 7"
expect_model substituted "returns 2, counts 7, holds 3"

# --- 5. Other inputs ----------------------------------------------------------------------------
expect_bind "vault_alt" ABI_MISMATCH "$vault_alt" "$token"
expect_bind "swapped directories" ABI_MISMATCH "$token" "$vault"
expect_bind "equal addresses" ADDRESS_MISMATCH "$vault" "$token" "$addr_v" "$addr_v"
expect_bind "zero token address" ADDRESS_MISMATCH "$vault" "$token" "$addr_v" "$addr_zero"
expect_bind "short vault address" ADDRESS_FORMAT "$vault" "$token" 0x1234 "$addr_t"

d=$(copy "$vault" unsealed)
patch_bytes "$d/runtime.hex" "$debit_at" 03 01
expect_bind "wrong byte, digests not updated" DIGEST_MISMATCH "$d" "$token"

d=$(copy "$token" token-constructor)
patch_bytes "$d/creation.hex" 0x33 01 02
reseal "$d"
expect_bind "wrong token constructor" CREATION_MISMATCH "$vault" "$d"

d=$(copy "$vault" plan)
jq '.state[3].root = 4' "$d/EVM.json" >"$work/evm.json"
mv "$work/evm.json" "$d/EVM.json"
jq '.wrapper.state[3].root = 4' "$d/build.json" >"$work/build.json"
mv "$work/build.json" "$d/build.json"
reseal "$d"
expect_bind "share root 3->4 in the plan" PLAN_MISMATCH "$d" "$token"

d=$(copy "$vault" abi)
jq 'map(if .name == "convertToAssets" then .stateMutability = "nonpayable" else . end)' "$d/abi.json" >"$work/abi.json"
mv "$work/abi.json" "$d/abi.json"
reseal "$d"
expect_bind "changed ABI" ABI_MISMATCH "$d" "$token"

d=$(copy "$vault" for-out)
status=0
err=$("$here/check.sh" --vault "$d" "$token" --vault-addr "$addr_v" --token-addr "$addr_t" \
  --out "$d/nested-report" 2>&1 >/dev/null) || status=$?
report "$([[ $status == 1 && $err == *"must not be written inside "* && ! -e $d/nested-report ]] && echo 1 || echo 0)" \
  "output inside an artifact directory: exit $status (expected exit 1 for that reason, nothing written)"

if ((failures)); then echo "$failures vault control(s) misbehaved" >&2; exit 1; fi
echo "all vault controls behave as expected"
