#!/usr/bin/env bash
# Negative controls for RFC 0005.
#
#   verification/mutants.sh <counter-artifact-dir> <add_two-artifact-dir>
#
# Each mutant is a copy of a translated directory with one change and, unless the mutant is about
# stale digests, every manifest digest recomputed so that integrity checks pass. Each must fail
# check.sh with the expected named mismatch. Runtime byte mutants must also (a) fail to
# instantiate the proof layout in the kernel and (b) show a semantic counterexample in the model.
# Exit 0 only when every control behaves as expected.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/.." && pwd)
counter=$(cd "${1:?usage: mutants.sh <counter-dir> <add_two-dir>}" && pwd)
add_two=$(cd "${2:?usage: mutants.sh <counter-dir> <add_two-dir>}" && pwd)

if [[ -x $repo/.toolchain/elan/bin/lake ]]; then
  export ELAN_HOME=$repo/.toolchain/elan PATH=$repo/.toolchain/elan/bin:$PATH
elif [[ -x $repo/.toolchain/lean/bin/lake ]]; then
  export PATH=$repo/.toolchain/lean/bin:$PATH
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
(cd "$here" && lake build >"$work/build.log" 2>&1) || { cat "$work/build.log" >&2; exit 1; }
verify=$here/.lake/build/bin/rattle-verify
failures=0

sha() { sha256sum "$1" | cut -d' ' -f1; }

# Rewrite every output digest, and the MIR input digest, from the files as they now are.
reseal() {
  local d=$1 tmp
  tmp=$(mktemp)
  jq --arg mir "$(sha "$d/mir.txt")" '.inputs.mir_export.sha256 = $mir' "$d/build.json" >"$tmp"
  for f in $(jq -r '.outputs | keys[]' "$tmp"); do
    jq --arg f "$f" --arg h "$(sha "$d/$f")" '.outputs[$f].sha256 = $h' "$tmp" >"$tmp.2" && mv "$tmp.2" "$tmp"
  done
  mv "$tmp" "$d/build.json"
}

# Replace the runtime byte at `offset` (hex), which must currently be `old`, with `new`.
patch_byte() {
  local d=$1 offset=$2 old=$3 new=$4 hex
  hex=$(sed 's/^0x//' "$d/runtime.hex" | tr -d '\n')
  local i=$((16#$offset * 2))
  [[ ${hex:i:2} == "$old" ]] || { echo "patch_byte: byte 0x$offset is ${hex:i:2}, not $old" >&2; exit 1; }
  printf '0x%s%s%s\n' "${hex:0:i}" "$new" "${hex:i+2}" >"$d/runtime.hex"
}

# The runtime with this mutation must not satisfy the proof layout for k.
kernel_rejects() {
  local d=$1 k=$2 bytes file=$work/Mutant.lean
  bytes=$(sed 's/^0x//' "$d/runtime.hex" | tr -d '\n' | sed -E 's/(..)/0x\1, /g; s/, $//')
  printf 'import RattleVerify\nopen RattleVerify Proof\ndef mutant : List UInt8 := [%s]\ntheorem t : Layout mutant %s := by constructor <;> decide\n' \
    "$bytes" "$k" >"$file"
  ! (cd "$here" && lake env lean "$file" >/dev/null 2>&1)
}

# The first case where the model disagrees with the reference for k, as `value calldata model spec`.
counterexample() {
  "$verify" table "$(tr -d '\n' <"$1/runtime.hex")" "$2" | awk -F'\t' '$3 != $4 && !seen { print; seen = 1 }'
}

# expect <name> <expected-code> <dir> [k-for-kernel-and-model]
expect() {
  local name=$1 code=$2 d=$3 k=${4:-} err status=0
  err=$("$here/check.sh" "$d" --out "$work/report-$name" 2>&1 >/dev/null) || status=$?
  local got
  got=$(grep -oE '^MISMATCH [A-Z_]+' <<<"$err" | head -1 | cut -d' ' -f2 || true)
  local line="$name: check.sh exit $status, $got (expected $code)"
  local ok=1
  [[ $status -eq 2 && $got == "$code" && ! -e $work/report-$name ]] || ok=0
  if [[ -n $k ]]; then
    if kernel_rejects "$d" "$k"; then line+="; kernel rejects layout"; else line+="; KERNEL ACCEPTS"; ok=0; fi
    local cx
    cx=$(counterexample "$d" "$k")
    if [[ -n $cx ]]; then
      IFS=$'\t' read -r v cd m s <<<"$cx"
      line+="; counterexample value=$v calldata=${cd:0:12}…${cd: -4} model '$m' vs spec '$s'"
    else
      line+="; NO COUNTEREXAMPLE"; ok=0
    fi
  fi
  if ((ok)); then echo "ok   $line"; else echo "FAIL $line"; failures=$((failures + 1)); fi
}

fresh() { rm -rf "${work:?}/${1:?}"; cp -r "$2" "$work/$1"; echo "$work/$1"; }

# The kernel template must accept the unmodified runtimes, so a rejection below is about the bytes.
for pair in "1:$counter" "2:$add_two"; do
  if kernel_rejects "${pair#*:}" "${pair%%:*}"; then
    echo "FAIL kernel template rejects the unmodified k=${pair%%:*} runtime" >&2; exit 1
  fi
done

# --- Runtime bytes (offsets from the layout in RattleVerify/Proof/Layout.lean). -----------------
d=$(fresh guard "$counter"); patch_byte "$d" 42 fe fd; reseal "$d"
expect guard-limit RUNTIME_NOT_PROVED "$d" 1
d=$(fresh guard-up "$counter"); patch_byte "$d" 42 fe ff; reseal "$d"
expect guard-limit-up RUNTIME_NOT_PROVED "$d" 1
d=$(fresh addend "$counter"); patch_byte "$d" 49 01 03; reseal "$d"
expect addend RUNTIME_NOT_PROVED "$d" 1
d=$(fresh selector "$counter"); patch_byte "$d" 0d 30 31; reseal "$d"
expect selector RUNTIME_NOT_PROVED "$d" 1
d=$(fresh jump "$counter"); patch_byte "$d" 2b 40 4d; reseal "$d"
expect jump-target RUNTIME_NOT_PROVED "$d" 1
d=$(fresh jump-bad "$counter"); patch_byte "$d" 2b 40 41; reseal "$d"
expect jump-target-invalid RUNTIME_NOT_PROVED "$d" 1
d=$(fresh add-two-guard "$add_two"); patch_byte "$d" 42 fd fe; reseal "$d"
expect add_two-guard-limit RUNTIME_NOT_PROVED "$d" 2

# --- Swapped runtimes: the other proved literal under this MIR. ---------------------------------
d=$(fresh swap "$counter"); cp "$add_two/runtime.hex" "$d/runtime.hex"; reseal "$d"
expect swap-runtime MIR_RUNTIME_MISMATCH "$d" 1
d=$(fresh swap2 "$add_two"); cp "$counter/runtime.hex" "$d/runtime.hex"; reseal "$d"
expect swap-runtime-add_two MIR_RUNTIME_MISMATCH "$d" 2

# --- MIR and manifest. ----------------------------------------------------------------------------
d=$(fresh mir-const "$counter"); sed -i 's/const u8 1$/const u8 2/' "$d/mir.txt"; reseal "$d"
expect mir-constant MIR_RUNTIME_MISMATCH "$d"
d=$(fresh mir-const3 "$counter"); sed -i 's/const u8 1$/const u8 3/' "$d/mir.txt"; reseal "$d"
expect mir-constant-unproved MIR_CONSTANT "$d"
d=$(fresh mir-mode "$counter"); sed -i 's/add strict/add wrapping/' "$d/mir.txt"; reseal "$d"
expect mir-wrapping MIR_MODE "$d"
d=$(fresh mir-extra "$counter")
sed -i 's/^ops 2$/ops 3/; s/^op 1 return copy 1$/op 1 assign 2 binary add strict u8 copy 1 const u8 1\nop 2 return copy 2/' "$d/mir.txt"
sed -i 's/^local 2 var non-null$/local 2 var u8/' "$d/mir.txt"; reseal "$d"
expect mir-second-add MIR_SHAPE "$d"
d=$(fresh swap-both "$counter"); cp "$add_two/runtime.hex" "$add_two/mir.txt" "$d/"; reseal "$d"
expect swap-mir-and-runtime MANIFEST_IDENTITY "$d"
d=$(fresh abi "$counter")
jq '.functions[0].selector = "0xd6b46331"' "$d/build.json" >"$d/b" && mv "$d/b" "$d/build.json"
expect manifest-selector ABI_MISMATCH "$d"
d=$(fresh stale "$counter"); patch_byte "$d" 42 fe fd
expect stale-digest DIGEST_MISMATCH "$d"
d=$(fresh extra "$counter"); echo extra >"$d/notes.txt"
expect extra-file DIGEST_MISMATCH "$d"
d=$(fresh schema "$counter")
jq '.schema = "rattle-evm.build/3"' "$d/build.json" >"$d/b" && mv "$d/b" "$d/build.json"
expect unknown-schema SCHEMA_UNKNOWN "$d"

# --- Files and source proof status. ---------------------------------------------------------------
d=$(fresh missing "$counter"); rm "$d/abi.json"
expect missing-file DIGEST_MISMATCH "$d"
d=$(fresh nonutf8 "$counter"); printf '\xff' >>"$d/mir.txt"; reseal "$d"
expect non-utf8-mir MIR_HEADER "$d"
d=$(fresh two-space "$counter"); echo extra >"$d/a  b"
expect two-space-file DIGEST_MISMATCH "$d"
d=$(fresh status "$counter")
jq '.proof.status = "trust-me"' "$d/build.json" >"$d/b" && mv "$d/b" "$d/build.json"
expect unknown-status SOURCE_STATUS "$d"
d=$(fresh spoof "$counter")
jq '.proof = {status: "proved"}' "$d/build.json" >"$d/b" && mv "$d/b" "$d/build.json"
expect proved-without-digests SOURCE_STATUS "$d"

# A report path that reaches the artifact directory through a symlink must be refused.
d=$(fresh link "$counter"); ln -s "$d" "$work/link"
if "$here/check.sh" "$d" --out "$work/link/report" >/dev/null 2>&1 || [[ -e $d/report ]]; then
  echo "FAIL report-through-symlink: check.sh wrote inside the artifact directory"; failures=$((failures + 1))
else
  echo "ok   report-through-symlink: refused, nothing written"
fi

# --- Positive controls: the unmodified directories still prove. ---------------------------------
for pair in "counter:$counter" "add_two:$add_two"; do
  if "$here/check.sh" "${pair#*:}" --out "$work/report-ok-${pair%%:*}" >/dev/null 2>&1; then
    echo "ok   ${pair%%:*}: unmodified directory proves"
  else
    echo "FAIL ${pair%%:*}: unmodified directory does not prove"; failures=$((failures + 1))
  fi
done

if ((failures)); then echo "$failures control(s) failed" >&2; exit 1; fi
echo "all controls behaved as expected"
