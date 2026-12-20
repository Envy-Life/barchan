#!/usr/bin/env bash
# Negative controls for RFC 0005 and, given the four Wave 1 directories, RFC 0008.
#
#   verification/mutants.sh <counter-dir> <add_two-dir> \
#     [<stored_counter-dir> <stored_add_two-dir> <caller_a-dir> <caller_b-dir>]
#
# Each mutant is a copy of a translated directory with one change and, unless the mutant is about
# stale digests, every manifest digest recomputed so that integrity checks pass. Each must fail
# check.sh with the expected named mismatch. Runtime byte mutants must also (a) fail to
# instantiate the proof layout in the kernel and (b) show a semantic counterexample in the model.
# Exit 0 only when every control behaves as expected.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/.." && pwd)
usage="usage: mutants.sh <counter-dir> <add_two-dir> [<stored_counter-dir> <stored_add_two-dir> <caller_a-dir> <caller_b-dir>]"
counter=$(cd "${1:?$usage}" && pwd)
add_two=$(cd "${2:?$usage}" && pwd)
stateful=0
if (($# == 6)); then
  stateful=1
  stored=$(cd "$3" && pwd); stored2=$(cd "$4" && pwd); caller_a=$(cd "$5" && pwd); caller_b=$(cd "$6" && pwd)
elif (($# != 2)); then
  echo "$usage" >&2; exit 1
fi
addr_a=0x1111111111111111111111111111111111111111
addr_b=0x2222222211111111111111111111111111111111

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
  if [[ -f $d/EVM.json ]]; then
    jq --arg h "$(sha "$d/EVM.json")" '.inputs["EVM.json"].sha256 = $h' "$tmp" >"$tmp.2" && mv "$tmp.2" "$tmp"
  fi
  for f in $(jq -r '.outputs | keys[]' "$tmp"); do
    jq --arg f "$f" --arg h "$(sha "$d/$f")" '.outputs[$f].sha256 = $h' "$tmp" >"$tmp.2" && mv "$tmp.2" "$tmp"
  done
  mv "$tmp" "$d/build.json"
}

# Replace the byte at `offset` (hex) of `file` (default runtime.hex), which must currently be `old`.
patch_byte() {
  local d=$1 offset=$2 old=$3 new=$4 file=${5:-runtime.hex} hex
  hex=$(sed 's/^0x//' "$d/$file" | tr -d '\n')
  local i=$((16#$offset * 2))
  [[ ${hex:i:2} == "$old" ]] || { echo "patch_byte: $file byte 0x$offset is ${hex:i:2}, not $old" >&2; exit 1; }
  printf '0x%s%s%s\n' "${hex:0:i}" "$new" "${hex:i+2}" >"$d/$file"
}

# The runtime with this mutation must not satisfy `<layout> mutant <param>`.
kernel_rejects() {
  local d=$1 layout=$2 param=$3 bytes file=$work/Mutant.lean
  bytes=$(sed 's/^0x//' "$d/runtime.hex" | tr -d '\n' | sed -E 's/(..)/0x\1, /g; s/, $//')
  printf 'import RattleVerify\nopen RattleVerify Proof\nset_option maxRecDepth 100000\ndef mutant : List UInt8 := [%s]\ntheorem t : %s mutant %s := by constructor <;> decide\n' \
    "$bytes" "$layout" "$param" >"$file"
  ! (cd "$here" && lake env lean "$file" >/dev/null 2>&1)
}

# The first case where the model disagrees with the reference: the input fields, then model and
# spec as the last two tab-separated fields.
counterexample() {
  "$verify" "$2" "$(tr -d '\n' <"$1/runtime.hex")" "$3" | awk -F'\t' '$(NF-1) != $NF && !seen { print; seen = 1 }'
}

# expect <name> <expected-code> <dir> [k]
# expect <name> <expected-code> <dir> <layout> <lean-param> <table-cmd> <table-param>
# With a layout (a bare k means `Layout k` and `table k`), the kernel must reject the runtime and
# the model must show a counterexample against the reference.
expect() {
  local name=$1 code=$2 d=$3 layout=${4:-} param=${5:-} tcmd=${6:-} tparam=${7:-} err status=0
  if [[ -n $layout && -z $param ]]; then param=$layout; layout=Layout; tcmd=table; tparam=$param; fi
  err=$("$here/check.sh" "$d" --out "$work/report-$name" 2>&1 >/dev/null) || status=$?
  local got
  got=$(grep -oE '^MISMATCH [A-Z_]+' <<<"$err" | head -1 | cut -d' ' -f2 || true)
  local line="$name: check.sh exit $status, $got (expected $code)"
  local ok=1
  [[ $status -eq 2 && $got == "$code" && ! -e $work/report-$name ]] || ok=0
  if [[ -n $layout ]]; then
    if kernel_rejects "$d" "$layout" "$param"; then line+="; kernel rejects $layout"; else line+="; KERNEL ACCEPTS"; ok=0; fi
    local cx
    cx=$(counterexample "$d" "$tcmd" "$tparam")
    if [[ -n $cx ]]; then
      local -a f
      IFS=$'\t' read -r -a f <<<"$cx"
      local n=${#f[@]}
      local cd=${f[n-3]}
      line+="; counterexample ${f[*]:0:n-3} calldata=${cd:0:12}…${cd: -4} model '${f[n-2]}' vs spec '${f[n-1]}'"
    else
      line+="; NO COUNTEREXAMPLE"; ok=0
    fi
  fi
  if ((ok)); then echo "ok   $line"; else echo "FAIL $line"; failures=$((failures + 1)); fi
}

fresh() { rm -rf "${work:?}/${1:?}"; cp -r "$2" "$work/$1"; echo "$work/$1"; }

# The kernel template must accept the unmodified runtimes, so a rejection below is about the bytes.
template_accepts() {
  if kernel_rejects "$1" "$2" "$3"; then
    echo "FAIL kernel template rejects the unmodified $2 $3 runtime" >&2; exit 1
  fi
}
template_accepts "$counter" Layout 1
template_accepts "$add_two" Layout 2
if ((stateful)); then
  template_accepts "$stored" StoredLayout 1
  template_accepts "$stored2" StoredLayout 2
  template_accepts "$caller_a" CallerLayout addrA
  template_accepts "$caller_b" CallerLayout addrB
fi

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
jq '.schema = "rattle-evm.build/9"' "$d/build.json" >"$d/b" && mv "$d/b" "$d/build.json"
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

# --- RFC 0008: storage, caller and creation (offsets from Proof/StatefulLayout.lean). ------------
if ((stateful)); then
  S=(StoredLayout 1 table-stored 1)
  d=$(fresh st-slot "$stored"); patch_byte "$d" 3e 5f 36; reseal "$d"
  expect stored-write-slot RUNTIME_NOT_PROVED "$d" "${S[@]}"
  d=$(fresh st-nowrite "$stored"); patch_byte "$d" 3f 55 50; reseal "$d"
  expect stored-omit-write RUNTIME_NOT_PROVED "$d" "${S[@]}"
  d=$(fresh st-guard "$stored"); patch_byte "$d" 74 fe fd; reseal "$d"
  expect stored-step-guard RUNTIME_NOT_PROVED "$d" "${S[@]}"
  d=$(fresh st-get "$stored"); patch_byte "$d" 5a ff fe; reseal "$d"
  expect stored-get-guard RUNTIME_NOT_PROVED "$d" "${S[@]}"
  d=$(fresh st-swap "$stored"); cp "$stored2/runtime.hex" "$stored2/creation.hex" "$d/"; reseal "$d"
  expect stored-swap-runtime MIR_RUNTIME_MISMATCH "$d" StoredLayout 1 table-stored 1
  d=$(fresh st-swap2 "$stored2"); cp "$stored/runtime.hex" "$stored/creation.hex" "$d/"; reseal "$d"
  expect stored-swap-runtime-add_two MIR_RUNTIME_MISMATCH "$d" StoredLayout 2 table-stored 2
  d=$(fresh st-create "$stored"); patch_byte "$d" 8d fd fe creation.hex; reseal "$d"
  expect stored-creation-byte CREATION_MISMATCH "$d"
  d=$(fresh st-create-len "$stored"); patch_byte "$d" 01 83 82 creation.hex; reseal "$d"
  expect stored-creation-length CREATION_MISMATCH "$d"
  d=$(fresh st-evm "$stored"); jq -c '.slot = 1' "$d/EVM.json" >"$d/e" && mv "$d/e" "$d/EVM.json"; reseal "$d"
  expect stored-config-file WRAPPER_MISMATCH "$d"
  d=$(fresh st-slot1 "$stored"); jq -c '.slot = 1' "$d/EVM.json" >"$d/e" && mv "$d/e" "$d/EVM.json"
  jq '.wrapper.slot = 1' "$d/build.json" >"$d/b" && mv "$d/b" "$d/build.json"; reseal "$d"
  expect stored-config-slot WRAPPER_MISMATCH "$d"
  d=$(fresh st-endpoint "$stored")
  jq '.endpoints[1].mutability = "payable"' "$d/build.json" >"$d/b" && mv "$d/b" "$d/build.json"
  expect stored-endpoint ABI_MISMATCH "$d"
  d=$(fresh st-missing "$stored"); rm "$d/creation.hex"
  expect stored-missing-creation DIGEST_MISMATCH "$d"

  C=(CallerLayout addrA table-caller "$addr_a")
  d=$(fresh ca-origin "$caller_a"); patch_byte "$d" 46 33 32; reseal "$d"
  expect caller-origin-for-caller RUNTIME_NOT_PROVED "$d" "${C[@]}"
  d=$(fresh ca-origin2 "$caller_a"); patch_byte "$d" 6c 33 32; reseal "$d"
  expect callerAddress-origin RUNTIME_NOT_PROVED "$d" "${C[@]}"
  d=$(fresh ca-high "$caller_a"); patch_byte "$d" 32 11 22; reseal "$d"
  expect caller-high-address-byte RUNTIME_NOT_PROVED "$d" "${C[@]}"
  d=$(fresh ca-low "$caller_a"); patch_byte "$d" 45 11 10; reseal "$d"
  expect caller-low-address-byte RUNTIME_NOT_PROVED "$d" "${C[@]}"
  d=$(fresh ca-swap "$caller_a"); cp "$caller_b/runtime.hex" "$caller_b/creation.hex" "$d/"; reseal "$d"
  expect caller-swap-runtime WRAPPER_MISMATCH "$d" CallerLayout addrA table-caller $addr_a
  d=$(fresh cb-swap "$caller_b"); cp "$caller_a/runtime.hex" "$caller_a/creation.hex" "$d/"; reseal "$d"
  expect caller-swap-runtime-b WRAPPER_MISMATCH "$d" CallerLayout addrB table-caller $addr_b
  d=$(fresh ca-addr "$caller_a")
  jq -c '.allowed = "0x3333333311111111111111111111111111111111"' "$d/EVM.json" >"$d/e" && mv "$d/e" "$d/EVM.json"
  jq '.wrapper.allowed = "0x3333333311111111111111111111111111111111"' "$d/build.json" >"$d/b" && mv "$d/b" "$d/build.json"
  reseal "$d"
  expect caller-config-address WRAPPER_MISMATCH "$d"
  d=$(fresh ca-create "$caller_a"); patch_byte "$d" 3d 11 22 creation.hex; reseal "$d"
  expect caller-creation-address CREATION_MISMATCH "$d"
fi

# --- Positive controls: the unmodified directories still prove. ---------------------------------
positives=("counter:$counter" "add_two:$add_two")
((stateful)) && positives+=("stored_counter:$stored" "stored_add_two:$stored2" "caller_a:$caller_a" "caller_b:$caller_b")
for pair in "${positives[@]}"; do
  if "$here/check.sh" "${pair#*:}" --out "$work/report-ok-${pair%%:*}" >/dev/null 2>&1; then
    echo "ok   ${pair%%:*}: unmodified directory proves"
  else
    echo "FAIL ${pair%%:*}: unmodified directory does not prove"; failures=$((failures + 1))
  fi
done

if ((failures)); then echo "$failures control(s) failed" >&2; exit 1; fi
echo "all controls behaved as expected"
