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

# shellcheck source=verification/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"
usage="usage: mutants.sh <counter-dir> <add_two-dir> [<stored_counter-dir> <stored_add_two-dir> <caller_a-dir> <caller_b-dir>]"
counter=$(cd "${1:?$usage}" && pwd)
add_two=$(cd "${2:?$usage}" && pwd)
stateful=0
if (($# == 6)); then
  stateful=1
  stored=$(cd "$3" && pwd); stored2=$(cd "$4" && pwd); caller_a=$(cd "$5" && pwd); caller_b=$(cd "$6" && pwd)
elif (($# != 2)); then
  die "$usage"
fi
addr_a=0x1111111111111111111111111111111111111111
addr_b=0x2222222211111111111111111111111111111111

use_pinned_lean
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
prepared_env=$work/env
"$here/check.sh" --prepare-env "$prepared_env" >"$work/build.log" 2>&1 || { cat "$work/build.log" >&2; exit 1; }
verify=$here/.lake/build/bin/barchan-verify
failures=0

# shellcheck source=verification/controls.sh
source "$here/controls.sh"

queue_template accept "$counter" Layout 1
queue_template accept "$add_two" Layout 2
if ((stateful)); then
  queue_template accept "$stored" StoredLayout 1
  queue_template accept "$stored2" StoredLayout 2
  queue_template accept "$caller_a" CallerLayout addrA
  queue_template accept "$caller_b" CallerLayout addrB
fi
wait_templates

# --- Runtime bytes (offsets from the layout in BarchanVerify/Proof/Layout.lean). -----------------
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
expect mir-constant-3 MIR_RUNTIME_MISMATCH "$d"
d=$(fresh mir-const256 "$counter"); sed -i 's/const u8 1$/const u8 256/' "$d/mir.txt"; reseal "$d"
expect mir-constant-out-of-range MIR_CONSTANT "$d"
d=$(fresh mir-mode "$counter"); sed -i 's/add strict/add wrapping/' "$d/mir.txt"; reseal "$d"
expect mir-wrapping MIR_MODE "$d"
d=$(fresh mir-extra "$counter")
sed -i 's/^ops 2$/ops 3/; s/^op 1 return copy 1$/op 1 assign 2 binary add strict u8 copy 1 const u8 1\nop 2 return copy 2/' "$d/mir.txt"
sed -i 's/^local 2 var non-null$/local 2 var u8/' "$d/mir.txt"; reseal "$d"
expect mir-second-add MIR_RUNTIME_MISMATCH "$d"
d=$(fresh mir-overflow "$counter")
sed -i 's/const u8 1$/const u8 200/; s/^ops 2$/ops 3/; s/^op 1 return copy 1$/op 1 assign 2 binary add strict u8 copy 1 const u8 200\nop 2 return copy 2/' "$d/mir.txt"
sed -i 's/^local 2 var non-null$/local 2 var u8/' "$d/mir.txt"; reseal "$d"
expect mir-overflow-domain MIR_SHAPE "$d"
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
jq '.schema = "barchan.build/9"' "$d/build.json" >"$d/b" && mv "$d/b" "$d/build.json"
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
status=0
err=$("$here/check.sh" "${check_env_args[@]}" "$d" --out "$work/link/report" 2>&1 >/dev/null) || status=$?
if [[ $status == 1 && $err == *"must not be written inside "* && ! -e $d/report ]]; then
  queue_line 0 "ok   report-through-symlink: refused, nothing written"
else
  queue_line 1 "FAIL report-through-symlink: check.sh exit $status: $err"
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
else
  queue_line 0 "skip stateful: pass <stored_counter> <stored_add_two> <caller_a> <caller_b> to check 20 RFC 0008 controls"
fi

finish_controls

# --- Stale build: a binder built from edited sources must not outlive the edit. -------------------
# In a copy of the project, build an edited binder with `lake build` alone and restore the sources. A prepared
# environment recorded before the edit must be refused, by flag and as a read-only installation, and a normal
# run must rebuild the binder.
stale=$work/stale-project
copy_proof_project "$stale"
cp "$here/check.sh" "$here/lib.sh" "$stale/"
installed_env=$stale/.lake/prepared-env
# expect_stale <name> <expected exit status and reason> <artifact dir> [check.sh arguments…]
expect_stale() {
  local name=$1 want=$2 got status=0
  shift 2
  got=$("$stale/check.sh" "$@" --out "$work/report-stale-$name" 2>&1 >/dev/null) || status=$?
  got="$status $(grep -oE '^MISMATCH [A-Z_]+|does not match the proofs|were rebuilt during this check' <<<"$got" |
    head -1 | sed 's/^MISMATCH //' || true)"
  if [[ $got == "$want" ]]; then echo "ok   stale-binder-$name: check.sh exit $got"
  else echo "FAIL stale-binder-$name: check.sh exit $got (expected $want)"; failures=$((failures + 1)); fi
}
"$stale/check.sh" --prepare-env "$installed_env" >"$work/stale-build.log" 2>&1 || { cat "$work/stale-build.log" >&2; exit 1; }
expect_stale prepared "2 ABI_MISMATCH" "$work/abi" --prepared-env "$installed_env"
chmod a-w "$stale/.lake"
expect_stale installed "2 ABI_MISMATCH" "$work/abi"
chmod u+w "$stale/.lake"
sed -i 's/"ABI_MISMATCH"/"EDITED_BINDER"/' "$stale/BarchanVerify/Bind.lean"
(cd "$stale" && lake build) >"$work/stale-build.log" 2>&1 || { cat "$work/stale-build.log" >&2; exit 1; }
grep -qa EDITED_BINDER "$stale/.lake/build/bin/barchan-verify" || die "the stale-binder edit did not reach the binary"
cp "$here/BarchanVerify/Bind.lean" "$stale/BarchanVerify/Bind.lean"
expect_stale refused "1 does not match the proofs" "$work/abi" --prepared-env "$installed_env"
if [[ $(id -u) != 0 ]]; then
  chmod a-w "$stale/.lake"
  expect_stale refused-installed "1 does not match the proofs" "$work/abi"
  chmod u+w "$stale/.lake"
else
  echo "skip stale-binder-refused-installed: root can write a read-only directory"
fi
expect_stale rebuilt "2 ABI_MISMATCH" "$work/abi"
# A module replaced while a check runs. The check calls git after the replay, so a git that touches one stands in
# for a concurrent `lake build` that changed only a proof and left the binder alone.
mkdir "$work/shim"
module=$stale/.lake/build/lib/lean/BarchanVerify/Proof/AutoVerify.olean
[[ -f $module ]] || die "$module is missing"
printf '#!/bin/sh\ntouch %q\nexec %q "$@"\n' "$module" "$(command -v git)" >"$work/shim/git"
chmod +x "$work/shim/git"
PATH=$work/shim:$PATH expect_stale concurrent "1 were rebuilt during this check" "$counter"

# --- Positive controls: the unmodified directories still prove. ---------------------------------
positives=("counter:$counter" "add_two:$add_two")
((stateful)) && positives+=("stored_counter:$stored" "stored_add_two:$stored2" "caller_a:$caller_a" "caller_b:$caller_b")
for pair in "${positives[@]}"; do
  if "$here/check.sh" "${check_env_args[@]}" "${pair#*:}" --out "$work/report-ok-${pair%%:*}" >/dev/null 2>&1; then
    echo "ok   ${pair%%:*}: unmodified directory proves"
  else
    echo "FAIL ${pair%%:*}: unmodified directory does not prove"; failures=$((failures + 1))
  fi
done

if ((failures)); then echo "$failures control(s) failed" >&2; exit 1; fi
echo "all controls behaved as expected"
