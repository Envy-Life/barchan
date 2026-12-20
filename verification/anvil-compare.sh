#!/usr/bin/env bash
# Compare the executable model and the reference behaviour with Anvil on the call matrix.
#
#   verification/anvil-compare.sh <artifact-dir> --out <new-results-dir> [--source <mir-export>]
#
# Binds the directory first (as check.sh does) and runs a private loopback Anvil node.
#
# - A pure runtime (RFC 0005) is installed at a fixed address with `anvil_setCode`, with one
#   `eth_call` per case from `rattle-verify table`.
# - A storage or caller contract (RFC 0008) is deployed by a mined transaction of its creation.hex,
#   and the installed code must equal runtime.hex. Each case from `table-stored` or `table-caller`
#   sets slot 0 with `anvil_setStorageAt`, then runs `eth_call` and a mined transaction from the
#   case's origin. When the caller differs from the origin, the transaction goes through a
#   forwarder installed at the caller's address for that case only. The result compares the return
#   or revert data and slot 0 afterwards, and checks the receipt status, no logs and slot 4.
#
# `--source` names the export the directory was translated from; its digest must match the
# manifest's `inputs.mir_export`, and the summary records its path. The summary also records
# the build.json digest and the checkout's Git revision.
#
# Exit 0 writes `results.tsv` and `summary.json`; any disagreement among model, reference and Anvil
# prints the rows and exits 2 without results.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/.." && pwd)
die() { echo "error: $*" >&2; exit 1; }

usage="usage: anvil-compare.sh <artifact-dir> --out <dir> [--source <mir-export>]"
artifacts=${1:?$usage}
[[ ${2:-} == --out && -n ${3:-} ]] || die "$usage"
source_path=""
if [[ $# -gt 3 ]]; then
  [[ $# -eq 5 && $4 == --source && -n $5 ]] || die "$usage"
  [[ -f $5 ]] || die "no source export at $5"
  source_path=$(realpath -- "$5")
fi
artifacts=$(cd "$artifacts" && pwd -P)
out=$(realpath -m -- "$3")   # resolved now, before the script changes directory
case "$out/" in "$artifacts"/*) die "the results must not be written inside $artifacts" ;; esac
[[ ! -e $out ]] || { echo "MISMATCH REPORT_EXISTS: $out already exists" >&2; exit 2; }

if [[ -x $repo/.toolchain/elan/bin/lake ]]; then
  export ELAN_HOME=$repo/.toolchain/elan PATH=$repo/.toolchain/elan/bin:$PATH
fi
for tool in lake anvil curl jq sha256sum realpath xxd git; do
  command -v "$tool" >/dev/null || die "$tool is not installed"
done
# The pin that src/tools/anvil.rs requires; the evidence is about this node.
anvil_version=$(anvil --version | head -1)
[[ $anvil_version == *1.5.1-v1.5.1* ]] || die "anvil is not 1.5.1: $anvil_version"

build_sha=$(sha256sum <"$artifacts/build.json" | cut -d' ' -f1)
source_rel=null
if [[ -n $source_path ]]; then
  source_sha=$(sha256sum <"$source_path" | cut -d' ' -f1)
  recorded=$(jq -r '.inputs.mir_export.sha256 // empty' "$artifacts/build.json")
  [[ $source_sha == "$recorded" ]] \
    || die "$source_path (sha256 $source_sha) is not the export build.json records (${recorded:-none})"
  case "$source_path" in
    "$repo"/*) source_rel=$(jq -n --arg p "${source_path#"$repo"/}" '$p') ;;
    *) source_rel=$(jq -n --arg p "$source_path" '$p') ;;
  esac
fi
revision=$(git -C "$repo" rev-parse HEAD)
# Whether the model sources differ from that revision, which would make the revision misleading.
if [[ -z $(git -C "$repo" status --porcelain -- verification) ]]; then model_clean=true; else model_clean=false; fi

work=$(mktemp -d)
anvil_pid=""
stage=""
cleanup() {
  [[ -z $anvil_pid ]] || kill "$anvil_pid" 2>/dev/null || true
  rm -rf "$work" ${stage:+"$stage"}
}
trap cleanup EXIT

cd "$here"
lake build rattle-verify >"$work/build.log" 2>&1 || { cat "$work/build.log" >&2; die "lake build failed"; }
verify=$here/.lake/build/bin/rattle-verify
(cd "$artifacts" && find . -mindepth 1 -maxdepth 1 -type f -printf '%f\0' | sort -z | xargs -0 sha256sum --) \
  >"$work/sha256sums"
"$verify" bind "$artifacts" "$work/sha256sums" >"$work/binding.json"
k=$(jq -r .k "$work/binding.json")
kind=$(jq -r .kind "$work/binding.json")
runtime=$(tr -d '\n' <"$artifacts/runtime.hex")

# --- A private node on loopback. The OS picks a free port, so no other node can answer. ----------
anvil --host 127.0.0.1 --port 0 --hardfork cancun >"$work/anvil.log" 2>&1 &
anvil_pid=$!
port=""
for _ in $(seq 100); do
  port=$(sed -n 's/^Listening on 127\.0\.0\.1:\([0-9]*\)$/\1/p' "$work/anvil.log" | head -1)
  [[ -z $port ]] || break
  kill -0 "$anvil_pid" 2>/dev/null || break
  sleep 0.1
done
[[ -n $port ]] || { cat "$work/anvil.log" >&2; die "could not start anvil on loopback"; }
url=http://127.0.0.1:$port

rpc() {
  curl -sf -H 'content-type: application/json' "$url" \
    -d "$(jq -cn --arg m "$1" --argjson p "$2" '{jsonrpc:"2.0",id:1,method:$m,params:$p}')"
}

from=0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
if [[ $kind == pure ]]; then
  address=0x00000000000000000000000000000000c0ffee00
  rpc anvil_setCode "$(jq -cn --arg a "$address" --arg c "$runtime" '[$a,$c]')" >/dev/null \
    || die "anvil_setCode failed"
  installed=$(rpc eth_getCode "$(jq -cn --arg a "$address" '[$a,"latest"]')" | jq -r .result) \
    || die "eth_getCode failed"
  [[ $installed == "$runtime" ]] || die "the node did not install the runtime bytes"

  # --- The matrix. ---------------------------------------------------------------------------------
  "$verify" table "$runtime" "$k" >"$work/table.tsv"
  printf 'value\tcalldata\tmodel\tspec\tanvil\n' >"$work/results.tsv"
  while IFS=$'\t' read -r value calldata model spec; do
    params=$(jq -cn --arg f "$from" --arg t "$address" --arg d "$calldata" --arg v "$(printf '0x%x' "$value")" \
      '[{from:$f,to:$t,data:$d,value:$v},"latest"]')
    response=$(rpc eth_call "$params") || die "eth_call failed for value $value calldata $calldata"
    anvil_outcome=$(jq -r '
      if has("result") then "return " + .result
      elif (.error.message // "" | test("revert")) then "revert " + ((.error.data // "0x") | if type == "string" then . else "0x" end)
      else "error " + (.error.message // "unknown") end' <<<"$response")
    printf '%s\t%s\t%s\t%s\t%s\n' "$value" "$calldata" "$model" "$spec" "$anvil_outcome" >>"$work/results.tsv"
  done <"$work/table.tsv"
  method="anvil_setCode of runtime.hex at a fixed address, then eth_call per case on loopback"
  columns="value, calldata, model (RattleVerify.Evm.run), spec (Spec.spec k), anvil"
else
  gas=0x200000
  rich=0x56bc75e2d63100000
  zero=0x0000000000000000000000000000000000000000000000000000000000000000
  # Mine one transaction and print its receipt.
  send() {
    local params hash
    params=$(jq -cn --arg f "$1" --arg t "$2" --arg d "$3" --arg v "$4" --arg g "$gas" \
      '[{from:$f,data:$d,value:$v,gas:$g} + (if $t == "" then {} else {to:$t} end)]')
    hash=$(rpc eth_sendTransaction "$params" | jq -r '.result // empty') || return 1
    [[ -n $hash ]] || return 1
    rpc eth_getTransactionReceipt "$(jq -cn --arg h "$hash" '[$h]')" | jq -c .result
  }
  storage_at() { rpc eth_getStorageAt "$(jq -cn --arg a "$1" --arg s "$2" '[$a,$s,"latest"]')" | jq -r .result; }
  # CALLDATACOPY, then CALL the target with all gas, the call value and the calldata, and return
  # or revert with its return data. The target sees this contract's address as its caller.
  forwarder() { printf '0x365f5f375f5f365f3473%s5af13d5f5f3e602a573d5ffd5b3d5ff3' "${1#0x}"; }

  receipt=$(send "$from" "" "$(tr -d '\n' <"$artifacts/creation.hex")" 0x0) || die "the deployment transaction failed"
  [[ $(jq -r .status <<<"$receipt") == 0x1 ]] || die "the deployment transaction reverted"
  address=$(jq -r .contractAddress <<<"$receipt")
  installed=$(rpc eth_getCode "$(jq -cn --arg a "$address" '[$a,"latest"]')" | jq -r .result) \
    || die "eth_getCode failed"
  if [[ $installed != "$runtime" ]]; then
    echo "MISMATCH ANVIL_DISAGREES: creation.hex installed code other than runtime.hex" >&2; exit 2
  fi
  [[ $(storage_at "$address" 0x0) == "$zero" ]] || die "creation wrote slot 0"

  if [[ $kind == stored-counter ]]; then
    "$verify" table-stored "$runtime" "$k" >"$work/table.tsv"
  else
    "$verify" table-caller "$runtime" "$(jq -r .allowed "$work/binding.json")" >"$work/table.tsv"
  fi
  printf 'slot0\tcaller\torigin\tvalue\tcalldata\tmodel\tspec\tanvil\treceipt\n' >"$work/results.tsv"
  while IFS=$'\t' read -r slot0 caller origin value calldata model spec; do
    rpc anvil_setStorageAt "$(jq -cn --arg a "$address" --arg v "$slot0" '[$a,"0x0",$v]')" >/dev/null \
      || die "anvil_setStorageAt failed"
    to=$address
    if [[ $caller != "$origin" ]]; then
      to=$caller
      rpc anvil_setCode "$(jq -cn --arg a "$caller" --arg c "$(forwarder "$address")" '[$a,$c]')" >/dev/null \
        || die "could not install the forwarder"
    fi
    rpc anvil_impersonateAccount "$(jq -cn --arg a "$origin" '[$a]')" >/dev/null || die "impersonation failed"
    rpc anvil_setBalance "$(jq -cn --arg a "$origin" --arg b "$rich" '[$a,$b]')" >/dev/null || die "anvil_setBalance failed"
    v=$(printf '0x%x' "$value")
    params=$(jq -cn --arg f "$origin" --arg t "$to" --arg d "$calldata" --arg v "$v" --arg g "$gas" \
      '[{from:$f,to:$t,data:$d,value:$v,gas:$g},"latest"]')
    response=$(rpc eth_call "$params") || die "eth_call failed for $calldata"
    outcome=$(jq -r '
      if has("result") then "return " + .result
      elif (.error.message // "" | test("revert")) then "revert " + ((.error.data // "0x") | if type == "string" then . else "0x" end)
      else "error " + (.error.message // "unknown") end' <<<"$response")
    receipt=$(send "$origin" "$to" "$calldata" "$v") || die "the transaction failed to mine for $calldata"
    after=$(storage_at "$address" 0x0)
    slot4=$(storage_at "$address" 0x4)
    if [[ $caller != "$origin" ]]; then
      rpc anvil_setCode "$(jq -cn --arg a "$caller" '[$a,"0x"]')" >/dev/null || die "could not remove the forwarder"
    fi
    # The receipt must agree with eth_call: success exactly for a return, no logs, slot 4 untouched.
    status=$(jq -r .status <<<"$receipt")
    logs=$(jq -r '.logs | length' <<<"$receipt")
    expected_status=0x0
    [[ $outcome != return* ]] || expected_status=0x1
    check="ok"
    [[ $status == "$expected_status" && $logs == 0 && $slot4 == "$zero" ]] || check="status=$status logs=$logs slot4=$slot4"
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$slot0" "$caller" "$origin" "$value" "$calldata" \
      "$model" "$spec" "$outcome slot0=$after" "$check" >>"$work/results.tsv"
  done <"$work/table.tsv"
  method="mined deployment of creation.hex; per case anvil_setStorageAt of slot 0, eth_call and a mined transaction from the case's origin, through a forwarder at the caller's address when they differ; slot 0 and slot 4 read with eth_getStorageAt"
  columns="slot0 before, caller, origin, value, calldata, model (RattleVerify.Evm.runTx), spec, anvil (eth_call outcome and slot 0 after the mined transaction), receipt check"
fi

cases=$(($(wc -l <"$work/results.tsv") - 1))
# Model, reference and Anvil are the three columns before the last for a stateful table.
if ! awk -F'\t' -v pure="$([[ $kind == pure ]] && echo 1 || echo 0)" '
    NR == 1 { next }
    pure && !($3 == $4 && $4 == $5) { print; bad = 1 }
    !pure && !($6 == $7 && $7 == $8 && $9 == "ok") { print; bad = 1 }
    END { exit bad }' \
    "$work/results.tsv" >"$work/disagree.tsv"; then
  echo "MISMATCH ANVIL_DISAGREES: model, reference and Anvil differ on these cases:" >&2
  cat "$work/disagree.tsv" >&2
  exit 2
fi

mkdir -p "$(dirname "$out")"
stage=$out.tmp.$$
mkdir "$stage"
cp "$work/results.tsv" "$stage/"
jq -n --slurpfile b "$work/binding.json" --arg anvil "$anvil_version" \
  --arg cases "$cases" --arg runtime_sha "$(printf '%s' "${runtime#0x}" | xxd -r -p | sha256sum | cut -d' ' -f1)" \
  --argjson source "$source_rel" --arg build_sha "$build_sha" --arg revision "$revision" \
  --argjson model_clean "$model_clean" --arg method "$method" --arg columns "$columns" \
  '{schema: "rattle-evm.anvil-compare/1", result: "agree", k: $b[0].k, kind: $b[0].kind, crate: $b[0].crate,
    source: $source, build_json_sha256: $build_sha, revision: $revision, verification_clean: $model_clean,
    runtime_bytes_sha256: $runtime_sha, cases: ($cases | tonumber), anvil: $anvil, hardfork: "cancun",
    method: $method,
    invocation: "verification/anvil-compare.sh <artifact-dir> --out <new-dir> [--source <mir-export>]",
    columns: $columns}' >"$stage/summary.json"
# Claim the directory atomically, then publish summary.json last: it is the success marker.
mkdir "$out" 2>/dev/null || { echo "MISMATCH REPORT_EXISTS: $out already exists" >&2; exit 2; }
mv "$stage/results.tsv" "$out/"
mv "$stage/summary.json" "$out/"
echo "agree: $cases cases, model = reference = Anvil ($kind, k=$k)"
echo "results: $out"
