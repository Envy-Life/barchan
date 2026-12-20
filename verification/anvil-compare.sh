#!/usr/bin/env bash
# Compare the executable model and the reference behaviour with Anvil on the call matrix (RFC 0005).
#
#   verification/anvil-compare.sh <artifact-dir> --out <new-results-dir>
#
# Binds the directory first (as check.sh does), installs the exact runtime bytes at a fixed
# address on a private loopback Anvil node with `anvil_setCode`, and issues one `eth_call` per
# case from `rattle-verify table`. Exit 0 writes `results.tsv` and `summary.json`; any
# disagreement among model, reference and Anvil prints the rows and exits 2 without results.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/.." && pwd)
die() { echo "error: $*" >&2; exit 1; }

artifacts=${1:?usage: anvil-compare.sh <artifact-dir> --out <dir>}
[[ ${2:-} == --out && -n ${3:-} ]] || die "usage: anvil-compare.sh <artifact-dir> --out <dir>"
artifacts=$(cd "$artifacts" && pwd -P)
out=$(realpath -m -- "$3")   # resolved now, before the script changes directory
case "$out/" in "$artifacts"/*) die "the results must not be written inside $artifacts" ;; esac
[[ ! -e $out ]] || { echo "MISMATCH REPORT_EXISTS: $out already exists" >&2; exit 2; }

if [[ -x $repo/.toolchain/elan/bin/lake ]]; then
  export ELAN_HOME=$repo/.toolchain/elan PATH=$repo/.toolchain/elan/bin:$PATH
fi
for tool in lake anvil curl jq sha256sum realpath xxd; do
  command -v "$tool" >/dev/null || die "$tool is not installed"
done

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

address=0x00000000000000000000000000000000c0ffee00
from=0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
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

cases=$(($(wc -l <"$work/results.tsv") - 1))
if ! awk -F'\t' 'NR > 1 && !($3 == $4 && $4 == $5) { print; bad = 1 } END { exit bad }' \
    "$work/results.tsv" >"$work/disagree.tsv"; then
  echo "MISMATCH ANVIL_DISAGREES: model, reference and Anvil differ on these cases:" >&2
  cat "$work/disagree.tsv" >&2
  exit 2
fi

mkdir -p "$(dirname "$out")"
stage=$out.tmp.$$
mkdir "$stage"
cp "$work/results.tsv" "$stage/"
jq -n --slurpfile b "$work/binding.json" --arg anvil "$(anvil --version | head -1)" \
  --arg cases "$cases" --arg runtime_sha "$(printf '%s' "${runtime#0x}" | xxd -r -p | sha256sum | cut -d' ' -f1)" \
  '{schema: "rattle-evm.anvil-compare/1", result: "agree", k: $b[0].k, crate: $b[0].crate,
    runtime_bytes_sha256: $runtime_sha, cases: ($cases | tonumber), anvil: $anvil, hardfork: "cancun",
    method: "anvil_setCode of runtime.hex at a fixed address, then eth_call per case on loopback",
    invocation: "verification/anvil-compare.sh <artifact-dir> --out <new-dir>",
    columns: "value, calldata, model (RattleVerify.Evm.run), spec (Spec.spec k), anvil"}' >"$stage/summary.json"
# Claim the directory atomically, then publish summary.json last: it is the success marker.
mkdir "$out" 2>/dev/null || { echo "MISMATCH REPORT_EXISTS: $out already exists" >&2; exit 2; }
mv "$stage/results.tsv" "$out/"
mv "$stage/summary.json" "$out/"
echo "agree: $cases cases, model = reference = Anvil (k=$k)"
echo "results: $out"
