#!/usr/bin/env bash
# Compare the model's step rules for the RFC 0008 stage 3 opcodes with Anvil.
#
#   verification/opcodes.sh --out <new-results-dir>
#
# `rattle-verify opcodes` prints each conformance program of RattleVerify/Conformance.lean with the
# model's result. Each program is installed at the same fixed address on a private loopback Anvil
# node with `anvil_setCode`, then run by `eth_call` and by a mined transaction. The script compares
# the return or revert data and, for a successful program, every log of the receipt in order: its
# address, topics and data. Any other halt of the model must be an Anvil error and a failed receipt.
#
# Exit 0 writes `results.tsv` and `summary.json`. Any disagreement prints the rows and exits 2 without
# results. The model runs with Keccak.keccak256, so the KECCAK256 rows also check that implementation.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/.." && pwd)
die() { echo "error: $*" >&2; exit 1; }

usage="usage: opcodes.sh --out <dir>"
[[ $# -eq 2 && $1 == --out && -n $2 ]] || die "$usage"
out=$(realpath -m -- "$2")
[[ ! -e $out ]] || { echo "MISMATCH REPORT_EXISTS: $out already exists" >&2; exit 2; }

if [[ -x $repo/.toolchain/elan/bin/lake ]]; then
  export ELAN_HOME=$repo/.toolchain/elan PATH=$repo/.toolchain/elan/bin:$PATH
fi
for tool in lake anvil curl jq git; do
  command -v "$tool" >/dev/null || die "$tool is not installed"
done
anvil_version=$(anvil --version | head -1)
[[ $anvil_version == *1.5.1-v1.5.1* ]] || die "anvil is not 1.5.1: $anvil_version"
revision=$(git -C "$repo" rev-parse HEAD)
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
"$here/.lake/build/bin/rattle-verify" opcodes >"$work/cases.tsv"

# shellcheck source=verification/anvil-node.sh
source "$here/anvil-node.sh"
start_node "$work/anvil.log"

# The address Conformance.address names; the model's logs carry it.
address=0x00000000000000000000000000000000c0ffee00
from=0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
gas=0x1000000

printf 'name\tcode\tmodel\tanvil\n' >"$work/results.tsv"
while IFS=$'\t' read -r name code model; do
  rpc anvil_setCode "$(jq -cn --arg a "$address" --arg c "$code" '[$a,$c]')" >/dev/null || die "anvil_setCode failed"
  tx=$(jq -cn --arg f "$from" --arg t "$address" --arg g "$gas" '{from:$f,to:$t,data:"0x",gas:$g}')
  outcome=$(rpc eth_call "[$tx,\"latest\"]" | call_outcome) || die "eth_call failed for $name"
  hash=$(rpc eth_sendTransaction "[$tx]" | jq -r '.result // empty')
  [[ -n $hash ]] || die "the transaction for $name was not accepted"
  receipt=$(rpc eth_getTransactionReceipt "$(jq -cn --arg h "$hash" '[$h]')" | jq -c .result)
  status=$(jq -r .status <<<"$receipt")
  case $outcome in
    return*)
      [[ $status == 0x1 ]] || outcome="$outcome receipt-status=$status"
      outcome+=$(jq -r '[.logs[] | " log " + .address + ([.topics[] | " " + .] | join("")) + " data=" + .data] | join("")' \
        <<<"$receipt") ;;
    error*)
      # The model reports every halt other than a return or revert as `failed`.
      if [[ $status == 0x0 ]]; then outcome=failed; else outcome="$outcome receipt-status=$status"; fi ;;
    *) [[ $status == 0x0 ]] || outcome="$outcome receipt-status=$status" ;;
  esac
  printf '%s\t%s\t%s\t%s\n' "$name" "$code" "$model" "$outcome" >>"$work/results.tsv"
done <"$work/cases.tsv"

cases=$(($(wc -l <"$work/results.tsv") - 1))
[[ $cases -gt 0 ]] || die "rattle-verify printed no programs"
if ! awk -F'\t' 'NR > 1 && $3 != $4 { print; bad = 1 } END { exit bad }' "$work/results.tsv" >"$work/disagree.tsv"; then
  echo "MISMATCH ANVIL_DISAGREES: the model and Anvil differ on these programs:" >&2
  cat "$work/disagree.tsv" >&2
  exit 2
fi

mkdir -p "$(dirname "$out")"
stage=$out.tmp.$$
mkdir "$stage"
cp "$work/results.tsv" "$stage/"
jq -n --arg anvil "$anvil_version" --arg cases "$cases" --arg revision "$revision" --argjson model_clean "$model_clean" \
  '{schema: "rattle-evm.opcodes/1", result: "agree", cases: ($cases | tonumber), anvil: $anvil, hardfork: "cancun",
    revision: $revision, verification_clean: $model_clean,
    method: "anvil_setCode of each program at a fixed address, then eth_call and a mined transaction on loopback",
    invocation: "verification/opcodes.sh --out <new-dir>",
    columns: "name, code, model (RattleVerify.Evm.runTx with Keccak.keccak256), anvil (eth_call outcome and receipt logs)"}' \
  >"$stage/summary.json"
mkdir "$out" 2>/dev/null || { echo "MISMATCH REPORT_EXISTS: $out already exists" >&2; exit 2; }
mv "$stage/results.tsv" "$out/"
mv "$stage/summary.json" "$out/"
echo "agree: $cases programs, model = Anvil"
echo "results: $out"
