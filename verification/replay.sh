#!/usr/bin/env bash
# Replay a token deployment record through the model and the token specification (RFC 0008 stage 3).
#
#   verification/replay.sh <artifact-dir> --record <deployment.json> --out <new-results-dir>
#
# The record is what `rattle-evm test <crate> --record <file>` writes on Anvil. Its artifact digests
# must name this directory's build.json, creation code and runtime. The layout roots come from the
# manifest's plan: `supply`, `balances` and `allowances` with zero, one and two address keys.
#
# `rattle-verify replay` then runs every step through RattleVerify.Evm on the creation code and the
# runtime it installs, and through Spec.Token, and compares each with the record: status, output,
# ordered logs and every storage word the record lists afterwards. Exit 0 writes `results.tsv` and
# `summary.json`. A disagreement prints the rows and exits 2 with `MISMATCH REPLAY_DISAGREES`, and
# a record for other artifacts exits 2 with `MISMATCH DEPLOYMENT_MISMATCH`. Neither writes results.
set -euo pipefail

# shellcheck source=verification/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

usage="usage: replay.sh <artifact-dir> --record <deployment.json> --out <dir>"
[[ $# -eq 5 && $2 == --record && $4 == --out && -n $5 ]] || die "$usage"
artifacts=$(cd "$1" && pwd -P)
record=$(realpath -- "$3")
out=$(fresh_out "$5" "$artifacts")
for f in build.json creation.hex runtime.hex; do [[ -f $artifacts/$f ]] || die "no $f in $artifacts"; done

use_pinned_lean
require_tools jq sha256sum xxd git
set_provenance

build_sha=$(sha "$artifacts/build.json")
creation_sha=$(bytes_sha "$artifacts/creation.hex")
runtime_sha=$(bytes_sha "$artifacts/runtime.hex")

[[ $(jq -r .schema "$record") == rattle-evm.deployment/1 ]] || mismatch DEPLOYMENT_MISMATCH "$record is not a rattle-evm.deployment/1 record"
for pair in "build_json_sha256:$build_sha" "creation_sha256:$creation_sha" "runtime_sha256:$runtime_sha"; do
  key=${pair%%:*}
  recorded=$(jq -r --arg k "$key" '.artifacts[$k] // empty' "$record")
  [[ $recorded == "${pair#*:}" ]] || mismatch DEPLOYMENT_MISMATCH "the record's $key is ${recorded:-missing}, not ${pair#*:}"
done

[[ $(jq -r .schema "$artifacts/build.json") == rattle-evm.build/4 ]] || mismatch SCHEMA_UNKNOWN "replay needs a rattle-evm.build/4 plan"
root() {
  jq -er --arg n "$1" --argjson k "$2" \
    '[.wrapper.state[] | select(.name == $n and (.keys | length) == $k and all(.keys[]; . == "address"))] | if length == 1 then .[0].root else error end' \
    "$artifacts/build.json" 2>/dev/null || mismatch PLAN_MISMATCH "the plan has no single $1 field with $2 address keys"
}
supply=$(root supply 0)
balances=$(root balances 1)
allowances=$(root allowances 2)

work=$(mktemp -d)
stage=""
cleanup() { rm -rf "$work" ${stage:+"$stage"}; }
trap cleanup EXIT

cd "$here"
lake build rattle-verify >"$work/build.log" 2>&1 || { cat "$work/build.log" >&2; die "lake build failed"; }
printf 'line\ttext\tmodel\trecorded\tspec\tstorage\n' >"$work/results.tsv"
status=0
"$here/.lake/build/bin/rattle-verify" replay "$artifacts/creation.hex" "$record" "$supply" "$balances" "$allowances" \
  >>"$work/results.tsv" 2>"$work/replay.err" || status=$?
case $status in
  0) ;;
  2) awk -F'\t' 'NR > 1 && !($3 == $4 && $4 == $5 && $6 == "ok")' "$work/results.tsv" >&2
     cat "$work/replay.err" >&2; exit 2 ;;
  *) cat "$work/replay.err" >&2; die "rattle-verify replay failed" ;;
esac
steps=$(($(wc -l <"$work/results.tsv") - 1))

mkdir -p "$(dirname "$out")"
stage=$out.tmp.$$
mkdir "$stage"
cp "$work/results.tsv" "$stage/"
crate=$(jq -r '.contract.crate // empty' "$artifacts/build.json")
[[ -n $crate ]] || die "$artifacts/build.json names no contract.crate"
jq -n --arg crate "$crate" \
  --arg steps "$steps" --arg build_sha "$build_sha" --arg creation_sha "$creation_sha" --arg runtime_sha "$runtime_sha" \
  --argjson roots "[$supply,$balances,$allowances]" --arg revision "$revision" --argjson model_clean "$model_clean" \
  --slurpfile rec "$record" \
  '{schema: "rattle-evm.replay/2", result: "agree", crate: $crate, steps: ($steps | tonumber),
    roots: {supply: $roots[0], balances: $roots[1], allowances: $roots[2]},
    creation_sha256: $creation_sha, runtime_sha256: $runtime_sha, chain: $rec[0].chain,
    method: "every recorded step through RattleVerify.Evm (create, then runTx on the installed runtime) and Spec.Token, with Keccak.keccak256 as the hash",
    columns: "line, text, model, recorded (status output logs), spec, storage words listed after the step",
    provenance: {revision: $revision, verification_clean: $model_clean, build_json_sha256: $build_sha,
      invocation: "verification/replay.sh <artifact-dir> --record <deployment.json> --out <new-dir>"}}' \
  >"$stage/summary.json"
mkdir "$out" 2>/dev/null || { echo "MISMATCH REPORT_EXISTS: $out already exists" >&2; exit 2; }
mv "$stage/results.tsv" "$out/"
mv "$stage/summary.json" "$out/"
echo "agree: $steps steps, model = record = specification (roots $supply $balances $allowances)"
echo "results: $out"
