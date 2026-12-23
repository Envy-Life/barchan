#!/usr/bin/env bash
# Prove that a `.barchan` build does what its specification says (RFC 0033), or replay a saved proof of that:
#
#   verification/spec.sh <artifact-dir> --spec <SPEC> [--proof <dir> | --save <dir>] [--out <new-report-dir>]
#     [--jobs <n>] [--prepared-env <dir>]
#
# Without --proof it searches for a proof; --save keeps what it found. With --proof nothing is searched: the
# specification and the bytes are read again, and the kernel checks the saved certificates against them. Either way
# the Lean kernel accepts one theorem, `SpecProof.verified : Verified model creation runtime`, which is then replayed
# with leanchecker and audited for axioms.
#
# Exit 0 writes a report. Exit 2 prints one `MISMATCH <CODE>: ...` line per reason: SCHEMA_UNKNOWN, BUILD_INVALID,
# DIGEST_MISMATCH, CREATION_MISMATCH, SPEC_MISSING, SPEC_INVALID, SPEC_ABI, PROOF_MISSING, PROOF_UNSUPPORTED,
# PROOF_EXHAUSTED, PROOF_DIFFERS, PROOF_INVARIANT, PROOF_SPEC, PROOF_RUNTIME, PROOF_CREATION, PROOF_INVALID,
# PROOF_REJECTED, KERNEL_CHECK, AXIOM_FORBIDDEN or REPORT_EXISTS. Exit 1 is a usage or environment error.
set -euo pipefail

# shellcheck source=verification/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

usage="usage: verification/spec.sh <artifact-dir> --spec <SPEC> [--proof <dir> | --save <dir>] [--out <dir>] [--jobs <n>] [--prepared-env <dir>]"
spec="" proof="" save="" out="" jobs="" prepared_env="" artifacts=""
while (($#)); do
  case "$1" in
    --spec) spec=$(realpath -m -- "${2:?--spec needs a file}"); shift 2 ;;
    --proof) proof=$(realpath -- "${2:?--proof needs a directory}"); shift 2 ;;
    --save) save=$(fresh_out "${2:?--save needs a new directory}"); shift 2 ;;
    --out) out=${2:?--out needs a directory}; shift 2 ;;
    --jobs) jobs=${2:?--jobs needs a number}; shift 2 ;;
    --prepared-env) prepared_env=$(realpath -- "${2:?--prepared-env needs a directory}"); shift 2 ;;
    -*) die "unknown option $1; $usage" ;;
    *) [[ -z $artifacts ]] || die "$usage"; artifacts=$1; shift ;;
  esac
done
[[ -n $artifacts && -n $spec ]] || die "$usage"
[[ -z $proof || -z $save ]] || die "--proof and --save cannot be combined"
[[ -d $artifacts ]] || die "$artifacts is not a directory"
artifacts=$(cd "$artifacts" && pwd -P)
use_pinned_lean
require_tools jq sha256sum /usr/bin/time
[[ -z $save ]] || save=$(fresh_out "$save" "$artifacts")
[[ -n $out ]] || out=$here/reports/$(basename "$artifacts")-$(date -u +%Y%m%dT%H%M%SZ)-$RANDOM
out=$(fresh_out "$out" "$artifacts")
if [[ -z $jobs ]]; then
  # One part of a proof may take almost 4 GB.
  jobs=$(($(awk '/MemAvailable/ {print int($2 / 4000000)}' /proc/meminfo)))
  cores=$(($(nproc) / 2))
  ((jobs <= cores)) || jobs=$cores
  ((jobs <= 8)) || jobs=8
  ((jobs >= 1)) || jobs=1
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# What is checked is what is reported, whatever happens to the originals meanwhile.
[[ -f $spec ]] || mismatch SPEC_MISSING "$spec: no such file"
for d in "$artifacts" ${proof:+"$proof"}; do
  other=$(find "$d" -mindepth 1 ! -type f -print -quit)
  [[ -z $other ]] || mismatch BUILD_INVALID "$other is not a regular file"
done
cp -- "$spec" "$work/SPEC"
cp -rL -- "$artifacts" "$work/artifacts"
spec=$work/SPEC artifacts=$work/artifacts

[[ $(jq -r '.schema?' "$artifacts/build.json" 2>/dev/null) == barchan.build/6 ]] ||
  mismatch SCHEMA_UNKNOWN "the directory is not a program's build (barchan.build/6); build it again if an older version of Barchan made it"
jq -e '.outputs | type == "object" and has("runtime.hex") and has("creation.hex") and all(.[]; .sha256 | type == "string")' \
  "$artifacts/build.json" >/dev/null || mismatch BUILD_INVALID "build.json does not list its outputs with their digests"
jq -r '.outputs | to_entries[] | "\(.value.sha256)  \(.key)"' "$artifacts/build.json" >"$work/sums"
(cd "$artifacts" && sha256sum --check --strict --quiet "$work/sums") >"$work/sums.log" 2>&1 ||
  mismatch DIGEST_MISMATCH "$(head -1 "$work/sums.log")"

if [[ -z $prepared_env && -d $here/.lake && ! -w $here/.lake ]]; then
  prepared_env=$here/.lake/prepared-env # a read-only installation
elif [[ -z $prepared_env ]]; then
  prepared_env=$work/env
  "$here/check.sh" --prepare-env "$prepared_env"
fi
# A concurrent `check.sh --clean` waits for this.
exec 9<"$here/.lake/.check.lock"
if command -v flock >/dev/null 2>&1; then flock -s 9; fi
cd "$here"
require_prepared "$prepared_env"
lean_path=$(project_lean_path)
prover=$here/.lake/build/bin/barchan-prove

started=$(date +%s)
mode=replayed
if [[ -z $proof ]]; then
  mode=searched
  proof=${save:-$work/proof}
  "$prover" search "$spec" "$artifacts" "$proof" >"$work/search.log"
fi
searched=$(date +%s)
modules=$work/modules
"$prover" modules "$spec" "$artifacts" "$proof" "$modules" >"$work/binding.json"

export modules lean_path work
# Compiles one module, which makes the kernel check it, then replays it in a fresh kernel.
check_module() {
  local m=$1
  export LEAN_NUM_THREADS=1
  LEAN_PATH=$modules:$lean_path /usr/bin/time -q -a -o "$work/memory" -f %M \
    lean -R "$modules" -o "$modules/SpecProof/$m.olean" "$modules/SpecProof/$m.lean" >"$work/$m.log" 2>&1 || refused $? "$m" "$m.log"
  [[ ! -s $work/rejected && ! -s $work/broken ]] || return 0
  LEAN_PATH=$modules:$lean_path /usr/bin/time -q -a -o "$work/memory" -f %M \
    leanchecker "SpecProof.$m" >"$work/$m.replay" 2>&1 || refused $? "$m: leanchecker" "$m.replay"
}
# Lean exits with 1 when it refuses a module. A signal, or a library it cannot load, says nothing about the proof.
refused() { # STATUS WHAT LOG
  local to=rejected
  if (($1 != 1)) || grep -qE 'object file|unknown module prefix|failed to (read|load|open)|out of memory' "$work/$3"; then to=broken; fi
  echo "$2: exit $1: $(head -c 400 "$work/$3")" >>"$work/$to"
}
# After a rejection, xargs starts no more parts: that is what it does when a command exits with 255.
check_part() {
  check_module "$1"
  [[ ! -s $work/rejected && ! -s $work/broken ]] || exit 255
}
export -f check_module check_part refused
accepted() {
  if [[ -s $work/broken ]]; then
    cat "$work/broken" >&2
    die "Lean could not check the proof; this says nothing about it"
  fi
  if [[ -s $work/rejected ]]; then
    cat "$work/rejected" >&2
    mismatch PROOF_REJECTED "the kernel rejects a certificate for this specification and these bytes"
  fi
}
check_module Build
accepted
find "$modules/SpecProof" -name '*[0-9].lean' -printf '%f\n' | sed 's/\.lean$//' | sort |
  xargs -P "$jobs" -I{} bash -c 'check_part {}' 2>"$work/xargs.log" ||
  { accepted; cat "$work/xargs.log" >&2; die "could not check every part"; }
accepted
check_module Main
accepted
printf 'import SpecProof.Main\n#print axioms SpecProof.verified\n' >"$work/Axioms.lean"
LEAN_PATH=$modules:$lean_path lean "$work/Axioms.lean" >"$work/axioms.txt"
axioms=$(tr '\n' ' ' <"$work/axioms.txt" | sed -n 's/.*depends on axioms: \[\(.*\)\].*/\1/p')
[[ -n $axioms ]] || die "no axiom list for SpecProof.verified"
for a in ${axioms//,/ }; do
  case $a in
    propext | Classical.choice | Quot.sound) ;;
    *) mismatch AXIOM_FORBIDDEN "SpecProof.verified depends on $a" ;;
  esac
done
checked=$(date +%s)

set_provenance
jq -n --slurpfile b "$work/binding.json" --slurpfile build "$artifacts/build.json" --arg axioms "$axioms" --arg mode "$mode" \
  --arg lean "$lean_version" --arg revision "$revision" --argjson model_clean "$model_clean" --arg jobs "$jobs" \
  --arg environment "$environment" \
  --arg leanchecker "ok: every BarchanVerify module" \
  --argjson search $((searched - started)) --argjson check $((checked - searched)) \
  --argjson memory "$(sort -n "$work/memory" | tail -1)" --rawfile text "$spec" '
  $b[0] as $b | $build[0] as $build | {
    schema: "barchan.spec-report/1",
    result: "proved",
    theorem: $b.theorem,
    statement: "Verified model creation runtime (BarchanVerify/Prove/Model.lean)",
    specification: {name: $b.specification, sha256: $b.spec_sha256, invariants: $b.invariants, text: $text},
    profile: $b.evm,
    artifact: {creation_bytes_sha256: $b.creation_bytes_sha256, runtime_bytes_sha256: $b.runtime_bytes_sha256},
    covers: {creation: $b.creation, entries: $b.entries, storage: $b.storage},
    rattle_items: {
      note: "The theorem is about the bytes and does not use these proofs. They are claimed by build.json and not checked here.",
      coverage: $build.coverage},
    domain: [
      "creation with any argument bytes, caller and value",
      "every later transaction: any caller, value and calldata, including short calldata and unknown selectors, from any storage",
      "every finite history of such transactions after creation (Verified.history)"],
    assumptions: [
      "KECCAK256 gives distinct slots to the entries that a transaction can name, and none of those slots is a field or the entry of any other address in a summed mapping (Separate, SeparateSum)",
      "calldata, and creation code with its arguments, are shorter than 2^256 bytes; the limits that a network sets on creation code (49152 bytes) and on installed code (24576) are not modelled, and code over them cannot be deployed",
      "enough gas: the theorem gives a number of steps that always suffices, and does not model gas"],
    trusted: [
      "the specification text says what its author means",
      "the parser of specifications, the step that writes its result and the bytes into the theorem (ProveMain, Prove/Dag), and the storage layout and entry points in build.json; its profile is only its label, since the theorem is about the bytes",
      "BarchanVerify.Evm as a description of Cancun for these opcodes",
      "the Lean kernel, and sha256sum for file integrity"],
    kernel_check: {axioms: ($axioms | split(", ")), leanchecker: "ok: every SpecProof module; \($leanchecker)", environment_sha256: $environment},
    provenance: {lean: $lean, revision: $revision, model_clean: $model_clean},
    cost: {proof: $mode, parts: $b.parts, jobs: ($jobs | tonumber), search_seconds: $search, check_seconds: $check, peak_process_kilobytes: $memory}
  }' >"$work/report.json"
mkdir -p "$(dirname "$out")"
mkdir "$out" 2>/dev/null || mismatch REPORT_EXISTS "$out already exists"
cp "$work/report.json" "$out/report.json"
echo "proved: $(jq -r .specification "$work/binding.json") ($(jq -r .parts "$work/binding.json") parts, $mode in $((searched - started)) s, checked in $((checked - searched)) s)"
echo "report: $out/report.json"
