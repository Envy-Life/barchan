#!/usr/bin/env bash
# Bind an RFC 0001 artifact directory to a kernel-checked runtime theorem (RFC 0005).
#
#   verification/check.sh <artifact-dir> [--out <new-report-dir>] [--clean]
#
# Exit 0 writes a report. Exit 2 is a named mismatch (`MISMATCH <CODE>: ...` on stderr) and
# exit 1 an environment error; neither leaves a new report. Never runs Bazel and never writes
# inside the artifact directory. `--clean` rebuilds the proof project from scratch.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/.." && pwd)

die() { echo "error: $*" >&2; exit 1; }
mismatch() { echo "MISMATCH $1: $2" >&2; exit 2; }

artifacts=""
out=""
clean=0
while (($#)); do
  case "$1" in
    --out) out=${2:?--out needs a directory}; shift 2 ;;
    --clean) clean=1; shift ;;
    -*) die "unknown option $1" ;;
    *) [[ -z $artifacts ]] || die "one artifact directory only"; artifacts=$1; shift ;;
  esac
done
[[ -n $artifacts ]] || die "usage: verification/check.sh <artifact-dir> [--out <dir>] [--clean]"
[[ -d $artifacts ]] || die "$artifacts is not a directory"
artifacts=$(cd "$artifacts" && pwd -P)

# Lean comes from the checkout's elan, then from `scripts/setup-toolchain.sh --lean` (see README), then from PATH.
if [[ -x $repo/.toolchain/elan/bin/lake ]]; then
  export ELAN_HOME=$repo/.toolchain/elan PATH=$repo/.toolchain/elan/bin:$PATH
elif [[ -x $repo/.toolchain/lean/bin/lake ]]; then
  export PATH=$repo/.toolchain/lean/bin:$PATH
fi
for tool in lake sha256sum jq xxd git realpath; do
  command -v "$tool" >/dev/null || die "$tool is not installed"
done

# --- Report location: fresh, and never inside the build. ---------------------------------------
if [[ -z $out ]]; then
  out=$here/reports/$(basename "$artifacts")-$(date -u +%Y%m%dT%H%M%SZ)-$RANDOM
fi
out=$(realpath -m -- "$out")   # resolves symlinks and `..` without creating anything
case "$out/" in "$artifacts"/*) die "the report must not be written inside $artifacts" ;; esac
[[ ! -e $out ]] || mismatch REPORT_EXISTS "$out already exists"
mkdir -p "$(dirname "$out")"

work=$(mktemp -d)
stage=""
trap 'rm -rf "$work" ${stage:+"$stage"}' EXIT

# --- Proof project: build, audit axioms, replay in the kernel. ----------------------------------
cd "$here"
if ((clean)); then rm -rf .lake; fi
lake build >"$work/build.log" 2>&1 || { cat "$work/build.log" >&2; mismatch KERNEL_CHECK "lake build failed"; }
# Constructs that add axioms, run unchecked code or skip the kernel. grep exits 1 for no match.
scan=0
grep -rnE '\bsorry\b|native_decide|bv_decide|^\s*axiom\b|implemented_by|@\[extern|\bunsafe\b|skipKernelTC|debug\.|run_cmd|run_elab|run_meta|addDecl|#eval' \
  RattleVerify RattleVerify.lean >"$work/forbidden.txt" || scan=$?
case $scan in
  0) cat "$work/forbidden.txt" >&2; mismatch AXIOM_FORBIDDEN "the proof sources use a forbidden construct" ;;
  1) ;;
  *) die "could not scan the proof sources" ;;
esac
lake env lean Audit.lean >"$work/axioms.txt" 2>&1 || {
  cat "$work/axioms.txt" >&2; mismatch AXIOM_FORBIDDEN "a final theorem depends on a non-standard axiom"; }
# Replays every declaration of every RattleVerify module in the kernel, not only the final file.
lake env leanchecker RattleVerify >"$work/leanchecker.log" 2>&1 || {
  cat "$work/leanchecker.log" >&2; mismatch KERNEL_CHECK "leanchecker rejected the proof environment"; }

# --- Bind the artifacts. Digests are integrity checks; the binder compares the whole runtime. ---
while IFS= read -r -d '' entry; do
  [[ -f $entry && ! -L $entry ]] || mismatch DIGEST_MISMATCH "$(basename "$entry") is not a regular file"
done < <(find "$artifacts" -mindepth 1 -maxdepth 1 -print0)
(cd "$artifacts" && find . -mindepth 1 -maxdepth 1 -type f -printf '%f\0' | sort -z | xargs -0 sha256sum --) \
  >"$work/sha256sums"
.lake/build/bin/rattle-verify bind "$artifacts" "$work/sha256sums" >"$work/binding.json"

theorem=$(jq -r .theorem "$work/binding.json")
grep -q "^AXIOMS $theorem " "$work/axioms.txt" || die "no axiom audit line for $theorem"
axioms=$(grep "^AXIOMS $theorem " "$work/axioms.txt" | sed -E 's/^AXIOMS [^ ]+ //')
runtime_sha=$(sed 's/^0x//' "$artifacts/runtime.hex" | tr -d '\n' | xxd -r -p | sha256sum | cut -d' ' -f1)

revision=$(git -C "$here" log -1 --format=%H -- . 2>/dev/null || echo unknown)
[[ -z $(git -C "$here" status --porcelain -- . 2>/dev/null) ]] || revision="$revision+dirty"

# --- Report: staged, then renamed into place only after every check passed. ---------------------
stage=$out.tmp.$$
mkdir "$stage"
jq -n \
  --slurpfile b "$work/binding.json" \
  --arg toolchain "$(cat lean-toolchain)" \
  --arg lean "$(lean --version)" \
  --arg revision "$revision" \
  --arg axioms "$axioms" \
  --arg runtime_sha "$runtime_sha" \
  --arg dir "$artifacts" \
  --rawfile sums "$work/sha256sums" \
  '{
    schema: "rattle-evm.runtime-proof/1",
    result: "proved",
    theorem: $b[0].theorem,
    mir_link: "RattleVerify.Proof.mir_agrees",
    k: $b[0].k,
    kernel_check: { lake_build: "ok", leanchecker: "ok: every RattleVerify module", axioms: ($axioms | ltrimstr("[") | rtrimstr("]") | split(", ")) },
    toolchain: $toolchain,
    lean: $lean,
    model_revision: $revision,
    artifact: {
      dir: $dir, crate: $b[0].crate, target: $b[0].target, compiler: $b[0].compiler,
      files: ($sums | split("\n") | map(select(length > 0) | {(.[66:]): .[0:64]}) | add),
      runtime_bytes_sha256: $runtime_sha
    },
    source_proof: $b[0].source_proof,
    scope: "These exact runtime bytes on the RattleVerify.Evm Cancun-subset model: for any call value and any calldata shorter than 2^256 bytes, execution from pc 0 with an empty stack and zeroed memory halts within 64 instructions with exactly Spec.spec k. Excludes gas, creation code, deployment, the compiler in general, checked-to-exported MIR correspondence, and agreement between the model and every EVM implementation.",
    trusted: [
      "RattleVerify.Binder.parseMir: unproved mapping of mir.txt text to a Mir.Op term",
      "RattleVerify.Binder.literalFor and theoremFor: the table tying the MIR constant to a runtime theorem",
      "compiled execution of the binder (byte and field comparisons)",
      "sha256sum for integrity digests",
      "the RattleVerify.Evm model as a description of Cancun for these opcodes"
    ]
  }' >"$stage/report.json"
cp "$work/axioms.txt" "$stage/axioms.txt"
# Claim the directory atomically, then publish report.json last: it is the success marker.
mkdir "$out" 2>/dev/null || mismatch REPORT_EXISTS "$out already exists"
mv "$stage/axioms.txt" "$out/"
mv "$stage/report.json" "$out/"
echo "proved: $theorem (k=$(jq -r .k "$work/binding.json"); source proof claimed $(jq -r .source_proof.status "$work/binding.json") by build.json, not re-checked)"
echo "report: $out/report.json"
