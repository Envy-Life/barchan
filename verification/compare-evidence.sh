#!/bin/bash
# Compare regenerated evidence with the committed copy in verification/evidence/ (RFC 0019).
#
#   verification/compare-evidence.sh NEW_ROOT NAME...
#
# For each NAME, NEW_ROOT/NAME is a directory that anvil-compare.sh, opcodes.sh or replay.sh just wrote, and
# verification/evidence/NAME is the committed one. `results.tsv` must be identical. In `summary.json`, every
# field that both files have must be equal, except the provenance fields `revision`, `verification_clean`,
# `invocation` and `build_json_sha256`, which name the run rather than its result. `build.json` lists every
# input file's digest, so it changes when a crate's sources move even if the bytes do not; `creation_sha256`
# and `runtime_sha256` are still compared. A field only one file has is listed but not compared:
# older evidence predates `source`, `build_json_sha256`, `revision` and `verification_clean`.
#
# Exits 0 if every directory agrees, 2 with `MISMATCH EVIDENCE_DIFFERS: <name> <what>` on stderr and the
# difference on stdout otherwise, and 1 for a usage error or a missing tool. A difference means the model, the
# runtime, the node or the case list changed: investigate before replacing the committed files.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
die() { echo "compare-evidence: $*" >&2; exit 1; }
[ $# -ge 2 ] || die "usage: verification/compare-evidence.sh NEW_ROOT NAME..."
command -v jq > /dev/null || die "missing jq"
new_root=$1
shift
provenance='["revision", "verification_clean", "invocation", "build_json_sha256"]'
# shared FILE OTHER: FILE's summary fields that OTHER also has, without provenance, with sorted keys.
shared() {
  jq -S --slurpfile other "$2" --argjson skip "$provenance" \
    'with_entries(select(.key as $k | ($other[0] | has($k)) and ($skip | index($k) | not)))' "$1"
}
status=0
for name in "$@"; do
  agree=true
  old=$root/verification/evidence/$name
  new=$new_root/$name
  for dir in "$old" "$new"; do
    [ -f "$dir/results.tsv" ] && [ -f "$dir/summary.json" ] || die "$dir lacks results.tsv or summary.json"
  done
  if ! diff -u "$old/results.tsv" "$new/results.tsv"; then
    echo "MISMATCH EVIDENCE_DIFFERS: $name results.tsv" >&2
    agree=false
  fi
  if ! diff -u <(shared "$old/summary.json" "$new/summary.json") <(shared "$new/summary.json" "$old/summary.json"); then
    echo "MISMATCH EVIDENCE_DIFFERS: $name summary.json" >&2
    agree=false
  fi
  only=$(jq -rn --slurpfile a "$old/summary.json" --slurpfile b "$new/summary.json" \
    '(($a[0] | keys) - ($b[0] | keys) | map("committed only: " + .)) + (($b[0] | keys) - ($a[0] | keys) | map("new only: " + .)) | join(", ")')
  if $agree; then echo "ok $name${only:+ ($only)}"; else status=2; fi
done
exit "$status"
