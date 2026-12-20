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
usage="usage: verification/compare-evidence.sh NEW_ROOT NAME..."
[ $# -ge 2 ] || { echo "$usage" >&2; exit 1; }
command -v jq > /dev/null || { echo "compare-evidence: missing jq" >&2; exit 1; }
new_root=$1
shift
provenance='["revision", "verification_clean", "invocation", "build_json_sha256"]'
status=0
for name in "$@"; do
  agree=true
  old=$root/verification/evidence/$name
  new=$new_root/$name
  for dir in "$old" "$new"; do
    [ -f "$dir/results.tsv" ] && [ -f "$dir/summary.json" ] ||
      { echo "compare-evidence: $dir lacks results.tsv or summary.json" >&2; exit 1; }
  done
  if ! diff -u "$old/results.tsv" "$new/results.tsv"; then
    echo "MISMATCH EVIDENCE_DIFFERS: $name results.tsv" >&2
    agree=false
  fi
  # The fields both summaries have, without provenance, and the fields only one has.
  shared=$(jq -n --slurpfile a "$old/summary.json" --slurpfile b "$new/summary.json" --argjson skip "$provenance" \
    '[$a[0], $b[0]] | (.[0] | keys) - ((.[0] | keys) - (.[1] | keys)) - $skip')
  if ! diff -u <(jq -S --argjson k "$shared" 'with_entries(select(.key | IN($k[])))' "$old/summary.json") \
    <(jq -S --argjson k "$shared" 'with_entries(select(.key | IN($k[])))' "$new/summary.json"); then
    echo "MISMATCH EVIDENCE_DIFFERS: $name summary.json" >&2
    agree=false
  fi
  only=$(jq -rn --slurpfile a "$old/summary.json" --slurpfile b "$new/summary.json" \
    '(($a[0] | keys) - ($b[0] | keys) | map("committed only: " + .)) + (($b[0] | keys) - ($a[0] | keys) | map("new only: " + .)) | join(", ")')
  if $agree; then echo "ok $name${only:+ ($only)}"; else status=2; fi
done
exit "$status"
