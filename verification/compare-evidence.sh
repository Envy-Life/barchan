#!/bin/bash
# Compare regenerated evidence with the committed copy in verification/evidence/ (RFC 0019).
#
#   verification/compare-evidence.sh NEW_ROOT [NAME...]
#
# For each NAME, NEW_ROOT/NAME is a directory that anvil-compare.sh, opcodes.sh or replay.sh just wrote, and
# verification/evidence/NAME is the committed one. Without a NAME, every committed directory that holds a
# `results.tsv` is compared. `results.tsv` must be identical, and so must `summary.json` apart from its
# `provenance` object, which names the run (revision, clean flag, invocation, input digests) rather than its
# result.
#
# Exits 0 if every directory agrees, 2 with `MISMATCH EVIDENCE_DIFFERS: <name> <what>` on stderr and the
# difference on stdout otherwise, and 1 for a usage error or a missing tool. A difference means the model, the
# runtime, the node or the case list changed: investigate before replacing the committed files.
set -euo pipefail
# shellcheck source=verification/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"
[ $# -ge 1 ] || die "usage: verification/compare-evidence.sh NEW_ROOT [NAME...]"
require_tools jq
new_root=$1
shift
names=("$@")
if ((${#names[@]} == 0)); then
  for dir in "$here"/evidence/*/; do
    [[ -f $dir/results.tsv ]] && names+=("$(basename "$dir")")
  done
fi
result() { jq -S 'del(.provenance)' "$1"; }
status=0
for name in "${names[@]}"; do
  old=$here/evidence/$name
  new=$new_root/$name
  for dir in "$old" "$new"; do
    [ -f "$dir/results.tsv" ] && [ -f "$dir/summary.json" ] || die "$dir lacks results.tsv or summary.json"
  done
  agree=true
  if ! diff -u "$old/results.tsv" "$new/results.tsv"; then
    echo "MISMATCH EVIDENCE_DIFFERS: $name results.tsv" >&2
    agree=false
  fi
  if ! diff -u <(result "$old/summary.json") <(result "$new/summary.json"); then
    echo "MISMATCH EVIDENCE_DIFFERS: $name summary.json" >&2
    agree=false
  fi
  if $agree; then echo "ok $name"; else status=2; fi
done
exit "$status"
