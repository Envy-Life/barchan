#!/bin/bash
# Compiles every .barchan file of BASE in both profiles, here and there, and fails if any Yul or error differs.
# Files that only this checkout has are left out.
#
#   verification/evidence/rfc-0031/editor/compare-yul.sh BASE_CHECKOUT
#
# A difference is printed as the two lines of the file, and means that the change altered the compiler's output.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
base=$(cd "${1:?usage: compare-yul.sh BASE_CHECKOUT}" && pwd)
head=$(cd "$here/../../../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"; rm -f "$base/tests/yul_digests.rs" "$head/tests/yul_digests.rs"' EXIT
for side in base head; do
  root=${!side}
  cp "$here/yul_digests.rs" "$root/tests/"
  (cd "$root" && DIGESTS="$work/$side" cargo test --quiet --locked --test yul_digests >&2)
done
awk 'NR == FNR { base[$1]; next } $1 in base' "$work/base" "$work/head" > "$work/shared"
diff "$work/base" "$work/shared"
echo "identical: $(wc -l < "$work/shared") outputs of $(cut -d' ' -f1 "$work/shared" | sort -u | wc -l) files, $(grep -c ' error ' "$work/shared") of them with the same error"
