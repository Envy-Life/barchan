#!/bin/bash
# RFC 0032: measure what the current programs cost with the compiler as it was before its gas optimizations.
#
#   eval "$(scripts/setup-toolchain.sh --env)"
#   scripts/gas-baseline.sh OUT
#
# OUT must not exist. The script checks HEAD out into OUT/source and makes that compiler lower code for the optimized
# profile as it does for the default one, which is what every compiler did before RFC 0032. solc still optimizes. It
# then builds token, token_alt and pool with it (which needs Rattle) and writes OUT/base.json with `barchan benchmark
# --profile optimized`. Compare a report of the unchanged compiler with it:
#   scripts/gas-deltas.py OUT/base.json NEW.json
# The default lowering has not changed, so the code is that of revision 26d7226, byte for byte. If a function that the
# script changes was renamed, it stops before it builds:
#   gas-baseline: no `pub fn generate(` in src/lang/yul.rs
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd -P)
cd "$root"
[ $# -eq 1 ] || { echo "usage: scripts/gas-baseline.sh OUT" >&2; exit 2; }
[ ! -e "$1" ] || { echo "gas-baseline: $1 exists" >&2; exit 2; }
mkdir -p "$1"
out=$(cd "$1" && pwd -P)

git worktree add --quiet --detach "$out/source" HEAD
trap 'git worktree remove --force "$out/source"' EXIT

# default_lowering FILE FUNCTION: let FUNCTION ignore the profile that it is given.
default_lowering() {
  grep -qF "$2" "$out/source/$1" || { echo "gas-baseline: no \`$2\` in $1" >&2; exit 1; }
  # The body starts after the first line that ends the signature.
  awk -v start="$2" '
    { print }
    index($0, start) { inside = 1 }
    inside && /\{$/ { print "    let profile = { let _ = profile; Profile::Default };"; inside = 0 }
  ' "$out/source/$1" > "$out/changed"
  mv "$out/changed" "$out/source/$1"
}
default_lowering src/codegen/mod.rs "pub fn contract("
default_lowering src/codegen/mod.rs "pub(crate) fn plan_contract("
default_lowering src/lang/yul.rs "pub fn generate("
(cd "$out/source" && cargo build --locked --target-dir "$out/target")

for crate in token token_alt pool; do
  "$out/target/debug/barchan" build "rattle/examples/$crate" --profile optimized --out "$out/artifacts"
done
"$out/target/debug/barchan" benchmark --profile optimized \
  --pool "$out/artifacts/pool" --token "$out/artifacts/token" --token-alt "$out/artifacts/token_alt" \
  --reference-pool tests/fixtures/pool/ReferencePool.sol \
  --reference-token tests/fixtures/token/ReferenceToken.sol \
  --access-harness tests/fixtures/benchmark/AccessHarness.sol \
  --out "$out/base.json" --markdown "$out/base.md"
