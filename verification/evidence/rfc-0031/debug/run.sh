#!/bin/bash
# Reproduces the traces beside this script into OUT, a new directory: both solc profiles, and the controls.
#
# Usage: verification/evidence/rfc-0031/debug/run.sh OUT
#
# It needs `cargo build --locked` and the pinned solc and Forge: eval "$(scripts/setup-toolchain.sh --env)"
set -euo pipefail

[ $# -eq 1 ] || { echo "usage: $0 OUT" >&2; exit 2; }
root=$(cd "$(dirname "$0")/../../../.." && pwd)
barchan=$root/target/debug/barchan
for tool in "$barchan" "${BARCHAN_SOLC:?}" "${BARCHAN_FORGE:?}"; do
  [ -x "$tool" ] || { echo "$0: $tool is not executable" >&2; exit 1; }
done
[ ! -e "$1" ] || { echo "$0: $1 exists" >&2; exit 1; }
mkdir -p "$1"
out=$(cd "$1" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -R "$root/examples/foundry-nested-debug/." "$work"
rm -rf "$work"/*/out "$work"/*/.barchan "$work/out" "$work/cache"
cd "$work"

# record NAME WANTED_EXIT ARGS...: the output of `barchan debug`, without this run's directory or colors.
record() {
  local name=$1 wanted=$2 got=0
  shift 2
  "$barchan" debug "$@" > "$out/$name" 2>&1 || got=$?
  sed -i "s#$work#WORK#g" "$out/$name"
  [ "$got" = "$wanted" ] || { echo "$0: $name exited with $got, wanted $wanted" >&2; exit 1; }
  printf '%s\t%s\n' "$name" "$got" >> "$out/exits.tsv"
}

build() { "$barchan" build "$1" --profile "$2" --out "$1/$2" > /dev/null; }

for profile in default optimized; do
  build vault "$profile"
  build router "$profile"
  for test in throughBarchan throughSolidity caught; do
    # The test fails on purpose.
    VAULT_ARTIFACT=$work/vault/$profile/vault ROUTER_ARTIFACT=$work/router/$profile/router \
      "$BARCHAN_FORGE" test --offline --use "$BARCHAN_SOLC" --match-test "test_$test" --debug --dump "$test.json" \
      > forge.txt 2>&1 || true
    grep -q "1 failed" forge.txt || { cat forge.txt >&2; exit 1; }
    both=(--forge-dump "$test.json" --artifact "vault/$profile/vault" --artifact "router/$profile/router")
    record "$profile-$test.txt" 0 "${both[@]}"
  done
  both=(--forge-dump throughBarchan.json --artifact "vault/$profile/vault" --artifact "router/$profile/router")
  record "$profile-throughBarchan.json" 0 "${both[@]}" --format json

  # The expression moves two lines down. The old build is refused, and a new one shows the new place.
  cp vault/fees.barchan original
  sed -i 's/^        return amount - fee;/        \/\/ Moved.\n\n&/' vault/fees.barchan
  record "$profile-control-moved-not-rebuilt.txt" 11 "${both[@]}"
  build vault "$profile"
  record "$profile-control-moved-and-rebuilt.txt" 0 "${both[@]}"

  # Another build of a contract with the same name and entry points, which is not what ran.
  sed 's/amount - fee;/amount - fee * 2;/' original > vault/fees.barchan
  build vault "$profile"
  record "$profile-control-other-build.txt" 11 "${both[@]}"
  mv original vault/fees.barchan
done
echo "wrote $out"
