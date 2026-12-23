#!/bin/bash
# Runs the ignored tests, which need the pinned tools, several test binaries at a time.
#
#   eval "$(scripts/setup-toolchain.sh --env)"
#   scripts/ignored-tests.sh [TEST ARGUMENT]...
#   scripts/ignored-tests.sh --skip full_toolchain::   # without Rattle and Lean
#
# It runs what `cargo test --locked -- --ignored [TEST ARGUMENT]...` does, but for examples in documentation. Cargo starts one binary after the other, and
# most of them wait for a few long tests, so running them together takes a fraction of the time on a large machine.
# There is one binary at a time for each four cores, with four tests each. Most of the memory is Anvil's: about 22 GiB
# at the peak on 28 cores, 18 on 12 and 10 on 4. The output of a binary is printed whole when
# it ends, so results do not mix. The script fails if any binary does, and says which:
#   ignored-tests: failed: lang_yul-1a2b3c4d5e6f7a8b
# Fix the test that the binary's output above names as FAILED.
set -euo pipefail
cd "$(dirname "$0")/.."

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cargo test --locked --no-run --message-format=json-render-diagnostics |
  jq -r 'select(.reason == "compiler-artifact" and .profile.test) | .executable // empty' > "$work/binaries"
[ -s "$work/binaries" ] || { echo "ignored-tests: cargo built no test binary" >&2; exit 1; }

jobs=$(($(nproc) / 4))
[ "$jobs" -ge 1 ] || jobs=1
export work
# shellcheck disable=SC2016 # the inner shell expands them
xargs -d '\n' -P "$jobs" -I{} bash -c '
  binary=$1 name=$(basename "$1") status=0
  shift
  "$binary" --ignored --test-threads 4 "$@" > "$work/$name.log" 2>&1 || status=$?
  if [ "$status" -ne 0 ]; then echo "$name" >> "$work/failed"; fi
  # One writer at a time.
  { flock 9; echo "     Running $name"; cat "$work/$name.log"; } 9> "$work/lock"
' _ {} "$@" < "$work/binaries"
if [ -e "$work/failed" ]; then
  echo "ignored-tests: failed: $(sort "$work/failed" | paste -sd' ')" >&2
  exit 1
fi
