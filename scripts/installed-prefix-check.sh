#!/bin/bash
# Checks an installed prefix the way someone without a checkout or a cache would use it.
#
# Usage: scripts/installed-prefix-check.sh
#
# Installs a standalone prefix from this checkout, then, with an empty HOME and only that prefix on PATH,
# creates a project, builds it, packages its evidence and verifies it with the Lean proof required. Then it builds
# and verifies a program (RFC 0033), whose proof needs other parts of the installation. Every other
# check runs against warm Bazel state in the checkout, so only this one notices a file the installation left out.
# Run `scripts/setup-toolchain.sh --rattle --lean` first. Needs network access for Bazel's external
# repositories, about 10 GB of temporary disk and 5 to 10 minutes.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd -P)
case ${1:-} in
  '') ;;
  -h | --help) sed -n '2,/^[^#]/s/^# \{0,1\}//p' "$0"; exit 0 ;;
  *) echo "installed-prefix-check: unexpected argument '$1'" >&2; exit 2 ;;
esac

work=$(mktemp -d "${TMPDIR:-/tmp}/barchan-prefix-XXXXXX")
prefix=$work/prefix
project=$work/project/my-counter

# in_prefix CMD...: runs CMD with nothing but the prefix, the system tools and an empty HOME.
in_prefix() {
  # shellcheck disable=SC2016 # expanded by the inner shell
  env -i HOME="$work/home" TMPDIR="$work" PATH=/usr/bin:/bin bash -c 'source "$1/env.sh"; shift; "$@"' _ "$prefix" "$@"
}

cleanup() {
  # Bazel servers started below hold files in HOME, and Bazel leaves its output directories read-only.
  pkill -f -- "^bazel.*$work/" 2> /dev/null || true
  for _ in $(seq 50); do
    pgrep -f -- "^bazel.*$work/" > /dev/null || break
    sleep 0.2
  done
  chmod -R u+w "$work" 2> /dev/null || true
  rm -rf "$work" || echo "warning: could not remove $work" >&2
}
trap cleanup EXIT

# step NAME CMD...: prints PASS or FAIL with the elapsed time, and stops at the first failure.
step() {
  local name=$1 start=$SECONDS
  shift
  if "$@" > "$work/$name.log" 2>&1; then
    echo "PASS $name ($((SECONDS - start)) s)"
  else
    echo "FAIL $name"
    tail -40 "$work/$name.log"
    exit 1
  fi
}

mkdir -p "$work/home" "$work/project"
step install "$root/scripts/setup-toolchain.sh" --rattle --lean --install "$prefix"
step init in_prefix barchan init "$project"
step build in_prefix barchan build "$project"
step evidence in_prefix barchan evidence "$project" --out "$work/evidence"
step verify in_prefix barchan verify "$project" --evidence "$work/evidence" --require-lean-proof
grep -q '^verify: PASS' "$work/verify.log" || { echo "FAIL verdict"; exit 1; }
echo "PASS verdict"

# A program proves through verification/spec.sh and barchan-prove. This one has no Rattle items, so it needs no Bazel.
program=$work/project/postage
cp -r "$root/rattle/examples/postage" "$program"
step program-build in_prefix barchan build "$program" --out "$work/program"
step program-verify in_prefix barchan verify "$program" --evidence "$work/program/postage" --require-lean-proof
grep -q '^verify: PASS' "$work/program-verify.log" || { echo "FAIL program-verdict"; exit 1; }
echo "PASS program-verdict"
