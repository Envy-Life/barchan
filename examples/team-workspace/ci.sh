#!/bin/sh
# What CI runs, and what a developer can run before pushing. Needs `barchan` on PATH, and nothing that Git doesn't have.
#
# Usage: ./ci.sh [EVIDENCE_DIR]
#
# The exit status is that of the first command to fail: 12 if a library or a tool isn't the one in barchan.lock, 5 for
# a proof, 8 for a test or a claim. EVIDENCE_DIR must not exist; the evidence for `beacon` is left there.
# By default it is in a new temporary directory.
set -eu
cd "$(dirname "$0")"
evidence=${1:-$(mktemp -d)/evidence}

barchan workspace lock --check
barchan workspace test
barchan evidence apps/beacon --out "$evidence"
barchan verify apps/beacon --evidence "$evidence" --require-lean-proof
