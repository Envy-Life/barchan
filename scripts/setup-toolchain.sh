#!/bin/bash
# Installs the pinned tools for RFC 0001 into .toolchain/ (git-ignored) and prints the environment to use.
#
#   scripts/setup-toolchain.sh            # tools only
#   scripts/setup-toolchain.sh --rattle   # also bootstrap the pinned Rattle compiler (hours; 32 GiB)
#
# Then: eval "$(scripts/setup-toolchain.sh --env)"
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
tc=$root/.toolchain
bin=$tc/bin

SOLC_VERSION=0.8.30
FOUNDRY_VERSION=1.5.1
BAZELISK_VERSION=1.25.0

env_lines() {
  echo "export PATH=$bin:\$PATH"
  echo "export RATTLE_EVM_SOLC=$bin/solc-$SOLC_VERSION"
  echo "export RATTLE_EVM_ANVIL=$bin/anvil"
  echo "export RATTLE_EVM_BAZEL=$bin/bazelisk"
}
if [ "${1-}" = --env ]; then env_lines; exit; fi

mkdir -p "$bin" "$tc/dl"
fetch() { [ -s "$2" ] || curl -sSfL -o "$2.part" "$1" && { [ ! -e "$2.part" ] || mv "$2.part" "$2"; }; }

fetch "https://github.com/ethereum/solidity/releases/download/v$SOLC_VERSION/solc-static-linux" "$bin/solc-$SOLC_VERSION"
fetch "https://github.com/bazelbuild/bazelisk/releases/download/v$BAZELISK_VERSION/bazelisk-linux-amd64" "$bin/bazelisk"
if [ ! -x "$bin/anvil" ]; then
  fetch "https://github.com/foundry-rs/foundry/releases/download/v$FOUNDRY_VERSION/foundry_v${FOUNDRY_VERSION}_linux_amd64.tar.gz" "$tc/dl/foundry.tgz"
  tar -xzf "$tc/dl/foundry.tgz" -C "$tc/dl" anvil
  mv "$tc/dl/anvil" "$bin/anvil"
fi
chmod +x "$bin"/*
"$bin/solc-$SOLC_VERSION" --version | grep -q "Version: $SOLC_VERSION+commit" || { echo "unexpected solc" >&2; exit 1; }
"$bin/anvil" --version | head -1 | grep -q "$FOUNDRY_VERSION-v$FOUNDRY_VERSION" || { echo "unexpected anvil" >&2; exit 1; }

# Rattle needs GNU coreutils 8.31 or later. Some distributions (Ubuntu 26.04) ship uutils as `ls`, `sort`
# and so on, with GNU's under a `gnu` prefix; put GNU's first for the bootstrap and for Bazel's actions.
gnubin=$tc/gnubin
mkdir -p "$gnubin"
if ls --version 2>/dev/null | grep -q 'GNU coreutils'; then
  gnupath=/usr/bin:/bin
else
  for f in /usr/bin/gnu*; do n=${f#/usr/bin/gnu}; [ -n "$n" ] && ln -sf "$f" "$gnubin/$n"; done
  "$gnubin/ls" --version | grep -q 'GNU coreutils' || { echo "GNU coreutils not found" >&2; exit 1; }
  gnupath=$gnubin:/usr/bin:/bin
fi
cat > "$root/rattle/user.bazelrc" <<RC
# Written by scripts/setup-toolchain.sh for this machine.
build --action_env=PATH=$gnupath
RC

if [ "${1-}" = --rattle ]; then
  rattle=$root/vendor/rattle/rattle
  if [ -x "$rattle/build/rattle" ]; then
    echo "Rattle is already built: $rattle/build/rattle"
  else
    (cd "$root/vendor/rattle/antt" && rustup target add x86_64-unknown-linux-musl)
    (cd "$rattle" && PATH=$gnubin:$PATH ./bootstrap.sh)
  fi
fi
env_lines
