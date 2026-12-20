#!/bin/bash
# Installs the pinned tools into .toolchain/ (git-ignored), writes rattle/setup.bazelrc for this machine and
# prints the environment to use.
#
#   scripts/setup-toolchain.sh             # solc, Bazel and Anvil
#   scripts/setup-toolchain.sh --rattle    # also bootstrap the pinned Rattle compiler (32 GiB; 84 min on
#                                          # 28 cores, 4 to 6 hours on 12), or reuse a cached one
#   scripts/setup-toolchain.sh --lean      # also the Lean release pinned in verification/lean-toolchain
#   scripts/setup-toolchain.sh --solc-only # only solc; combine with --lean for the runtime proofs
#   scripts/setup-toolchain.sh --env       # only print the environment
#
# Then: eval "$(scripts/setup-toolchain.sh --env)"
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
tc=$root/.toolchain
bin=$tc/bin

# Pinned releases for x86-64 Linux. The solc and Bazel digests match the ones their projects publish. Foundry
# publishes attestations instead, so its digest is that of the first verified download.
SOLC_VERSION=0.8.30
SOLC_SHA256=f3e987dc6ecebd4bd350c48edcbc320b46cf9e3109bd3fc3d88f1acaf4c428f7
BAZEL_VERSION=$(cat "$root/rattle/.bazelversion")
BAZEL_SHA256=7f775b54bbec487efaf0f49ccda1d2ed02cd34f582edfdd6aeeec76e39ef585c
FOUNDRY_VERSION=1.5.1
FOUNDRY_SHA256=73640b01bd9ed29fdb4965085099371f8cf0dbbec3e2086cf54564efc4dcfe88
# Lean publishes this digest with its GitHub release. Keep the version in step with verification/lean-toolchain.
LEAN_VERSION=4.33.1
LEAN_SHA256=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
# Keep in step with RATTLE_REVISION in src/lib.rs and the vendor/rattle gitlink.
RATTLE_REVISION=3237c1496bb7566637d2bacf51c67d8c984d4e56

# The GNU coreutils programs that Rattle's build calls by their plain names.
COREUTILS="[ b2sum base32 base64 basename basenc cat chgrp chmod chown cksum comm cp csplit cut date dd df dir
dircolors dirname du echo env expand expr factor false fmt fold head id install join link ln ls md5sum mkdir
mkfifo mknod mktemp mv nice nl nohup nproc numfmt od paste pathchk pr printenv printf ptx pwd readlink realpath
rm rmdir seq sha1sum sha224sum sha256sum sha384sum sha512sum shred shuf sleep sort split stat stdbuf sum sync
tac tail tee test timeout touch tr true truncate tsort uname unexpand uniq unlink vdir wc whoami yes"

usage() { sed -n '2,12s/^# \{0,1\}//p' "$0"; }

env_only=false
with_rattle=false
with_lean=false
solc_only=false
for arg in "$@"; do
  case $arg in
    --env) env_only=true ;;
    --rattle) with_rattle=true ;;
    --lean) with_lean=true ;;
    --solc-only) solc_only=true ;;
    -h | --help) usage; exit 0 ;;
    *) echo "unknown option $arg" >&2; usage >&2; exit 2 ;;
  esac
done
if $solc_only && $with_rattle; then echo "--rattle needs Bazel, which --solc-only skips" >&2; exit 2; fi

lean=$tc/lean
env_lines() {
  # shellcheck disable=SC2016 # $PATH expands where the output is evaluated.
  printf 'export PATH=%q:"$PATH"\n' "$bin"
  printf 'export RATTLE_EVM_SOLC=%q\n' "$bin/solc-$SOLC_VERSION"
  printf 'export RATTLE_EVM_BAZEL=%q\n' "$bin/bazel"
  printf 'export RATTLE_EVM_ANVIL=%q\n' "$bin/anvil"
}
if $env_only; then env_lines; exit 0; fi

die() { echo "setup-toolchain: $*" >&2; exit 1; }
[ "$(uname -sm)" = "Linux x86_64" ] || die "rattle-evm needs x86-64 Linux, which Rattle targets; this is $(uname -sm)"
for tool in curl tar sha256sum git; do
  command -v "$tool" > /dev/null || die "missing $tool"
done

# fetch URL FILE SHA256: downloads once and checks the digest every time. A download takes the final name only
# after it matches, so an interrupted or tampered download is never reused.
fetch() {
  local url=$1 file=$2 sha=$3 part
  if [ ! -s "$file" ]; then
    part=$(mktemp "$file.XXXXXX.part")
    curl -fsSL --retry 3 -o "$part" "$url" || { rm -f "$part"; die "could not download $url"; }
    echo "$sha  $part" | sha256sum --check --quiet - || { rm -f "$part"; die "$url does not match its pinned digest"; }
    mv "$part" "$file"
  fi
  echo "$sha  $file" | sha256sum --check --quiet - || die "$file does not match its pinned digest; delete it and run again"
}

mkdir -p "$bin" "$tc/dl"
fetch "https://github.com/ethereum/solidity/releases/download/v$SOLC_VERSION/solc-static-linux" "$bin/solc-$SOLC_VERSION" "$SOLC_SHA256"
chmod +x "$bin/solc-$SOLC_VERSION"
"$bin/solc-$SOLC_VERSION" --version | grep -q "Version: $SOLC_VERSION+commit" || die "unexpected solc"

# Lean, without elan. The release archive is checked against its pinned digest on every run, like the others,
# and unpacked into .toolchain/lean when that holds a different version. Only the archive is verified: an
# unpacked tree with the right `lean --version` is reused as it is, so delete .toolchain/lean to unpack again.
# CI caches only the archive and always unpacks it fresh. The verification scripts find it there.
# It stays off the PATH that --env prints: the release ships clang and ld.lld, and Bazel's C++ toolchain
# detection would pick those up.
if $with_lean; then
  [ "$(cat "$root/verification/lean-toolchain")" = "leanprover/lean4:v$LEAN_VERSION" ] ||
    die "verification/lean-toolchain does not name Lean $LEAN_VERSION"
  archive=$tc/dl/lean-$LEAN_VERSION-linux.tar.zst
  fetch "https://github.com/leanprover/lean4/releases/download/v$LEAN_VERSION/lean-$LEAN_VERSION-linux.tar.zst" "$archive" "$LEAN_SHA256"
  if ! "$lean/bin/lean" --version 2> /dev/null | grep -q "version $LEAN_VERSION,"; then
    command -v zstd > /dev/null || die "missing zstd, which unpacks the Lean release"
    rm -rf "$lean" "$tc/dl/lean-$LEAN_VERSION-linux"
    tar --zstd -xf "$archive" -C "$tc/dl"
    mv "$tc/dl/lean-$LEAN_VERSION-linux" "$lean"
  fi
  "$lean/bin/lean" --version | grep -q "version $LEAN_VERSION," || die "unexpected lean"
fi
if $solc_only; then env_lines; exit 0; fi

fetch "https://github.com/bazelbuild/bazel/releases/download/$BAZEL_VERSION/bazel-$BAZEL_VERSION-linux-x86_64" "$bin/bazel" "$BAZEL_SHA256"
foundry=$tc/dl/foundry-$FOUNDRY_VERSION.tgz
fetch "https://github.com/foundry-rs/foundry/releases/download/v$FOUNDRY_VERSION/foundry_v${FOUNDRY_VERSION}_linux_amd64.tar.gz" "$foundry" "$FOUNDRY_SHA256"
tar -xzf "$foundry" -C "$tc/dl" anvil
mv "$tc/dl/anvil" "$bin/anvil"
chmod +x "$bin/bazel" "$bin/anvil"
"$bin/anvil" --version | head -1 | grep -q "$FOUNDRY_VERSION-v$FOUNDRY_VERSION" || die "unexpected anvil"
[ "$("$bin/bazel" --version)" = "bazel $BAZEL_VERSION" ] || die "unexpected bazel"

# Rattle needs GNU coreutils 8.31 or later. Some distributions (Ubuntu 26.04) ship uutils as `ls`, `sort`
# and so on, with GNU's under a `gnu` prefix; put GNU's first for the bootstrap and for Bazel's actions.
gnubin=$tc/gnubin
# shellcheck disable=SC2010 # This asks which `ls` is installed, not what a directory holds.
if ls --version 2> /dev/null | grep -q 'GNU coreutils'; then
  gnupath=/usr/bin:/bin
else
  rm -rf "$gnubin"
  mkdir -p "$gnubin"
  for name in $COREUTILS; do
    if [ -x "/usr/bin/gnu$name" ]; then ln -s "/usr/bin/gnu$name" "$gnubin/$name"; fi
  done
  "$gnubin/ls" --version 2> /dev/null | grep -q 'GNU coreutils' || die "GNU coreutils not found"
  gnupath=$gnubin:/usr/bin:/bin
fi
settings="# Written by scripts/setup-toolchain.sh for this machine. Put your own settings in user.bazelrc.
build --action_env=PATH=$gnupath"
if [ "$(cat "$root/rattle/setup.bazelrc" 2> /dev/null)" != "$settings" ]; then
  printf '%s\n' "$settings" > "$root/rattle/setup.bazelrc"
fi
# Earlier versions of this script wrote the same settings to user.bazelrc.
if head -1 "$root/rattle/user.bazelrc" 2> /dev/null | grep -q '^# Written by scripts/setup-toolchain.sh'; then
  rm "$root/rattle/user.bazelrc"
fi

if $with_rattle; then
  rattle=$root/vendor/rattle/rattle
  [ -f "$rattle/MODULE.bazel" ] || die "vendor/rattle is not checked out; run git submodule update --init"
  revision=$(git -C "$root/vendor/rattle" rev-parse HEAD)
  [ "$revision" = "$RATTLE_REVISION" ] || die "vendor/rattle is at $revision, not the pinned $RATTLE_REVISION"
  # The bootstrap writes vendor/rattle/rattle/build/, which a fresh clone or `git clean` loses; keep a copy of
  # the compiler per revision so that another checkout can reuse it. The cache is trusted on first build: it
  # records the compiler's digest when it stores it and checks that digest when it reuses it, which detects a
  # damaged copy but not one replaced along with its digest. `rattle-evm build` separately requires the
  # compiler's source hash to equal rattle/COMPILER_HASH.
  cache=${XDG_CACHE_HOME:-$HOME/.cache}/rattle-evm/rattle-$RATTLE_REVISION
  stamp=$rattle/build/rattle-evm-revision
  if [ -x "$rattle/build/rattle" ] && [ "$(cat "$stamp" 2> /dev/null)" = "$RATTLE_REVISION" ]; then
    echo "Rattle is already built: $rattle/build/rattle" >&2
  elif [ -x "$rattle/build/rattle" ] && [ ! -e "$stamp" ]; then
    echo "Adopting $rattle/build/rattle, built before revision stamps; delete build/ to bootstrap again." >&2
    echo "$RATTLE_REVISION" > "$stamp"
  elif [ -x "$cache/rattle" ]; then
    if [ -f "$cache/rattle.sha256" ]; then
      (cd "$cache" && sha256sum --check --quiet rattle.sha256) ||
        die "$cache/rattle does not match its recorded digest; delete $cache and run again"
    fi
    echo "Reusing the Rattle compiler from $cache" >&2
    mkdir -p "$rattle/build"
    cp "$cache/rattle" "$rattle/build/rattle"
    echo "$RATTLE_REVISION" > "$stamp"
  else
    (cd "$root/vendor/rattle/antt" && rustup target add x86_64-unknown-linux-musl)
    (cd "$rattle" && PATH=$gnubin:$PATH ./bootstrap.sh)
    echo "$RATTLE_REVISION" > "$stamp"
  fi
  if [ ! -x "$cache/rattle" ]; then
    mkdir -p "$cache"
    part=$(mktemp "$cache/rattle.XXXXXX")
    cp "$rattle/build/rattle" "$part"
    chmod +x "$part"
    (cd "$cache" && sha256sum < "$part" | sed 's/-$/rattle/' > "rattle.sha256")
    mv "$part" "$cache/rattle"
  fi
  if [ ! -f "$cache/rattle.sha256" ]; then # a cache stored before digests were recorded
    (cd "$cache" && sha256sum rattle > rattle.sha256)
  fi
fi
env_lines
