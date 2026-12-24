#!/bin/bash
# Installs the pinned tools into .toolchain/ (git-ignored), writes rattle/setup.bazelrc for this machine and
# prints the environment to use.
#
#   scripts/setup-toolchain.sh             # solc, Bazel and Foundry (anvil, forge, cast)
#   scripts/setup-toolchain.sh --evm-only  # only pinned solc and Anvil (no Bazel or setup.bazelrc)
#   scripts/setup-toolchain.sh --rattle    # also bootstrap the pinned Rattle compiler (32 GiB; 84 min on
#                                          # 28 cores, 4 to 6 hours on 12), or reuse a cached one, and
#                                          # build Rattle's source formatter for `barchan fmt`
#   scripts/setup-toolchain.sh --lean      # also the Lean release pinned in verification/lean-toolchain
#   scripts/setup-toolchain.sh --only TOOL # install/recover only TOOL (repeatable or comma-separated:
#                                          # solc, bazel, foundry, anvil, forge, cast, bazelrc, rattle,
#                                          # rattle-format, lean)
#   scripts/setup-toolchain.sh --install DIR
#                                          # install everything into a standalone prefix (alias --prefix DIR):
#                                          # barchan, pinned tools, rattle/, vendor/rattle/,
#                                          # verification/, share/barchan/lib/, examples/foundry-first-contract/
#                                          # and env.sh
#   scripts/setup-toolchain.sh --info      # show prerequisites, pinned versions and resource expectations
#   scripts/setup-toolchain.sh --env       # only print the environment
#
# Then: eval "$(scripts/setup-toolchain.sh --env)"
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd -P)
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

usage() { sed -n '2,/^[^#]/s/^# \{0,1\}//p' "$0"; }

env_only=false
evm_only=false
info_only=false
with_rattle=false
with_lean=false
only_mode=false
install_prefix=
want_solc=false
want_bazel=false
want_anvil=false
want_forge=false
want_cast=false
want_bazelrc=false
want_rattle=false
want_format=false
want_lean=false

select_only() {
  local raw=$1 item
  local -a items=()
  if [ -z "$raw" ]; then
    echo "setup-toolchain: --only requires a tool name" >&2
    usage >&2
    exit 2
  fi
  case "$raw" in
    ,* | *, | *,,*)
      echo "setup-toolchain: invalid empty tool in --only '$raw'" >&2
      usage >&2
      exit 2
      ;;
  esac
  IFS=, read -ra items <<< "$raw"
  for item in "${items[@]}"; do
    case $item in
      solc) want_solc=true ;;
      bazel) want_bazel=true ;;
      foundry) want_anvil=true; want_forge=true; want_cast=true ;;
      anvil) want_anvil=true ;;
      forge) want_forge=true ;;
      cast) want_cast=true ;;
      bazelrc) want_bazelrc=true ;;
      rattle) want_rattle=true ;;
      rattle-format) want_format=true ;;
      lean) want_lean=true ;;
      *)
        echo "setup-toolchain: unknown tool '$item' for --only (expected: solc, bazel, foundry, anvil, forge, cast, bazelrc, rattle, rattle-format, lean)" >&2
        usage >&2
        exit 2
        ;;
    esac
  done
  only_mode=true
}

while [ $# -gt 0 ]; do
  case $1 in
    --info) info_only=true ;;
    --env) env_only=true ;;
    --evm-only) evm_only=true ;;
    --rattle) with_rattle=true ;;
    --lean) with_lean=true ;;
    --only)
      shift
      [ $# -gt 0 ] || { echo "setup-toolchain: --only requires a tool name" >&2; usage >&2; exit 2; }
      select_only "$1"
      ;;
    --only=*)
      select_only "${1#--only=}"
      ;;
    --install | --prefix)
      shift
      [ $# -gt 0 ] || { echo "setup-toolchain: --install requires a prefix directory" >&2; usage >&2; exit 2; }
      install_prefix=$1
      ;;
    --install=*)
      install_prefix=${1#--install=}
      [ -n "$install_prefix" ] || { echo "setup-toolchain: --install requires a prefix directory" >&2; usage >&2; exit 2; }
      ;;
    --prefix=*)
      install_prefix=${1#--prefix=}
      [ -n "$install_prefix" ] || { echo "setup-toolchain: --prefix requires a prefix directory" >&2; usage >&2; exit 2; }
      ;;
    -h | --help) usage; exit 0 ;;
    *) echo "unknown option $1" >&2; usage >&2; exit 2 ;;
  esac
  shift
done
if $evm_only && { $with_rattle || $with_lean || $only_mode || [ -n "$install_prefix" ]; }; then
  echo "setup-toolchain: --evm-only cannot be combined with --rattle, --lean, --only or --install" >&2
  usage >&2
  exit 2
fi

if [ -n "$install_prefix" ] && { $env_only || $info_only; }; then
  echo "setup-toolchain: --install cannot be combined with --env or --info" >&2
  usage >&2
  exit 2
fi

print_info() {
  local compiler_hash lean_toolchain
  compiler_hash=$(cat "$root/rattle/COMPILER_HASH")
  lean_toolchain=$(cat "$root/verification/lean-toolchain")
  cat <<EOF
barchan toolchain setup

Prerequisites:
  Platform:       Linux x86_64 (required for local EVM runs, Lean proofs and Rattle)
  Rust:           >= 1.89 (rustup with x86_64-unknown-linux-musl target for --rattle)
  GNU coreutils:  >= 8.31 (for --rattle and Bazel actions)
  Host tools:     curl, tar, sha256sum, git (zstd for --lean; python3, jq, xxd and shellcheck for repo
                  checks; Node 22 or later with npm for the drop-in check)

Pinned versions:
  solc:           $SOLC_VERSION (.toolchain/bin/solc-$SOLC_VERSION)
  bazel:          $BAZEL_VERSION (from rattle/.bazelversion)
  foundry:        $FOUNDRY_VERSION (anvil, forge, cast)
  rattle:         revision $RATTLE_REVISION (compiler hash $compiler_hash)
  lean:           $LEAN_VERSION (from verification/lean-toolchain: $lean_toolchain)

Bootstrap resources and time:
  Default (solc, bazel, foundry anvil/forge/cast, setup.bazelrc):
                  Under 1 GiB RAM; minutes (downloads ~170 MiB into .toolchain/)
  --rattle:       ~32 GiB RAM, ~6 GiB compiler + ~5 GiB Bazel output per checkout;
                  ~84 min on 28 cores (4 to 6 hours on 12 cores); cached in
                  ${XDG_CACHE_HOME:-$HOME/.cache}/barchan/rattle-$RATTLE_REVISION
                  for reuse across checkouts; requires vendor/rattle submodule
  --lean:         ~2.5 GiB RAM (LEAN_NUM_THREADS=1) or ~10 GiB (default LEAN_NUM_THREADS=4);
                  ~3 minutes for a clean proof build; unpacked into .toolchain/lean (kept off PATH)

Targeted recovery:
  --only <tool>   Verify or restore only selected tool(s) without touching others
                  (solc, bazel, foundry, anvil, forge, cast, bazelrc, rattle,
                  rattle-format, lean; repeatable or comma-separated)
EOF
}

lean=$tc/lean
env_lines() {
  # shellcheck disable=SC2016 # $PATH expands where the output is evaluated.
  printf 'export PATH=%q:"$PATH"\n' "$bin"
  printf 'export BARCHAN_SOLC=%q\n' "$bin/solc-$SOLC_VERSION"
  if [ -x "$bin/bazel" ]; then
    printf 'export BARCHAN_BAZEL=%q\n' "$bin/bazel"
  fi
  printf 'export BARCHAN_ANVIL=%q\n' "$bin/anvil"
  printf 'export BARCHAN_FORGE=%q\n' "$bin/forge"
  if [ -x "$bin/cast" ]; then
    printf 'export BARCHAN_CAST=%q\n' "$bin/cast"
  fi
  if [ -x "$bin/rattle-format" ]; then
    printf 'export BARCHAN_FORMATTER=%q\n' "$bin/rattle-format"
  fi
  printf 'export BARCHAN_MODULE=%q\n' "$root/rattle"
}
if $info_only; then print_info; exit 0; fi
if $env_only; then env_lines; exit 0; fi

if $evm_only; then
  want_solc=true
  want_anvil=true
elif ! $only_mode; then
  want_solc=true
  want_bazel=true
  want_anvil=true
  want_forge=true
  want_cast=true
  want_bazelrc=true
  if [ -n "$install_prefix" ]; then
    want_rattle=true
    want_format=true
    want_lean=true
  else
    want_rattle=$with_rattle
    want_format=$with_rattle
    want_lean=$with_lean
  fi
else
  if $with_rattle; then want_rattle=true; want_format=true; fi
  if $with_lean; then want_lean=true; fi
fi

if [ -n "$install_prefix" ] && $only_mode; then
  missing_install=()
  $want_solc || missing_install+=(solc)
  $want_bazel || missing_install+=(bazel)
  { $want_anvil && $want_forge && $want_cast; } || missing_install+=(foundry)
  $want_bazelrc || missing_install+=(bazelrc)
  $want_rattle || missing_install+=(rattle)
  if [ "${#missing_install[@]}" -gt 0 ]; then
    echo "setup-toolchain: --install with --only requires solc, bazel, foundry, bazelrc and rattle (missing: ${missing_install[*]})" >&2
    usage >&2
    exit 2
  fi
fi

die() { echo "setup-toolchain: $*" >&2; exit 1; }
[ "$(uname -sm)" = "Linux x86_64" ] || die "barchan needs x86-64 Linux, which Rattle targets; this is $(uname -sm)"
for tool in curl tar sha256sum git; do
  command -v "$tool" > /dev/null || die "missing $tool"
done

# fetch URL FILE SHA256: downloads once and checks the digest every time. A download takes the final name only
# after it matches, so an interrupted or tampered download is never reused. In --only recovery mode, an
# existing file with a mismatched digest is replaced with a fresh verified download.
fetch() {
  local url=$1 file=$2 sha=$3 part
  if [ -s "$file" ]; then
    if echo "$sha  $file" | sha256sum --check --quiet -; then
      return 0
    fi
    if $only_mode; then
      echo "setup-toolchain: $file does not match its pinned digest; re-downloading" >&2
    else
      die "$file does not match its pinned digest; delete it and run again"
    fi
  fi
  part=$(mktemp "$file.XXXXXX.part")
  curl -fsSL --retry 3 -o "$part" "$url" || { rm -f "$part"; die "could not download $url"; }
  echo "$sha  $part" | sha256sum --check --quiet - || { rm -f "$part"; die "$url does not match its pinned digest"; }
  mv "$part" "$file"
}

foundry_binary_ok() {
  local name=$1 first
  [ -x "$bin/$name" ] || return 1
  first=$("$bin/$name" --version 2> /dev/null) || return 1
  first=${first%%$'\n'*}
  [[ "$first" == *"$FOUNDRY_VERSION-v$FOUNDRY_VERSION"* ]]
}

gnubin=$tc/gnubin
gnupath=
ensure_gnubin() {
  # Rattle needs GNU coreutils 8.31 or later. Some distributions (Ubuntu 26.04) ship uutils as `ls`, `sort`
  # and so on, with GNU's under a `gnu` prefix; put GNU's first for the bootstrap and for Bazel's actions.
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
}

if $want_solc; then
  mkdir -p "$bin"
  fetch "https://github.com/ethereum/solidity/releases/download/v$SOLC_VERSION/solc-static-linux" "$bin/solc-$SOLC_VERSION" "$SOLC_SHA256"
  [ -x "$bin/solc-$SOLC_VERSION" ] || chmod +x "$bin/solc-$SOLC_VERSION"
  solc_ver=$("$bin/solc-$SOLC_VERSION" --version) || die "unexpected solc"
  [[ "$solc_ver" == *"Version: $SOLC_VERSION+commit"* ]] || die "unexpected solc"
fi

# Lean, without elan. The release archive is checked against its pinned digest on every run, like the others,
# and unpacked into .toolchain/lean when that holds a different version. Only the archive is verified: an
# unpacked tree with the right `lean --version` is reused as it is, so delete .toolchain/lean to unpack again.
# The verification scripts find it there.
# It stays off the PATH that --env prints: the release ships clang and ld.lld, and Bazel's C++ toolchain
# detection would pick those up.
if $want_lean; then
  [ "$(cat "$root/verification/lean-toolchain")" = "leanprover/lean4:v$LEAN_VERSION" ] ||
    die "verification/lean-toolchain does not name Lean $LEAN_VERSION"
  lean_ver=$("$lean/bin/lean" --version 2> /dev/null || true)
  archive=$tc/dl/lean-$LEAN_VERSION-linux.tar.zst
  if [ -f "$archive" ] || [[ "$lean_ver" != *"version $LEAN_VERSION,"* ]]; then
    mkdir -p "$tc/dl"
    fetch "https://github.com/leanprover/lean4/releases/download/v$LEAN_VERSION/lean-$LEAN_VERSION-linux.tar.zst" "$archive" "$LEAN_SHA256"
  fi
  if [[ "$lean_ver" != *"version $LEAN_VERSION,"* ]]; then
    command -v zstd > /dev/null || die "missing zstd, which unpacks the Lean release"
    rm -rf "$lean" "$tc/dl/lean-$LEAN_VERSION-linux"
    tar --zstd -xf "$archive" -C "$tc/dl"
    mv "$tc/dl/lean-$LEAN_VERSION-linux" "$lean"
  fi
  lean_ver=$("$lean/bin/lean" --version) || die "unexpected lean"
  [[ "$lean_ver" == *"version $LEAN_VERSION,"* ]] || die "unexpected lean"
fi

if $want_bazel; then
  mkdir -p "$bin"
  fetch "https://github.com/bazelbuild/bazel/releases/download/$BAZEL_VERSION/bazel-$BAZEL_VERSION-linux-x86_64" "$bin/bazel" "$BAZEL_SHA256"
  [ -x "$bin/bazel" ] || chmod +x "$bin/bazel"
  [ "$("$bin/bazel" --version)" = "bazel $BAZEL_VERSION" ] || die "unexpected bazel"
fi

foundry_targets=()
if $want_anvil; then foundry_targets+=(anvil); fi
if $want_forge; then foundry_targets+=(forge); fi
if $want_cast; then foundry_targets+=(cast); fi

if [ "${#foundry_targets[@]}" -gt 0 ]; then
  missing_foundry=()
  for name in "${foundry_targets[@]}"; do
    if ! foundry_binary_ok "$name"; then
      missing_foundry+=("$name")
    fi
  done
  if [ "${#missing_foundry[@]}" -gt 0 ]; then
    mkdir -p "$bin" "$tc/dl"
    foundry=$tc/dl/foundry-$FOUNDRY_VERSION.tgz
    fetch "https://github.com/foundry-rs/foundry/releases/download/v$FOUNDRY_VERSION/foundry_v${FOUNDRY_VERSION}_linux_amd64.tar.gz" "$foundry" "$FOUNDRY_SHA256"
    unpack_dir=$(mktemp -d "$tc/dl/foundry.XXXXXX")
    if ! tar -xzf "$foundry" -C "$unpack_dir" "${missing_foundry[@]}"; then
      rm -rf "$unpack_dir"
      die "could not unpack Foundry binaries (${missing_foundry[*]})"
    fi
    for name in "${missing_foundry[@]}"; do
      chmod +x "$unpack_dir/$name"
      mv "$unpack_dir/$name" "$bin/$name"
    done
    rm -rf "$unpack_dir"
  fi
  for name in "${foundry_targets[@]}"; do
    foundry_binary_ok "$name" || die "unexpected $name"
  done
fi

if $want_bazelrc; then
  ensure_gnubin
  settings="# Written by scripts/setup-toolchain.sh for this machine. Put your own settings in user.bazelrc.
build --action_env=PATH=$gnupath"
  if [ "$(cat "$root/rattle/setup.bazelrc" 2> /dev/null)" != "$settings" ]; then
    printf '%s\n' "$settings" > "$root/rattle/setup.bazelrc"
  fi
fi

if $want_rattle; then
  rattle=$root/vendor/rattle/rattle
  [ -f "$rattle/MODULE.bazel" ] || die "vendor/rattle is not checked out; run git submodule update --init"
  revision=$(git -C "$root/vendor/rattle" rev-parse HEAD)
  [ "$revision" = "$RATTLE_REVISION" ] || die "vendor/rattle is at $revision, not the pinned $RATTLE_REVISION"
  # The bootstrap writes vendor/rattle/rattle/build/, which a fresh clone or `git clean` loses; keep a copy of
  # the compiler per revision so that another checkout can reuse it. The cache is trusted on first build: it
  # records the compiler's digest when it stores it and checks that digest when it reuses it, which detects a
  # damaged copy but not one replaced along with its digest. `barchan build` separately requires the
  # compiler's source hash to equal rattle/COMPILER_HASH.
  cache=${XDG_CACHE_HOME:-$HOME/.cache}/barchan/rattle-$RATTLE_REVISION
  stamp=$rattle/build/barchan-revision
  rattle_healthy=false
  if [ -x "$rattle/build/rattle" ] && [ "$(cat "$stamp" 2> /dev/null)" = "$RATTLE_REVISION" ]; then
    if [ -f "$cache/rattle.sha256" ]; then
      if (cd "$rattle/build" && sha256sum --check --quiet - 2> /dev/null) < "$cache/rattle.sha256"; then
        rattle_healthy=true
      else
        echo "setup-toolchain: $rattle/build/rattle failed digest check; recovering" >&2
      fi
    elif "$rattle/build/rattle" --help > /dev/null 2>&1; then
      rattle_healthy=true
    else
      echo "setup-toolchain: $rattle/build/rattle failed health check; recovering" >&2
    fi
  fi
  if $rattle_healthy; then
    echo "Rattle is already built: $rattle/build/rattle" >&2
  elif [ -x "$cache/rattle" ]; then
    if ! (cd "$cache" && [ -f rattle.sha256 ] && sha256sum --check --quiet rattle.sha256); then
      die "$cache/rattle does not match a recorded digest; delete $cache and run again"
    fi
    echo "Reusing the Rattle compiler from $cache" >&2
    mkdir -p "$rattle/build"
    cp -f "$cache/rattle" "$rattle/build/rattle"
    echo "$RATTLE_REVISION" > "$stamp"
  else
    [ -n "$gnupath" ] || ensure_gnubin
    (cd "$root/vendor/rattle/antt" && rustup target add x86_64-unknown-linux-musl)
    (cd "$rattle" && PATH=$gnubin:$PATH ./bootstrap.sh)
    echo "$RATTLE_REVISION" > "$stamp"
  fi
  if [ ! -x "$cache/rattle" ]; then
    mkdir -p "$cache"
    part=$(mktemp "$cache/rattle.XXXXXX")
    cp "$rattle/build/rattle" "$part"
    chmod +x "$part"
    # The digest goes first, so the compiler never sits in the cache without one.
    printf '%s  rattle\n' "$(sha256sum < "$part" | cut -d' ' -f1)" > "$cache/rattle.sha256"
    mv "$part" "$cache/rattle"
  fi
fi

# Rattle's own source formatter (RFC 0031), which it publishes only as a Bazel target. Building it needs the
# compiler, and shares the disk cache of `barchan build`.
if $want_format; then
  format_stamp=$tc/rattle-format-revision
  format_ok() {
    local probe status=0
    [ -x "$bin/rattle-format" ] || return 1
    probe=$(mktemp -d)
    echo 'fn f(x:u8)->u8{x}' > "$probe/f.rt"
    "$bin/rattle-format" "$probe/f.rt" 2> /dev/null && [ "$(head -n 1 "$probe/f.rt")" = "fn f(x: u8) -> u8 {" ] || status=1
    rm -f "$probe/f.rt"
    rmdir "$probe"
    return "$status"
  }
  if [ "$(cat "$format_stamp" 2> /dev/null)" != "$RATTLE_REVISION" ] || ! format_ok; then
    [ -x "$root/vendor/rattle/rattle/build/rattle" ] || die "the formatter needs Rattle; run scripts/setup-toolchain.sh --rattle"
    { [ -x "$bin/bazel" ] && [ -f "$root/rattle/setup.bazelrc" ]; } ||
      die "the formatter needs Bazel; run scripts/setup-toolchain.sh --only bazel,bazelrc,rattle-format"
    target=@rattle//tools/format/cli:rattle_format
    options=(--disk_cache="${BARCHAN_CACHE_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/barchan/bazel-cache}" --symlink_prefix=/)
    (cd "$root/rattle" && "$bin/bazel" build "${options[@]}" "$target" >&2) || die "could not build Rattle's formatter"
    built=$(cd "$root/rattle" && "$bin/bazel" cquery "${options[@]}" --output=files "$target" 2> /dev/null) ||
      die "could not find Rattle's formatter"
    base=$(cd "$root/rattle" && "$bin/bazel" info execution_root 2> /dev/null)
    part=$(mktemp "$bin/rattle-format.XXXXXX")
    cp "$base/$built" "$part"
    chmod 755 "$part"
    mv "$part" "$bin/rattle-format"
    format_ok || die "unexpected rattle-format"
    echo "$RATTLE_REVISION" > "$format_stamp"
  fi
fi

install_standalone() {
  local prefix=$1
  mkdir -p "$prefix"
  prefix=$(cd "$prefix" && pwd -P)
  if [ "$prefix" = "$root" ]; then
    die "--install prefix must not be the repository checkout itself ($root)"
  fi
  # The installation replaces rattle/, vendor/rattle/, verification/ and share/barchan/lib/ below the prefix.
  # The library is not in lib/, which other software in a shared prefix such as ~/.local also uses.
  [ ! -e "$prefix/.git" ] || die "--install prefix $prefix is a Git checkout; choose another directory"
  local owned
  for owned in rattle vendor/rattle verification share/barchan/lib examples/foundry-first-contract; do
    [ -e "$prefix/$owned" ] || continue
    if [ -e "$prefix/$owned/.git" ] || { [ ! -e "$prefix/.barchan-prefix" ] && [ ! -f "$prefix/env.sh" ]; }; then
      die "$prefix/$owned exists and this script did not install it; choose another directory"
    fi
  done
  touch "$prefix/.barchan-prefix"

  command -v cargo > /dev/null || die "missing cargo (needed to build barchan for --install)"
  echo "setup-toolchain: building barchan (release, locked)" >&2
  (cd "$root" && cargo build --release --locked)

  # Until everything below is in place, a proof report from this prefix must not name the revision it held before.
  rm -f "$prefix/REVISION"
  mkdir -p "$prefix/bin" "$prefix/.toolchain/bin"
  install -m 0755 "$root/target/release/barchan" "$prefix/bin/barchan"

  local tool
  for tool in "solc-$SOLC_VERSION" bazel anvil forge cast rattle-format; do
    if [ -x "$bin/$tool" ]; then
      install -m 0755 "$bin/$tool" "$prefix/.toolchain/bin/$tool"
    fi
  done
  if [ -x "$prefix/.toolchain/bin/solc-$SOLC_VERSION" ]; then
    ln -sfn "solc-$SOLC_VERSION" "$prefix/.toolchain/bin/solc"
    ln -sfn "../.toolchain/bin/solc-$SOLC_VERSION" "$prefix/bin/solc"
  fi

  # Mirror GNU coreutils wrapper directory inside the prefix when host `ls` is not GNU coreutils.
  local prefix_gnupath=/usr/bin:/bin
  local prefix_gnubin=$prefix/.toolchain/gnubin
  # shellcheck disable=SC2010 # This asks which `ls` is installed, not what a directory holds.
  if ! ls --version 2> /dev/null | grep -q 'GNU coreutils'; then
    rm -rf "$prefix_gnubin"
    mkdir -p "$prefix_gnubin"
    local name
    for name in $COREUTILS; do
      if [ -x "/usr/bin/gnu$name" ]; then ln -s "/usr/bin/gnu$name" "$prefix_gnubin/$name"; fi
    done
    "$prefix_gnubin/ls" --version 2> /dev/null | grep -q 'GNU coreutils' || die "GNU coreutils not found"
    prefix_gnupath=$prefix_gnubin:/usr/bin:/bin
  fi

  # Copy Lean release when present/requested so verification/check.sh works offline in the prefix.
  if [ -x "$lean/bin/lean" ] && { ! $only_mode || $want_lean; }; then
    echo "setup-toolchain: installing pinned Lean into $prefix/.toolchain/lean" >&2
    rm -rf "$prefix/.toolchain/lean"
    mkdir -p "$prefix/.toolchain/lean"
    cp -a --reflink=auto "$lean/." "$prefix/.toolchain/lean/"
  fi

  # Install clean rattle/ Bazel module (omitting gen/, bazel-* and examples/, but see the specifications below).
  rm -rf "$prefix/rattle"
  mkdir -p "$prefix/rattle"
  local f
  for f in MODULE.bazel MODULE.bazel.lock BUILD.bazel defs.bzl .bazelrc .bazelversion COMPILER_HASH; do
    cp -a "$root/rattle/$f" "$prefix/rattle/$f"
  done
  cp -a "$root/rattle/export" "$prefix/rattle/export"
  printf '# Written by scripts/setup-toolchain.sh for this machine. Put your own settings in user.bazelrc.\nbuild --action_env=PATH=%s\n' \
    "$prefix_gnupath" > "$prefix/rattle/setup.bazelrc"

  # Install vendor/rattle/{rattle,antt,x86-model} preserving internal symlinks and build/rattle. Leave out .git, cargo
  # targets, and the two large trees that no build reads (430 MiB). The smaller ones stay: Rattle's packages load from
  # tests/ and examples/. scripts/installed-prefix-check.sh builds from a prefix without a cache; run it after a change.
  if [ -f "$root/vendor/rattle/rattle/MODULE.bazel" ] && { ! $only_mode || $want_rattle; }; then
    echo "setup-toolchain: installing vendor/rattle into $prefix/vendor/rattle" >&2
    rm -rf "$prefix/vendor/rattle"
    mkdir -p "$prefix/vendor/rattle"
    tar -C "$root/vendor/rattle" --anchored \
      --exclude='.git' \
      --exclude='rattle/bazel-*' \
      --exclude='rattle/build/rattle' \
      --exclude='antt/target' \
      --exclude='antt/mathlib' \
      --exclude='antt/fixtures' \
      -cf - rattle antt x86-model |
      tar -C "$prefix/vendor/rattle" -xf -
    local dangling
    dangling=$(find "$prefix/vendor/rattle" -xtype l -print -quit)
    [ -z "$dangling" ] || die "the installed Rattle tree is incomplete: $dangling points to a file that was left out"
    if [ -f "$root/vendor/rattle/rattle/build/rattle" ]; then
      mkdir -p "$prefix/vendor/rattle/rattle/build"
      cp -a --reflink=auto "$root/vendor/rattle/rattle/build/rattle" "$prefix/vendor/rattle/rattle/build/rattle"
      printf '%s\n' "$RATTLE_REVISION" > "$prefix/vendor/rattle/rattle/build/barchan-revision"
    fi
    for f in LICENSE NOTICE README.md; do
      if [ -f "$root/vendor/rattle/$f" ]; then
        cp -a "$root/vendor/rattle/$f" "$prefix/vendor/rattle/$f"
      fi
    done
  fi

  # Install clean verification/ proof sources and pre-verify with Lean only when Lean is installed in the prefix.
  rm -rf "$prefix/verification"
  if [ -x "$prefix/.toolchain/lean/bin/lake" ]; then
    mkdir -p "$prefix/verification"
    (cd "$root/verification" && cp -a lean-toolchain lakefile.toml lake-manifest.json ./*.lean BarchanVerify \
      check.sh lib.sh replay.sh spec.sh "$prefix/verification/")
    # Some proofs read a specification from rattle/examples/, which is otherwise not installed.
    local spec
    while IFS= read -r spec; do
      install -D -m 0644 "$root/$spec" "$prefix/$spec"
    done < <(grep -rhoE 'spec_model% "[./]*rattle/examples/[^"]+"' "$root/verification/BarchanVerify" |
      sed -E 's|.*"[./]*(rattle/examples/[^"]+)"|\1|' | sort -u)
    if [ -d "$root/verification/.lake/build" ]; then
      echo "setup-toolchain: seeding Lean build artifacts from checkout into $prefix/verification/.lake" >&2
      mkdir -p "$prefix/verification/.lake"
      # Hold check.sh's lock so no check rebuilds the checkout mid-copy. Seed only the compiled modules: the binder
      # is linked and the audit and kernel replay run again below, so nothing the prefix claims rests on the copy.
      (
        exec 9>> "$root/verification/.lake/.check.lock"
        if command -v flock > /dev/null 2>&1; then flock -s 9; fi
        cp -a --reflink=auto "$root/verification/.lake/build" "$prefix/verification/.lake/build"
      )
      rm -rf "$prefix/verification/.lake/build/bin"
    fi
    echo "setup-toolchain: building and auditing Lean verification proofs in $prefix/verification" >&2
    "$prefix/verification/check.sh" --prepare-env "$prefix/verification/.lake/prepared-env"
  fi

  # Install the contract library, which a project copies (lib/README.md).
  local library=$prefix/share/barchan/lib
  rm -rf "$library"
  mkdir -p "$library"
  cp "$root"/lib/*.barchan "$root/lib/README.md" "$root/LICENSE" "$library/"

  # Install Foundry interoperability example cleanly (excluding out/, cache/, broadcast/).
  if [ -d "$root/examples/foundry-first-contract" ]; then
    rm -rf "$prefix/examples/foundry-first-contract"
    mkdir -p "$prefix/examples/foundry-first-contract"
    tar -C "$root/examples/foundry-first-contract" --anchored --exclude='./out' --exclude='./cache' --exclude='./broadcast' -cf - . |
      tar -C "$prefix/examples/foundry-first-contract" -xf -
  fi

  # Record installed compiler checkout revision.
  local rev status_suffix=""
  rev=$(git -C "$root" rev-parse HEAD 2> /dev/null || echo unknown)
  if [ -n "$(git -C "$root" status --porcelain 2> /dev/null || true)" ]; then
    status_suffix="+dirty"
  fi
  printf '%s%s\n' "$rev" "$status_suffix" > "$prefix/REVISION"

  # Write convenience env.sh (though barchan also auto-discovers tools relative to its own binary).
  {
    printf '# Source this file to add the standalone barchan installation to PATH:\n'
    printf '#   source %q\n' "$prefix/env.sh"
    # shellcheck disable=SC2016 # $PATH expands when sourced.
    printf 'export PATH=%q:%q:"$PATH"\n' "$prefix/bin" "$prefix/.toolchain/bin"
    local var
    for var in "SOLC solc-$SOLC_VERSION" "BAZEL bazel" "ANVIL anvil" "FORGE forge" "CAST cast" \
      "FORMATTER rattle-format"; do
      tool=$prefix/.toolchain/bin/${var#* }
      if [ -x "$tool" ]; then printf 'export BARCHAN_%s=%q\n' "${var% *}" "$tool"; fi
    done
    printf 'export BARCHAN_MODULE=%q\n' "$prefix/rattle"
    printf 'export BARCHAN_LIB=%q\n' "$library"
    if [ -f "$prefix/verification/check.sh" ]; then
      printf 'export BARCHAN_VERIFICATION=%q\n' "$prefix/verification"
    fi
  } > "$prefix/env.sh"

  echo "setup-toolchain: installed standalone barchan prefix in $prefix" >&2
  cat "$prefix/env.sh"
}

if [ -n "$install_prefix" ]; then
  install_standalone "$install_prefix"
else
  env_lines
fi
