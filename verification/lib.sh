# shellcheck shell=bash
# Sourced first by every script in verification/: sets `here` (verification/) and `repo`, and holds the helpers
# they share. `die` exits 1; `mismatch CODE MESSAGE` exits 2 with `MISMATCH CODE: MESSAGE`, the result a negative
# control expects.

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/.." && pwd)

die() { echo "error: $*" >&2; exit 1; }
mismatch() { echo "MISMATCH $1: $2" >&2; exit 2; }

require_tools() {
  local tool
  for tool in "$@"; do
    command -v "$tool" >/dev/null || die "$tool is not installed"
  done
}

# Prints PATH resolved without creating it. Refuses one that exists (REPORT_EXISTS) or lies inside DIR.
fresh_out() {
  local out
  out=$(realpath -m -- "$1")
  if [[ -n ${2-} ]]; then
    case "$out/" in "$2"/*) die "the results must not be written inside $2" ;; esac
  fi
  [[ ! -e $out ]] || mismatch REPORT_EXISTS "$out already exists"
  echo "$out"
}

# Puts the checkout's elan or unpacked Lean release first on PATH and requires the version
# verification/lean-toolchain names. Sets `lean_version` for the caller.
# shellcheck disable=SC2034
use_pinned_lean() {
  if [[ -x $repo/.toolchain/elan/bin/lake ]]; then
    export ELAN_HOME=$repo/.toolchain/elan PATH=$repo/.toolchain/elan/bin:$PATH
  elif [[ -x $repo/.toolchain/lean/bin/lake ]]; then
    export PATH=$repo/.toolchain/lean/bin:$PATH
  fi
  command -v lake >/dev/null || die "lake is not installed; run scripts/setup-toolchain.sh --lean"
  local want found
  want=$(sed -n 's|^leanprover/lean4:v||p' "$here/lean-toolchain")
  # Under elan, `lean` resolves the toolchain from the working directory's lean-toolchain.
  found=$(cd "$here" && lean --version 2>&1) || true
  [[ -n $want && $found == *"version $want,"* ]] ||
    die "verification/lean-toolchain pins Lean ${want:-?}, but lean --version prints: $found"
  lean_version=$found
}

# The LEAN_PATH that `lake env` sets for the proof project, without starting Lake.
project_lean_path() { echo "$here/.lake/build/lib/lean:$(cd "$here" && lean --print-libdir)"; }

# shellcheck disable=SC2034 # Sets anvil_version for the caller.
require_anvil() {
  require_tools anvil
  # The pin that src/tools/anvil.rs and scripts/setup-toolchain.sh also hold; the evidence is about this node.
  anvil_version=$(anvil --version | head -1)
  [[ $anvil_version == *1.5.1-v1.5.1* ]] || die "anvil is not 1.5.1: $anvil_version"
}

# Sets `revision` (HEAD) and `model_clean` (whether verification/ is unmodified).
# Falls back to `$repo/REVISION` when running from an installed prefix without `.git`.
# shellcheck disable=SC2034
set_provenance() {
  if git -C "$repo" rev-parse HEAD >/dev/null 2>&1; then
    revision=$(git -C "$repo" rev-parse HEAD)
    if [[ -z $(git -C "$repo" status --porcelain -- verification) ]]; then model_clean=true; else model_clean=false; fi
  elif [[ -f $repo/REVISION ]]; then
    revision=$(tr -d '\n' <"$repo/REVISION")
    model_clean=true
  else
    revision=unknown
    model_clean=false
  fi
}

sha() { sha256sum "$1" | cut -d' ' -f1; }

# The SHA-256 of the bytes a `0x` hex file spells, not of the file.
bytes_sha() { tr -d '\n' <"$1" | sed 's/^0x//' | xxd -r -p | sha256sum | cut -d' ' -f1; }

# The next functions describe the built proof library, and run in $here.

# Digest of the Lean version and every built .olean file: what `leanchecker` and `Audit.lean` checked.
olean_digest() {
  { printf '%s\n' "$lean_version"
    find .lake/build/lib -name '*.olean' -print0 | xargs -0 -P "${LEAN_NUM_THREADS:-4}" -n 8 sha256sum | LC_ALL=C sort -k2
  } | sha256sum | cut -d' ' -f1
}

# Digest of everything a prepared environment was derived from: the proof sources, and check.sh's own policy.
sources_digest() {
  local -a files=()
  mapfile -t files < <(find -L BarchanVerify -name '*.lean' -type f | LC_ALL=C sort)
  ((${#files[@]})) || die "found no proof sources under $here/BarchanVerify"
  sha256sum -- lean-toolchain lakefile.toml lake-manifest.json ./*.lean check.sh lib.sh "${files[@]}" |
    sha256sum | cut -d' ' -f1
}

# What a prepared environment was derived from: the sources, both executables and the built modules, whose digests a
# caller that has them passes. The last line is the digest reports call the environment.
prepared_identity() { # [SOURCES_DIGEST OLEAN_DIGEST]
  echo "${1:-$(sources_digest)}"
  sha .lake/build/bin/barchan-verify
  sha .lake/build/bin/barchan-prove
  echo "${2:-$(olean_digest)}"
}

# Fails unless `check.sh --prepare-env DIR` checked exactly what is built now. Sets `environment`. Hold the lock.
# shellcheck disable=SC2034 # Sets environment for the caller.
require_prepared() {
  local identity
  [[ -f $1/axioms.txt && -f $1/identity && -x .lake/build/bin/barchan-verify && -x .lake/build/bin/barchan-prove ]] ||
    die "the prepared environment $1 or the build in $here is incomplete"
  identity=$(prepared_identity)
  [[ $(<"$1/identity") == "$identity" ]] ||
    die "the prepared environment $1 does not match the proofs in $here; run --prepare-env again"
  environment=${identity##*$'\n'}
}

# Recomputes DIR/build.json's digests from the files as they now are, so a negative control reaches its check.
reseal() {
  local d=$1 tmp sums f
  local -a files=() outs=()
  local has_evm=false
  # A program without Rattle items has no MIR export.
  if [[ -f $d/mir.txt ]]; then files+=(mir.txt); fi
  if [[ -f $d/EVM.json ]]; then
    files+=(EVM.json)
    has_evm=true
  fi
  mapfile -t outs < <(jq -r '.outputs | keys_unsorted[]' "$d/build.json")
  if ((${#outs[@]})); then
    for f in "${outs[@]}"; do
      [[ $f == mir.txt || ($has_evm == true && $f == EVM.json) ]] || files+=("$f")
    done
  fi
  sums=$(cd "$d" && sha256sum -- "${files[@]}")
  tmp=$(mktemp)
  jq --arg sums "$sums" --argjson has_evm "$has_evm" '
    ($sums | split("\n") | map(select(length > 0) | {(.[66:]): .[0:64]}) | add) as $h |
    (if .inputs.mir_export then .inputs.mir_export.sha256 = $h["mir.txt"] else . end) |
    (if $has_evm then .inputs["EVM.json"].sha256 = $h["EVM.json"] else . end) |
    .outputs |= with_entries(.value.sha256 = $h[.key])
  ' "$d/build.json" >"$tmp"
  mv "$tmp" "$d/build.json"
}

# A private Anvil node on loopback. The caller kills "$anvil_pid" on exit.
# shellcheck disable=SC2034 # Sets anvil_pid and url for the caller.
start_node() {
  anvil --host 127.0.0.1 --port 0 --hardfork cancun >"$1" 2>&1 &
  anvil_pid=$!
  local port="" _
  for _ in $(seq 100); do
    port=$(sed -n 's/^Listening on 127\.0\.0\.1:\([0-9]*\)$/\1/p' "$1" | head -1)
    [[ -z $port ]] || break
    kill -0 "$anvil_pid" 2>/dev/null || break
    sleep 0.1
  done
  [[ -n $port ]] || { cat "$1" >&2; die "could not start anvil on loopback"; }
  url=http://127.0.0.1:$port
}

# Copies the Lean proof project and its .lake build cache into DST (excluding reports/ and evidence/)
# using copy-on-write reflinks when supported by the filesystem.
copy_proof_project() {
  local dst=$1
  mkdir -p "$dst"
  cp -a --reflink=auto \
    "$here/lean-toolchain" "$here/lakefile.toml" "$here/lake-manifest.json" \
    "$here"/*.lean "$here/BarchanVerify" "$here/.lake" \
    "$dst/"
}

# Runs `kernel_control NAME KERNEL` for each NAME, where KERNEL is that control's own copy of the proof project, and
# prints their `ok   …` and `FAIL …` lines in the order given. A control that stops early counts as a failure.
# LEAN_NUM_THREADS bounds how many run at once, as it bounds the kernel replay: four token controls together need
# about 14 GiB, one at a time 7 GiB. The caller sets `work` and `failures`.
# shellcheck disable=SC2154
run_kernel_controls() {
  local limit=${LEAN_NUM_THREADS:-4} name
  for name in "$@"; do
    while (($(jobs -rp | wc -l) >= limit)); do wait -n || true; done
    {
      copy_proof_project "$work/kernel-$name"
      kernel_control "$name" "$work/kernel-$name"
      rm -rf "$work/kernel-$name"
      : >"$work/$name.done"
    } >"$work/$name.lines" 2>"$work/$name.err" &
  done
  wait
  for name in "$@"; do
    [[ -f $work/$name.done ]] || echo "FAIL $name: the control did not complete" >>"$work/$name.lines"
    cat "$work/$name.err" >&2
    cat "$work/$name.lines"
    failures=$((failures + $(grep -c '^FAIL' "$work/$name.lines" || true)))
  done
}
