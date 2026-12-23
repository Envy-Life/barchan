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

# The digest of every compiled module of the proof library, with the Lean version. Run it in $here.
environment_digest() {
  { printf '%s\n' "$lean_version"
    find .lake/build/lib -name '*.olean' -print0 | xargs -0 -P "${LEAN_NUM_THREADS:-4}" -n 8 sha256sum | LC_ALL=C sort -k2
  } | sha256sum | cut -d' ' -f1
}

# Fails unless the environment that `check.sh --prepare-env DIR` checked is the one that is built now. Run it in $here,
# with the lock held.
require_prepared() {
  [[ $(environment_digest) == "$(<"$1/environment")" && $(lake env printenv LEAN_PATH) == "$(<"$1/lean_path")" ]] ||
    die "$1 is for another build of the proof library; run check.sh --prepare-env again"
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

rpc() {
  curl -sf -H 'content-type: application/json' "$url" \
    -d "$(jq -cn --arg m "$1" --argjson p "$2" '{jsonrpc:"2.0",id:1,method:$m,params:$p}')"
}

# The outcome of the eth_call response on stdin: `return <data>`, `revert <data>`, or `error <message>`.
call_outcome() {
  jq -r '
    if has("result") then "return " + .result
    elif (.error.message // "" | test("revert")) then "revert " + ((.error.data // "0x") | if type == "string" then . else "0x" end)
    else "error " + (.error.message // "unknown") end'
}
