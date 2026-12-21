# shellcheck shell=bash
# Sourced first by every script in verification/. Sets `here` (verification/) and `repo` (the repository root)
# and defines what the scripts share:
#
#   die MESSAGE                 exits 1 with `error: MESSAGE`.
#   mismatch CODE MESSAGE       exits 2 with `MISMATCH CODE: MESSAGE`, the result a negative control expects.
#   require_tools TOOL...       dies unless every tool is on PATH.
#   fresh_out PATH [DIR]        prints PATH resolved, without creating it; refuses a PATH that exists
#                               (REPORT_EXISTS) or lies inside DIR, so a report never mixes with an old one or
#                               with the artifacts it describes.
#   use_pinned_lean             puts Lean first on PATH: the checkout's elan (.toolchain/elan), else the release
#                               that `scripts/setup-toolchain.sh --lean` unpacks (.toolchain/lean), else `lake` on
#                               PATH. Dies unless `lean --version` is the version verification/lean-toolchain
#                               names.
#   require_anvil               dies unless `anvil` is Anvil 1.5.1, the node the evidence describes, and sets
#                               `anvil_version`.
#   set_provenance              sets `revision` (HEAD) and `model_clean` (whether verification/ is unmodified).
#   sha FILE                    the SHA-256 of FILE.
#   bytes_sha HEXFILE           the SHA-256 of the bytes a `0x` hex file spells.
#   reseal DIR                  rewrites DIR/build.json's output digests, and its MIR and EVM.json input digests,
#                               from the files as they now are, so a negative control reaches the check it targets.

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

fresh_out() {
  local out
  out=$(realpath -m -- "$1")
  if [[ -n ${2-} ]]; then
    case "$out/" in "$2"/*) die "the results must not be written inside $2" ;; esac
  fi
  [[ ! -e $out ]] || mismatch REPORT_EXISTS "$out already exists"
  echo "$out"
}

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
}

# shellcheck disable=SC2034 # Sets anvil_version for the caller.
require_anvil() {
  require_tools anvil
  # The pin that src/tools/anvil.rs and scripts/setup-toolchain.sh also hold; the evidence is about this node.
  anvil_version=$(anvil --version | head -1)
  [[ $anvil_version == *1.5.1-v1.5.1* ]] || die "anvil is not 1.5.1: $anvil_version"
}

# shellcheck disable=SC2034 # Sets revision and model_clean for the caller.
set_provenance() {
  revision=$(git -C "$repo" rev-parse HEAD)
  if [[ -z $(git -C "$repo" status --porcelain -- verification) ]]; then model_clean=true; else model_clean=false; fi
}

sha() { sha256sum "$1" | cut -d' ' -f1; }

bytes_sha() { tr -d '\n' <"$1" | sed 's/^0x//' | xxd -r -p | sha256sum | cut -d' ' -f1; }

reseal() {
  local d=$1 tmp
  tmp=$(mktemp)
  jq --arg mir "$(sha "$d/mir.txt")" '.inputs.mir_export.sha256 = $mir' "$d/build.json" >"$tmp"
  if [[ -f $d/EVM.json ]]; then
    jq --arg h "$(sha "$d/EVM.json")" '.inputs["EVM.json"].sha256 = $h' "$tmp" >"$tmp.2" && mv "$tmp.2" "$tmp"
  fi
  for f in $(jq -r '.outputs | keys[]' "$tmp"); do
    jq --arg f "$f" --arg h "$(sha "$d/$f")" '.outputs[$f].sha256 = $h' "$tmp" >"$tmp.2" && mv "$tmp.2" "$tmp"
  done
  mv "$tmp" "$d/build.json"
}
