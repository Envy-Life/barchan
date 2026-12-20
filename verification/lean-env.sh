# shellcheck shell=bash
# Sourced by the verification scripts that run Lean: selects the pinned Lean and checks its version.
#
#   use_pinned_lean   puts Lean first on PATH: the checkout's elan (.toolchain/elan), else the release that
#                     `scripts/setup-toolchain.sh --lean` unpacks (.toolchain/lean), else `lake` on PATH. Exits 1
#                     unless `lean --version` is the version verification/lean-toolchain names.
#
# The caller must set `repo` to the repository root.

# shellcheck disable=SC2154 # The caller sets repo.
use_pinned_lean() {
  if [[ -x $repo/.toolchain/elan/bin/lake ]]; then
    export ELAN_HOME=$repo/.toolchain/elan PATH=$repo/.toolchain/elan/bin:$PATH
  elif [[ -x $repo/.toolchain/lean/bin/lake ]]; then
    export PATH=$repo/.toolchain/lean/bin:$PATH
  fi
  if ! command -v lake >/dev/null; then
    echo "lake is not installed; run scripts/setup-toolchain.sh --lean" >&2
    exit 1
  fi
  local want found
  want=$(sed -n 's|^leanprover/lean4:v||p' "$repo/verification/lean-toolchain")
  # Under elan, `lean` resolves the toolchain from the working directory's lean-toolchain.
  found=$(cd "$repo/verification" && lean --version 2>&1) || true
  if [[ -z $want || $found != *"version $want,"* ]]; then
    echo "verification/lean-toolchain pins Lean ${want:-?}, but lean --version prints: $found" >&2
    exit 1
  fi
}
