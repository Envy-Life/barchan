#!/bin/bash
# Breaks the language server in four ways, one at a time, and fails if its tests still pass.
#
#   verification/evidence/rfc-0031/editor/mutants.sh COPY_OF_THE_CHECKOUT
#
# It edits the copy, so give it a disposable one. "survived" means that no test notices the mutant: add one that does.
set -euo pipefail
cd "${1:?usage: mutants.sh COPY_OF_THE_CHECKOUT}"
tests=(cargo test --locked --no-fail-fast --lib --test lsp --test lsp_programs)
results() { grep -E '^test .* FAILED$|^test result|^error' || true; }

echo "== unchanged"
"${tests[@]}" 2>&1 | results
[ "${PIPESTATUS[0]}" -eq 0 ] || { echo "mutants: the tests fail without a mutant" >&2; exit 1; }

survived=0
mutant() { # NAME FILE TEXT REPLACEMENT
  echo "== $1"
  cp "$2" "$2.orig"
  python3 -I - "$2" "$3" "$4" <<'PY'
import sys

path, old, new = sys.argv[1:]
text = open(path).read()
if text.count(old) != 1:
    sys.exit(f"mutants: {path} has {text.count(old)} of `{old}`; update the mutant to the current code")
open(path, "w").write(text.replace(old, new))
PY
  cargo build --locked --quiet
  if out=$("${tests[@]}" 2>&1); then
    echo "survived"
    survived=1
  fi
  results <<< "$out"
  mv "$2.orig" "$2"
  touch "$2"
}
# shellcheck disable=SC2016 # Rust text
{
  mutant "errors of the first text stay" src/lsp/programs.rs 'if self.seen.as_ref() == Some(&open) {' 'if self.seen.is_some() {'
  mutant "programs are read from disk" src/lsp/programs.rs 'analyze(root, &open, true)' 'analyze(root, &BTreeMap::new(), true)'
  guard='if project.types_due.is_some() || project.revision != revision {'
  mutant "a check of older .rt text lands before the server looks" src/lsp/mod.rs "$guard" 'if project.revision != revision {'
  mutant "a check of older .rt text lands after the server looks" src/lsp/mod.rs "$guard" 'if project.types_due.is_some() {'
}
exit "$survived"
