#!/usr/bin/env bash
# Negative and positive controls for RFC 0025's optimized profile.
#
#   verification/opt-mutants.sh <opt-counter-dir> <opt-add_two-dir> <counter-dir> <add_two-dir> \
#     [<pool-dir> <token-dir> <token_alt-dir>]
#
# The first two directories are `--profile optimized` builds, the next two default builds of the
# same crates. The optional three are default schema 4 builds; each is relabelled as optimized to
# show that a profile without a theorem fails with PROFILE_NOT_PROVED rather than binding.
#
# Every mutant is a copy with one change and, unless the mutant is about stale digests, every
# manifest digest recomputed. Each must fail check.sh with the expected named mismatch. Constant
# mutants must also fail to instantiate `OptLayout` in the kernel and show a counterexample in
# `rattle-verify table`. Exit 0 only when every control behaves as expected.
set -euo pipefail

# shellcheck source=verification/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"
usage="usage: opt-mutants.sh <opt-counter-dir> <opt-add_two-dir> <counter-dir> <add_two-dir> [<pool-dir> <token-dir> <token_alt-dir>]"
(($# == 4 || $# == 7)) || die "$usage"
opt_counter=$(cd "$1" && pwd); opt_add_two=$(cd "$2" && pwd)
counter=$(cd "$3" && pwd); add_two=$(cd "$4" && pwd)
schema4=0
if (($# == 7)); then
  schema4=1
  pool=$(cd "$5" && pwd); token=$(cd "$6" && pwd); token_alt=$(cd "$7" && pwd)
fi
optimized_evm='{"target":"cancun","optimizer":{"enabled":true,"runs":200},"profile":"optimized"}'
for d in "$opt_counter" "$opt_add_two"; do
  [[ $(jq -c .evm "$d/build.json") == "$optimized_evm" ]] || die "$d is not an optimized build"
done
for d in "$counter" "$add_two"; do
  [[ $(jq -c .evm "$d/build.json") == '{"target":"cancun","optimizer":false}' ]] || die "$d is not a default build"
done

use_pinned_lean
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
(cd "$here" && lake build >"$work/build.log" 2>&1) || { cat "$work/build.log" >&2; exit 1; }
verify=$here/.lake/build/bin/rattle-verify
failures=0

# shellcheck source=verification/controls.sh
source "$here/controls.sh"

pass() {
  if ((control_seq > control_printed)); then queue_line 0 "ok   $*"
  else echo "ok   $*"; fi
}
flunk() {
  if ((control_seq > control_printed)); then queue_line 1 "FAIL $*"
  else echo "FAIL $*"; failures=$((failures + 1)); fi
}

# expect_check <name> <expected-code> <check.sh arguments…>: check.sh must exit 2 with that code
# and leave no report.
expect_check() {
  local name=$1 code=$2 err status=0 got
  shift 2
  err=$("$here/check.sh" "$@" --out "$work/report-$name" 2>&1 >/dev/null) || status=$?
  got=$(grep -oE '^MISMATCH [A-Z_]+' <<<"$err" | head -1 | cut -d' ' -f2 || true)
  if [[ $status -eq 2 && $got == "$code" && ! -e $work/report-$name ]]; then
    pass "$name: check.sh exit $status, $got (expected $code)"
  else
    flunk "$name: check.sh exit $status, ${got:-no mismatch} (expected $code)"
  fi
}

# expect_kernel <name> <expected-code> <dir> <layout> <param>: rejected by binding and by the
# kernel, with no counterexample required (the bytes may be correct, just not the proved ones).
expect_kernel() {
  local name=$1 code=$2 d=$3 layout=$4 param=$5
  expect "$name" "$code" "$d"
  queue_kernel_rejects "$name" "$d" "$layout" "$param"
}

set_evm() { jq --argjson e "$2" '.evm = $e' "$1/build.json" >"$1/b" && mv "$1/b" "$1/build.json"; }

# One call through the model: `return 0x…` or `revert 0x…`.
model() { "$verify" run "$(tr -d '\n' <"$1/runtime.hex")" 0 "0xd6b46330$(printf '%064x' "$2")"; }

# --- The templates accept the unmodified optimized runtimes and reject the default ones. ---------
queue_template accept "$opt_counter" OptLayout 1
queue_template accept "$opt_add_two" OptLayout 2
queue_template reject "$counter" OptLayout 1
queue_template reject "$add_two" OptLayout 2
queue_template reject "$opt_counter" Layout 1
queue_template reject "$opt_add_two" Layout 2
wait_templates
pass "templates: OptLayout accepts only the optimized runtimes, Layout only the default ones"

# --- The RFC's small test, on the model, for both profiles. --------------------------------------
w=$(printf '%064x' 255)
for spec in "$counter:254:return 0x$w" "$counter:255:revert 0x" "$opt_counter:254:return 0x$w" \
  "$opt_counter:255:revert 0x" "$add_two:254:revert 0x" "$add_two:253:return 0x$w" \
  "$opt_add_two:254:revert 0x" "$opt_add_two:253:return 0x$w"; do
  IFS=: read -r d x want <<<"$spec"
  got=$(model "$d" "$x")
  if [[ $got == "$want" ]]; then pass "small-test $(basename "$(dirname "$d")")/$(basename "$d")($x): $got"
  else flunk "small-test $d($x): $got (expected $want)"; fi
done
for pair in "$opt_counter:1" "$opt_add_two:2"; do
  cx=$(counterexample "${pair%:*}" table "${pair#*:}")
  if [[ -z $cx ]]; then pass "table: unmodified optimized k=${pair#*:} agrees with Spec.spec on all 267 cases"
  else flunk "table: unmodified optimized k=${pair#*:} disagrees: $cx"; fi
done

# --- Constants of the optimized program (offsets from Proof/OptCorrect.lean), resealed. ----------
d=$(fresh o-guard "$opt_counter"); patch_byte "$d" 28 fe fd; reseal "$d"
expect opt-guard-limit RUNTIME_NOT_PROVED "$d" OptLayout 1 table 1
d=$(fresh o-guard-up "$opt_counter"); patch_byte "$d" 28 fe ff; reseal "$d"
expect opt-guard-limit-up RUNTIME_NOT_PROVED "$d" OptLayout 1 table 1
d=$(fresh o-addend "$opt_counter"); patch_byte "$d" 2f 01 02; reseal "$d"
expect opt-addend RUNTIME_NOT_PROVED "$d" OptLayout 1 table 1
d=$(fresh o-selector "$opt_counter"); patch_byte "$d" 0d 30 31; reseal "$d"
expect opt-selector RUNTIME_NOT_PROVED "$d" OptLayout 1 table 1
d=$(fresh o-range "$opt_counter"); patch_byte "$d" 21 ff 7f; reseal "$d"
expect opt-range-limit RUNTIME_NOT_PROVED "$d" OptLayout 1 table 1
d=$(fresh o-jump "$opt_counter"); patch_byte "$d" 25 37 15; reseal "$d"
expect opt-shared-revert-target RUNTIME_NOT_PROVED "$d" OptLayout 1 table 1
d=$(fresh o2-guard "$opt_add_two"); patch_byte "$d" 28 fd fe; reseal "$d"
expect opt-add_two-guard-limit RUNTIME_NOT_PROVED "$d" OptLayout 2 table 2
d=$(fresh o2-addend "$opt_add_two"); patch_byte "$d" 2f 02 01; reseal "$d"
expect opt-add_two-addend RUNTIME_NOT_PROVED "$d" OptLayout 2 table 2

# --- Stale or different bytes for the proof. -----------------------------------------------------
d=$(fresh o-stale "$opt_counter"); cp "$counter/runtime.hex" "$d/"; reseal "$d"
expect_kernel opt-manifest-default-bytes PROFILE_RUNTIME_MISMATCH "$d" OptLayout 1
d=$(fresh o2-stale "$opt_add_two"); cp "$add_two/runtime.hex" "$d/"; reseal "$d"
expect_kernel opt-manifest-default-bytes-add_two PROFILE_RUNTIME_MISMATCH "$d" OptLayout 2
d=$(fresh o-stale-other "$opt_counter"); cp "$add_two/runtime.hex" "$d/"; reseal "$d"
expect_kernel opt-manifest-default-add_two-bytes PROFILE_RUNTIME_MISMATCH "$d" OptLayout 1
d=$(fresh d-new "$counter"); cp "$opt_counter/runtime.hex" "$d/"; reseal "$d"
expect_kernel default-manifest-opt-bytes PROFILE_RUNTIME_MISMATCH "$d" Layout 1
d=$(fresh d2-new "$add_two"); cp "$opt_add_two/runtime.hex" "$d/"; reseal "$d"
expect_kernel default-manifest-opt-bytes-add_two PROFILE_RUNTIME_MISMATCH "$d" Layout 2
d=$(fresh o-swap "$opt_add_two"); cp "$opt_counter/runtime.hex" "$d/"; reseal "$d"
expect opt-counter-bytes-under-add_two-mir MIR_RUNTIME_MISMATCH "$d" OptLayout 2 table 2
d=$(fresh o-swap2 "$opt_counter"); cp "$opt_add_two/runtime.hex" "$d/"; reseal "$d"
expect opt-add_two-bytes-under-counter-mir MIR_RUNTIME_MISMATCH "$d" OptLayout 1 table 1
d=$(fresh o-digest "$opt_counter"); patch_byte "$d" 28 fe fd
expect opt-stale-digest DIGEST_MISMATCH "$d"

# --- The profile the manifest records: exact settings only, never a guess. -----------------------
d=$(fresh o-runs1 "$opt_counter")
set_evm "$d" '{"target":"cancun","optimizer":{"enabled":true,"runs":1},"profile":"optimized"}'
expect opt-runs-1-same-bytes PROFILE_UNKNOWN "$d"
d=$(fresh o-name "$opt_counter")
set_evm "$d" '{"target":"cancun","optimizer":{"enabled":true,"runs":200},"profile":"aggressive"}'
expect opt-unknown-profile-name PROFILE_UNKNOWN "$d"
d=$(fresh o-noname "$opt_counter"); set_evm "$d" '{"target":"cancun","optimizer":{"enabled":true,"runs":200}}'
expect opt-unnamed-profile PROFILE_UNKNOWN "$d"
d=$(fresh o-bool "$opt_counter"); set_evm "$d" '{"target":"cancun","optimizer":true}'
expect opt-optimizer-true PROFILE_UNKNOWN "$d"
d=$(fresh d-named "$counter"); set_evm "$d" '{"target":"cancun","optimizer":false,"profile":"default"}'
expect default-with-extra-field PROFILE_UNKNOWN "$d"
d=$(fresh d-relabel "$counter"); set_evm "$d" "$optimized_evm"
expect default-bytes-relabelled-optimized PROFILE_RUNTIME_MISMATCH "$d"

# --- Copied data. ----------------------------------------------------------------------------------
# OptLayout decodes every instruction boundary of both 59-byte runtimes up to the final REVERT at
# 0x3a, and none is CODECOPY: there is no data section, so the copied-data mutant does not apply.
for d in "$opt_counter" "$opt_add_two"; do
  n=$(($(sed 's/^0x//' "$d/runtime.hex" | tr -d '\n' | wc -c) / 2))
  [[ $n == 59 ]] || flunk "copied-data: $d runtime is $n bytes, not 59"
done
queue_line 0 "n/a  copied-data: the optimized counter and add_two runtimes have no data section (no CODECOPY; OptLayout decodes all 59 bytes as code), so no copied-data mutant applies"

# --- Profiles without a theorem fail explicitly. -------------------------------------------------
if ((schema4)); then
  echo '{}' >"$work/record.json"
  d=$(fresh o-pool "$pool"); set_evm "$d" "$optimized_evm"
  expect opt-pool PROFILE_NOT_PROVED "$d"
  d=$(fresh o-token "$token"); set_evm "$d" "$optimized_evm"
  expect_check opt-token PROFILE_NOT_PROVED "$d" --deployment "$work/record.json"
  d=$(fresh o-token_alt "$token_alt"); set_evm "$d" "$optimized_evm"
  expect_check opt-token_alt PROFILE_NOT_PROVED "$d" --deployment "$work/record.json"
  sp=$(fresh s-pool "$pool"); st=$(fresh s-token "$token"); sa=$(fresh s-token_alt "$token_alt")
  for d in "$sp" "$st" "$sa"; do set_evm "$d" "$optimized_evm"; done
  expect_check opt-swap PROFILE_NOT_PROVED --swap "$sp" "$st" "$sa" \
    --pool-addr 0x1111111111111111111111111111111111111111 \
    --token-x-addr 0x2222222222222222222222222222222222222222 \
    --token-y-addr 0x3333333333333333333333333333333333333333
  expect_check opt-swap-pool-only PROFILE_NOT_PROVED --swap "$sp" "$token" "$token_alt" \
    --pool-addr 0x1111111111111111111111111111111111111111 \
    --token-x-addr 0x2222222222222222222222222222222222222222 \
    --token-y-addr 0x3333333333333333333333333333333333333333
  expect_check opt-swap-token-only PROFILE_NOT_PROVED --swap "$pool" "$st" "$token_alt" \
    --pool-addr 0x1111111111111111111111111111111111111111 \
    --token-x-addr 0x2222222222222222222222222222222222222222 \
    --token-y-addr 0x3333333333333333333333333333333333333333
else
  queue_line 0 "skip schema 4: pass <pool-dir> <token-dir> <token_alt-dir> to check PROFILE_NOT_PROVED"
fi

# --- Positive controls: each unmodified directory binds its own profile's theorem. ---------------
for pair in "$opt_counter:counterOpt_correct:optimized" "$opt_add_two:addTwoOpt_correct:optimized" \
  "$counter:counter_correct:default" "$add_two:addTwo_correct:default"; do
  IFS=: read -r d thm prof <<<"$pair"
  r=$work/report-ok-$thm
  if "$here/check.sh" "$d" --out "$r" >/dev/null 2>&1 &&
    [[ $(jq -r '.theorem + " " + .profile.name' "$r/report.json") == "RattleVerify.Proof.$thm $prof" ]]; then
    pass "$thm: unmodified $prof directory proves"
  else
    flunk "$thm: unmodified $prof directory does not bind RattleVerify.Proof.$thm"
  fi
done

finish_controls
if ((failures)); then echo "$failures control(s) failed" >&2; exit 1; fi
echo "all controls behaved as expected"
