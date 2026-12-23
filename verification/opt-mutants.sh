#!/usr/bin/env bash
# Negative and positive controls for RFC 0025's and RFC 0026's optimized profile.
#
#   verification/opt-mutants.sh <opt-counter-dir> <opt-add_two-dir> <counter-dir> <add_two-dir> \
#     [<pool-dir> <token-dir> <token_alt-dir> [<opt-pool-dir> <opt-token-dir> <opt-token_alt-dir>]]
#
# The first two directories are `--profile optimized` builds, the next two default builds of the
# same crates. The optional three (args 5-7) are default schema 4 builds used to check that
# unproved optimized targets (single-contract pool/token/token_alt) fail with PROFILE_NOT_PROVED,
# relabelled default bytes in --swap and --exchange fail with PROFILE_RUNTIME_MISMATCH, and mixed
# profiles in --swap fail with PROFILE_MISMATCH. The optional final three (args 8-10) are
# real `--profile optimized` schema 4 builds used to verify positive `--swap` binding in both token
# orders, single-contract refusal (PROFILE_NOT_PROVED), cross-profile and mixed profile rejection, and 1-byte mutations in poolOpt/tokenOpt/tokenAltOpt (RUNTIME_NOT_PROVED).
#
# Every mutant is a copy with one change and, unless the mutant is about stale digests, every
# manifest digest recomputed. Each must fail check.sh with the expected named mismatch. Constant
# mutants must also fail to instantiate `OptLayout` in the kernel and show a counterexample in
# `barchan-verify table`. Exit 0 only when every control behaves as expected.
set -euo pipefail

# shellcheck source=verification/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"
usage="usage: opt-mutants.sh <opt-counter-dir> <opt-add_two-dir> <counter-dir> <add_two-dir> [<pool-dir> <token-dir> <token_alt-dir> [<opt-pool-dir> <opt-token-dir> <opt-token_alt-dir>]]"
(($# == 4 || $# == 7 || $# == 10)) || die "$usage"
opt_counter=$(cd "$1" && pwd); opt_add_two=$(cd "$2" && pwd)
counter=$(cd "$3" && pwd); add_two=$(cd "$4" && pwd)
schema4=0
schema4_opt=0
if (($# >= 7)); then
  schema4=1
  pool=$(cd "$5" && pwd); token=$(cd "$6" && pwd); token_alt=$(cd "$7" && pwd)
fi
if (($# == 10)); then
  schema4_opt=1
  opt_pool=$(cd "$8" && pwd); opt_token=$(cd "$9" && pwd); opt_token_alt=$(cd "${10}" && pwd)
fi
optimized_evm='{"target":"cancun","optimizer":{"enabled":true,"runs":200},"profile":"optimized"}'
for d in "$opt_counter" "$opt_add_two"; do
  [[ $(jq -c .evm "$d/build.json") == "$optimized_evm" ]] || die "$d is not an optimized build"
done
for d in "$counter" "$add_two"; do
  [[ $(jq -c .evm "$d/build.json") == '{"target":"cancun","optimizer":false}' ]] || die "$d is not a default build"
done
if ((schema4_opt)); then
  for d in "$opt_pool" "$opt_token" "$opt_token_alt"; do
    [[ $(jq -c .evm "$d/build.json") == "$optimized_evm" ]] || die "$d is not an optimized build"
  done
fi

use_pinned_lean
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
prepared_env=$work/env
"$here/check.sh" --prepare-env "$prepared_env" >"$work/prep.log" 2>&1 || { cat "$work/prep.log" >&2; exit 1; }
verify=$here/.lake/build/bin/barchan-verify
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
# and leave no report. Runs in parallel across $jobs workers with deterministic output order.
expect_check() {
  local name=$1 code=$2
  shift 2
  throttle_controls
  local id=$((++control_seq))
  (
    set -euo pipefail
    local err="" status=0 got=""
    err=$("$here/check.sh" "${check_env_args[@]}" "$@" --out "$work/report-$name" 2>&1 >/dev/null) || status=$?
    got=$(grep -oE '^MISMATCH [A-Z_]+' <<<"$err" | head -1 | cut -d' ' -f2 || true)
    if [[ $status -eq 2 && $got == "$code" && ! -e $work/report-$name ]]; then
      printf 'ok   %s: check.sh exit %s, %s (expected %s)\n' "$name" "$status" "$got" "$code" >"$work/job-$id.out"
      printf '0\n' >"$work/job-$id.fail"
    else
      printf 'FAIL %s: check.sh exit %s, %s (expected %s)\n' "$name" "$status" "${got:-no mismatch}" "$code" >"$work/job-$id.out"
      printf '1\n' >"$work/job-$id.fail"
    fi
  ) &
  control_pids+=($!)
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

# --- A custom crate with counter's exact optimized bytes has no theorem of its own. ---------------
d=$(fresh o-custom "$opt_counter"); mv "$d/counter.yul" "$d/custom_k1.yul"
sed -i 's/counter/custom_k1/g' "$d/mir.txt" "$d/build.json"; reseal "$d"
expect_check opt-custom-crate PROFILE_NOT_PROVED "$d"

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

# --- Schema 4 profile controls: unproved targets refuse explicitly; --swap binds optimized. ------
addr_p=0x1111111111111111111111111111111111111111
addr_x=0x2222222222222222222222222222222222222222
addr_y=0x3333333333333333333333333333333333333333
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
  expect_check opt-exchange-relabelled PROFILE_RUNTIME_MISMATCH --exchange "$sp" "$st" "$sa" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"
  expect_check opt-swap-relabelled-default PROFILE_RUNTIME_MISMATCH --swap "$sp" "$st" "$sa" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"
  expect_check opt-swap-pool-only PROFILE_MISMATCH --swap "$sp" "$token" "$token_alt" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"
  expect_check opt-swap-token-only PROFILE_MISMATCH --swap "$pool" "$st" "$token_alt" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"
  expect_check opt-swap-token_y-only PROFILE_MISMATCH --swap "$pool" "$token" "$sa" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"
else
  queue_line 0 "skip schema 4: pass <pool-dir> <token-dir> <token_alt-dir> to check schema 4 profile controls"
fi

kernel_pid=""
kernel_slot=0
if ((schema4_opt)); then
  # Prepare mutated tokenOpt early and overlap the isolated TokenOptCorrect kernel rejection check
  # with the remaining --swap and single-contract controls; its output is printed in order below.
  d_ot_not=$(fresh ot-not "$opt_token"); patch_byte "$d_ot_not" 3bd 19 15; reseal "$d_ot_not"
  (
    set -euo pipefail
    literal_token_opt() {
      local dst=$1 src=$2 bytes sha
      bytes=$(tr -d '\n' <"$src" | sed 's/^0x//')
      sha=$(printf '%s' "$bytes" | xxd -r -p | sha256sum | cut -d' ' -f1)
      {
        cat <<EOF
/-!
# The optimized \`token\` runtime bytes (RFC 0026)

The runtime of \`token\` compiled with solc 0.8.30, Cancun, optimizer \`{"enabled": true, "runs": 200}\`
(\`barchan build --profile optimized\`). The binder compares a build's whole \`runtime.hex\` against
\`Runtimes.tokenOpt\`.

SHA-256 of the runtime bytes: \`$sha\`.
-/

namespace BarchanVerify.Runtimes

/-- Optimized \`token\` runtime, $((${#bytes} / 2)) bytes. -/
def tokenOpt : List UInt8 := [
EOF
        printf '%s' "$bytes" | sed 's/../0x&, /g; s/, $//' | fold -s -w 96 | sed 's/^/  /; s/ *$//'
        printf ']\n\nend BarchanVerify.Runtimes\n'
      } >"$dst"
    }
    kernel=$work/kernel
    copy_proof_project "$kernel"
    cp "$kernel/BarchanVerify/TokenOptBytes.lean" "$work/TokenOptBytes.orig"
    cp "$kernel/BarchanVerify/Proof/TokenOptDecode.lean" "$work/TokenOptDecode.orig"
    kfail=0
    : >"$work/kernel-check.out"
    if "$verify" token-opt-decode-facts "$opt_token/runtime.hex" | cmp -s - "$work/TokenOptDecode.orig"; then
      echo "ok   token-opt-decode-facts: reproduces unmodified TokenOptDecode.lean" >>"$work/kernel-check.out"
    else
      echo "FAIL token-opt-decode-facts: does not reproduce TokenOptDecode.lean" >>"$work/kernel-check.out"
      kfail=$((kfail + 1))
    fi
    literal_token_opt "$kernel/BarchanVerify/TokenOptBytes.lean" "$d_ot_not/runtime.hex"
    "$verify" token-opt-decode-facts "$d_ot_not/runtime.hex" >"$kernel/BarchanVerify/Proof/TokenOptDecode.lean"
    if (cd "$kernel" && LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" lake build BarchanVerify.Proof.TokenOptCorrect >"$work/kernel-mut.log" 2>&1); then
      echo "FAIL kernel-tokenOpt-mutated: KERNEL ACCEPTED mutated NOT at 0x3bd" >>"$work/kernel-check.out"
      kfail=$((kfail + 1))
    elif at=$(grep -oE 'error: BarchanVerify/Proof/TokenOpt[A-Za-z]*\.lean:[0-9]+' "$work/kernel-mut.log"); then
      echo "ok   kernel-tokenOpt-mutated: kernel rejects mutated NOT at 0x3bd (${at%%$'\n'*})" >>"$work/kernel-check.out"
    else
      echo "FAIL kernel-tokenOpt-mutated: the build failed without an error in a proof about these bytes" >>"$work/kernel-check.out"
      cat "$work/kernel-mut.log" >&2
      kfail=$((kfail + 1))
    fi
    cp "$work/TokenOptBytes.orig" "$kernel/BarchanVerify/TokenOptBytes.lean"
    cp "$work/TokenOptDecode.orig" "$kernel/BarchanVerify/Proof/TokenOptDecode.lean"
    if (cd "$kernel" && LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" lake build BarchanVerify.Proof.TokenOptCorrect >"$work/kernel-restore.log" 2>&1); then
      echo "ok   kernel-tokenOpt-restored: unmodified TokenOptCorrect builds cleanly" >>"$work/kernel-check.out"
    else
      echo "FAIL kernel-tokenOpt-restored: unmodified TokenOptCorrect failed to rebuild" >>"$work/kernel-check.out"
      kfail=$((kfail + 1))
    fi
    printf '%s\n' "$kfail" >"$work/kernel-check.fail"
  ) &
  kernel_pid=$!

  # Positive controls: real optimized triple in both token orders.
  throttle_controls
  id=$((++control_seq))
  (
    set -euo pipefail
    r_opt_ab=$work/report-opt-swap-ab
    if "$here/check.sh" "${check_env_args[@]}" --swap "$opt_pool" "$opt_token" "$opt_token_alt" \
        --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y" \
        --out "$r_opt_ab" >/dev/null 2>&1 &&
      jq -e '
        .result == "proved" and
        .kind == "swap" and
        .profile.name == "optimized" and
        .theorem == "BarchanVerify.Proof.SwapSettlementOpt.swapXForY_opt_settlement_token_tokenAlt" and
        (.theorems | length) == 10 and
        .contracts.pool.runtime_bytes == 4040 and
        .contracts.token_x.runtime_bytes == 1285 and
        .contracts.token_y.runtime_bytes == 1286
      ' "$r_opt_ab/report.json" >/dev/null 2>&1; then
      printf 'ok   opt-swap-positive (opt-pool, opt-token, opt-token_alt): check.sh --swap proves optimized settlement\n' >"$work/job-$id.out"
      printf '0\n' >"$work/job-$id.fail"
    else
      printf 'FAIL opt-swap-positive (opt-pool, opt-token, opt-token_alt): check.sh --swap did not produce valid optimized report\n' >"$work/job-$id.out"
      printf '1\n' >"$work/job-$id.fail"
    fi
  ) &
  control_pids+=($!)

  throttle_controls
  id=$((++control_seq))
  (
    set -euo pipefail
    r_opt_ba=$work/report-opt-swap-ba
    if "$here/check.sh" "${check_env_args[@]}" --swap "$opt_pool" "$opt_token_alt" "$opt_token" \
        --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y" \
        --out "$r_opt_ba" >/dev/null 2>&1 &&
      jq -e '
        .result == "proved" and
        .kind == "swap" and
        .profile.name == "optimized" and
        .theorem == "BarchanVerify.Proof.SwapSettlementOpt.swapXForY_opt_settlement_tokenAlt_token" and
        (.theorems | length) == 10 and
        .contracts.token_x.crate == "token_alt" and
        .contracts.token_y.crate == "token"
      ' "$r_opt_ba/report.json" >/dev/null 2>&1; then
      printf 'ok   opt-swap-positive (opt-pool, opt-token_alt, opt-token): check.sh --swap proves optimized settlement\n' >"$work/job-$id.out"
      printf '0\n' >"$work/job-$id.fail"
    else
      printf 'FAIL opt-swap-positive (opt-pool, opt-token_alt, opt-token): check.sh --swap did not produce valid optimized report\n' >"$work/job-$id.out"
      printf '1\n' >"$work/job-$id.fail"
    fi
  ) &
  control_pids+=($!)

  # Real optimized artifacts still refuse single-contract checks. exchange-mutants.sh covers --exchange.
  expect_check real-opt-pool-single PROFILE_NOT_PROVED "$opt_pool"
  expect_check real-opt-token-single PROFILE_NOT_PROVED "$opt_token" --deployment "$work/record.json"
  expect_check real-opt-token_alt-single PROFILE_NOT_PROVED "$opt_token_alt" --deployment "$work/record.json"
  expect_check real-mixed-exchange PROFILE_MISMATCH --exchange "$opt_pool" "$token" "$opt_token_alt" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"

  # Mixed real default + real optimized profiles in --swap -> PROFILE_MISMATCH.
  expect_check real-mixed-opt-pool PROFILE_MISMATCH --swap "$opt_pool" "$token" "$token_alt" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"
  expect_check real-mixed-opt-token PROFILE_MISMATCH --swap "$pool" "$opt_token" "$token_alt" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"
  expect_check real-mixed-opt-token_alt PROFILE_MISMATCH --swap "$pool" "$token" "$opt_token_alt" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"

  # Cross-profile runtime bytes under resealed optimized manifest -> PROFILE_RUNTIME_MISMATCH.
  d=$(fresh op-def-bytes "$opt_pool"); cp "$pool/runtime.hex" "$d/"; reseal "$d"
  expect_check opt-pool-default-bytes PROFILE_RUNTIME_MISMATCH --swap "$d" "$opt_token" "$opt_token_alt" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"
  d=$(fresh ot-def-bytes "$opt_token"); cp "$token/runtime.hex" "$d/"; reseal "$d"
  expect_check opt-token-default-bytes PROFILE_RUNTIME_MISMATCH --swap "$opt_pool" "$d" "$opt_token_alt" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"

  # 1-byte mutations in real optimized runtimes (resealed) -> RUNTIME_NOT_PROVED.
  d=$(fresh op-addmod0 "$opt_pool"); patch_byte "$d" 8d4 08 01; reseal "$d"
  expect_check opt-pool-mut-addmod-mulzero RUNTIME_NOT_PROVED --swap "$d" "$opt_token" "$opt_token_alt" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"
  d=$(fresh op-addmod1 "$opt_pool"); patch_byte "$d" a0f 08 01; reseal "$d"
  expect_check opt-pool-mut-addmod-muladd RUNTIME_NOT_PROVED --swap "$d" "$opt_token" "$opt_token_alt" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"
  d=$(fresh op-topic "$opt_pool"); patch_byte "$d" fa8 cc cd; reseal "$d"
  expect_check opt-pool-mut-swap-topic RUNTIME_NOT_PROVED --swap "$d" "$opt_token" "$opt_token_alt" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"
  expect_check opt-token-mut-not RUNTIME_NOT_PROVED --swap "$opt_pool" "$d_ot_not" "$opt_token_alt" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"
  d=$(fresh ot-topic "$opt_token"); patch_byte "$d" 4e5 dd de; reseal "$d"
  expect_check opt-token-mut-transfer-topic RUNTIME_NOT_PROVED --swap "$opt_pool" "$d" "$opt_token_alt" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"
  d=$(fresh oa-not "$opt_token_alt"); patch_byte "$d" 3be 19 15; reseal "$d"
  expect_check opt-token_alt-mut-not RUNTIME_NOT_PROVED --swap "$opt_pool" "$opt_token" "$d" \
    --pool-addr "$addr_p" --token-x-addr "$addr_x" --token-y-addr "$addr_y"

  # Reserve output slot in original order for the overlapped isolated TokenOptCorrect kernel check.
  kernel_slot=$((++control_seq))
else
  queue_line 0 "skip optimized schema 4: pass <opt-pool-dir> <opt-token-dir> <opt-token_alt-dir> to test optimized --swap controls"
fi

# --- Positive controls: each unmodified directory binds its own profile's theorem. ---------------
for pair in "$opt_counter:counterOpt_correct:optimized" "$opt_add_two:addTwoOpt_correct:optimized" \
  "$counter:counter_correct:default" "$add_two:addTwo_correct:default"; do
  IFS=: read -r d thm prof <<<"$pair"
  throttle_controls
  id=$((++control_seq))
  (
    set -euo pipefail
    r=$work/report-ok-$thm
    if "$here/check.sh" "${check_env_args[@]}" "$d" --out "$r" >/dev/null 2>&1 &&
      [[ $(jq -r '.theorem + " " + .profile.name' "$r/report.json") == "BarchanVerify.Proof.$thm $prof" ]]; then
      printf 'ok   %s: unmodified %s directory proves\n' "$thm" "$prof" >"$work/job-$id.out"
      printf '0\n' >"$work/job-$id.fail"
    else
      printf 'FAIL %s: unmodified %s directory does not bind BarchanVerify.Proof.%s\n' "$thm" "$prof" "$thm" >"$work/job-$id.out"
      printf '1\n' >"$work/job-$id.fail"
    fi
  ) &
  control_pids+=($!)
done

if [[ -n $kernel_pid ]]; then
  wait "$kernel_pid" || true
  if [[ -f $work/kernel-check.out && -f $work/kernel-check.fail ]]; then
    mv "$work/kernel-check.out" "$work/job-$kernel_slot.out"
    mv "$work/kernel-check.fail" "$work/job-$kernel_slot.fail"
  fi
fi

finish_controls
if ((failures)); then echo "$failures control(s) failed" >&2; exit 1; fi
echo "all controls behaved as expected"
