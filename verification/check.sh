#!/usr/bin/env bash
# Bind an artifact directory to a kernel-checked runtime theorem: the RFC 0001 addition runtimes
# (RFC 0005), the Wave 1 storage and caller contracts with their creation code, RFC 0007's token
# and token_alt (RFC 0008 / RFC 0024), RFC 0018/0024's pool runtime and creation code, RFC 0020's
# three-contract swap settlement (--swap), the full three-contract exchange lifecycle (--exchange;
# RFC 0024 for default builds, RFC 0033 for optimized ones), or RFC 0033's vault with its asset
# (--vault). The three builds given to --swap or --exchange must share one profile:
#
#   verification/check.sh <artifact-dir> [--deployment <record.json>] [--out <new-report-dir>] [--clean]
#   verification/check.sh --swap POOL_DIR TOKEN_X_DIR TOKEN_Y_DIR \
#     --pool-addr ADDR --token-x-addr ADDR --token-y-addr ADDR [--clean] [--out DIR]
#   verification/check.sh --exchange POOL_DIR TOKEN_X_DIR TOKEN_Y_DIR \
#     --pool-addr ADDR --token-x-addr ADDR --token-y-addr ADDR [--clean] [--out DIR]
#   verification/check.sh --vault VAULT_DIR TOKEN_DIR --vault-addr ADDR --token-addr ADDR \
#     [--clean] [--out DIR]
#   verification/check.sh --prepare-env <env-dir> [--clean]
#   verification/check.sh --prepared-env <env-dir> <normal-args...>
#
# A token build needs `--deployment`: the record `barchan test --record` wrote for these exact
# artifacts. Every step of it must agree with the model and the specification (replay.sh), or the
# check stops with DEPLOYMENT_MISMATCH.
#
# Exit 0 writes a report. Exit 2 is a named mismatch (`MISMATCH <CODE>: ...` on stderr) and
# exit 1 a usage or environment error; neither leaves a new report. Never runs Bazel and never writes
# inside any artifact directory. `--clean` rebuilds the proof project from scratch.
set -euo pipefail

# shellcheck source=verification/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

mode="" # swap, exchange or vault for a check of several contracts
pool_addr=""
token_x_addr=""
token_y_addr=""
vault_addr=""
token_addr=""
out=""
deployment=""
clean=0
prepare_env=""
prepared_env=""
pos_args=()
while (($#)); do
  case "$1" in
    --swap | --exchange | --vault)
      [[ -z $mode || $1 == "--$mode" ]] || die "--swap, --exchange and --vault cannot be combined"
      mode=${1#--}; shift ;;
    --pool-addr) pool_addr=${2:?--pool-addr needs an address}; shift 2 ;;
    --token-x-addr) token_x_addr=${2:?--token-x-addr needs an address}; shift 2 ;;
    --token-y-addr) token_y_addr=${2:?--token-y-addr needs an address}; shift 2 ;;
    --vault-addr) vault_addr=${2:?--vault-addr needs an address}; shift 2 ;;
    --token-addr) token_addr=${2:?--token-addr needs an address}; shift 2 ;;
    --out) out=${2:?--out needs a directory}; shift 2 ;;
    --deployment) deployment=$(realpath -- "${2:?--deployment needs a record}"); shift 2 ;;
    --clean) clean=1; shift ;;
    --prepare-env) prepare_env=$(realpath -m -- "${2:?--prepare-env needs a directory}"); shift 2 ;;
    --prepared-env) prepared_env=$(realpath -- "${2:?--prepared-env needs a directory}"); shift 2 ;;
    -*) die "unknown option $1" ;;
    *) pos_args+=("$1"); shift ;;
  esac
done

[[ -z $prepare_env || -z $prepared_env ]] || die "--prepare-env and --prepared-env cannot be combined"
((!(clean && ${#prepared_env} > 0))) || die "--clean cannot be combined with --prepared-env"
[[ $mode == vault ]] || [[ -z $vault_addr && -z $token_addr ]] || die "--vault-addr and --token-addr require --vault"
[[ $mode != vault ]] || [[ -z $pool_addr && -z $token_x_addr && -z $token_y_addr ]] ||
  die "--pool-addr, --token-x-addr and --token-y-addr require --swap or --exchange"

artifacts=""
# The contracts of a multi-contract mode, in the binder's argument order: role, directory and address.
roles=()
role_dirs=()
role_addrs=()
if [[ -n $prepare_env ]]; then
  ((${#pos_args[@]} == 0)) &&
    [[ -z $mode && -z $deployment && -z $out && -z $pool_addr && -z $token_x_addr && -z $token_y_addr ]] ||
    die "usage: verification/check.sh --prepare-env <env-dir> [--clean]"
elif [[ -n $mode ]]; then
  [[ -z $deployment ]] || die "--deployment does not apply to --$mode"
  if [[ $mode == vault ]]; then
    ((${#pos_args[@]} == 2)) ||
      die "usage: verification/check.sh --vault VAULT_DIR TOKEN_DIR --vault-addr ADDR --token-addr ADDR [--clean] [--out DIR]"
    [[ -n $vault_addr && -n $token_addr ]] || die "--vault needs --vault-addr and --token-addr"
    roles=(vault token)
    role_addrs=("$vault_addr" "$token_addr")
  else
    ((${#pos_args[@]} == 3)) ||
      die "usage: verification/check.sh --$mode POOL_DIR TOKEN_X_DIR TOKEN_Y_DIR --pool-addr ADDR --token-x-addr ADDR --token-y-addr ADDR [--clean] [--out DIR]"
    [[ -n $pool_addr && -n $token_x_addr && -n $token_y_addr ]] ||
      die "--$mode needs --pool-addr, --token-x-addr and --token-y-addr"
    roles=(pool token_x token_y)
    role_addrs=("$pool_addr" "$token_x_addr" "$token_y_addr")
  fi
  for d in "${pos_args[@]}"; do
    [[ -d $d ]] || die "$d is not a directory"
    role_dirs+=("$(cd "$d" && pwd -P)")
  done
else
  [[ -z $pool_addr && -z $token_x_addr && -z $token_y_addr ]] ||
    die "--pool-addr, --token-x-addr and --token-y-addr require --swap or --exchange"
  ((${#pos_args[@]} == 1)) ||
    die "usage: verification/check.sh <artifact-dir> [--deployment <record.json>] [--out <dir>] [--clean]"
  artifacts=${pos_args[0]}
  [[ -d $artifacts ]] || die "$artifacts is not a directory"
  artifacts=$(cd "$artifacts" && pwd -P)
fi

require_tools jq
# A program's own functions have no Rattle proof and no runtime theorem, so refuse it before the proof build.
for d in "$artifacts" "${role_dirs[@]}"; do
  [[ -n $d ]] || continue
  case $(jq -r '.schema?' "$d/build.json" 2>/dev/null) in
    barchan.build/6) mismatch SCHEMA_UNKNOWN "$d holds a program (barchan.build/6): prove it against its specification with verification/spec.sh" ;;
    barchan.build/5) mismatch SCHEMA_UNKNOWN "$d holds a program that an older version of Barchan built (barchan.build/5): build it again" ;;
  esac
done

use_pinned_lean
require_tools sha256sum jq xxd realpath
if [[ -z $prepare_env && -z $mode ]]; then
  # A token build cannot pass without its record, so refuse it before the proof build. A schema 4
  # build is the token's when it lists the token's six selectors; the pool needs no record.
  token_selectors='["0x18160ddd","0x70a08231","0xdd62ed3e","0xa9059cbb","0x095ea7b3","0x23b872dd"]'
  if [[ -z $deployment && $(jq -c 'select(.schema? == "barchan.build/4") | [.endpoints[]?.selector]' \
    "$artifacts/build.json" 2>/dev/null) == "$token_selectors" ]]; then
    die "a token build needs --deployment <record.json>"
  fi
fi

# --- Report location: fresh, and never inside any build directory. ------------------------------
if [[ -z $prepare_env ]]; then
  if [[ -z $out ]] && { [[ ! -w $here ]] || { [[ -e $here/reports && ! -w $here/reports ]]; }; }; then
    die "$here is not writable; pass --out <dir>"
  fi
  if [[ -n $mode ]]; then inputs=("${role_dirs[@]}"); else inputs=("$artifacts"); fi
  [[ -n $out ]] || out=$here/reports/${mode:-$(basename "$artifacts")}-$(date -u +%Y%m%dT%H%M%SZ)-$RANDOM
  for d in "${inputs[@]}"; do out=$(fresh_out "$out" "$d"); done
  mkdir -p "$(dirname "$out")"
fi

work=$(mktemp -d)
stage=""
trap 'rm -rf "$work" ${stage:+"$stage"}' EXIT

# Constructs that add axioms, run unchecked code or skip the kernel. grep exits 1 for no match.
forbidden_re='\bsorry\b|native_decide|bv_decide|(^|[[:space:]])(private[[:space:]]+|protected[[:space:]]+|noncomputable[[:space:]]+)*axiom([[:space:]]|$)|implemented_by|@\[extern|\bunsafe\b|skipKernelTC|debug\.|run_cmd|run_elab|run_meta|addDecl|#eval'

# --- Helpers shared by single-directory, --swap, --exchange and --vault binding. -------------------
digest_dir() {
  local d=$1 dst=$2 entry
  while IFS= read -r -d '' entry; do
    [[ -f $entry && ! -L $entry ]] || mismatch DIGEST_MISMATCH "$(basename "$entry") is not a regular file"
  done < <(find "$d" -mindepth 1 -maxdepth 1 -print0)
  (cd "$d" && find . -mindepth 1 -maxdepth 1 -type f -printf '%f\0' | sort -z | xargs -0 sha256sum --) >"$dst"
}

axioms_of() {
  grep -q "^AXIOMS $1 " "$work/axioms.txt" || die "no axiom audit line for $1"
  grep "^AXIOMS $1 " "$work/axioms.txt" | sed -E 's/^AXIOMS [^ ]+ //'
}

axioms_json() {
  local want
  want=$(printf '%s\n' "$@")
  jq -R -s --arg want "$want" '
    (split("\n") | map(select(test("^AXIOMS [^ ]+ \\[.*\\]$")) | capture("^AXIOMS (?<t>[^ ]+) (?<a>\\[.*\\])$") | {(.t): .a}) | add // {}) as $m |
    ($want | split("\n") | map(select(length > 0))) |
    map(. as $t |
      if ($m | has($t)) then
        {theorem: $t, axioms: ($m[$t] | ltrimstr("[") | rtrimstr("]") | split(", ") | map(select(length > 0)))}
      else
        error("no axiom audit line for " + $t)
      end)
  ' "$work/axioms.txt"
}

model_revision() {
  if git -C "$here" rev-parse HEAD >/dev/null 2>&1; then
    revision=$(git -C "$here" log -1 --format=%H -- . 2>/dev/null || echo unknown)
    [[ -z $(git -C "$here" status --porcelain -- . 2>/dev/null) ]] || revision="$revision+dirty"
  elif [[ -f $repo/REVISION ]]; then
    revision=$(tr -d '\n' <"$repo/REVISION")
  else
    revision=unknown
  fi
}

# Stage report.json and axioms.txt beside $out, claim $out atomically, then publish report.json last:
# it is the success marker.
publish_report() {
  # The audit and replay cover the modules this run started with. AutoProof is compiled against them later.
  require_same_build
  stage=$out.tmp.$$
  mkdir "$stage"
  cp "$work/axioms.txt" "$stage/axioms.txt"
  cp "$1" "$stage/report.json"
  mkdir "$out" 2>/dev/null || mismatch REPORT_EXISTS "$out already exists"
  mv "$stage/axioms.txt" "$out/"
  mv "$stage/report.json" "$out/"
}

# write_report [jq options...] PROGRAM: builds the report from the binding, the options and what every report states,
# then publishes it. Expects `axioms`, the audited axioms of the main theorem.
write_report() {
  model_revision
  jq -n \
    --slurpfile b "$work/binding.json" \
    --arg toolchain "$(cat lean-toolchain)" \
    --arg lean "$lean_version" \
    --arg revision "$revision" \
    --arg axioms "$axioms" \
    --arg leanchecker "$leanchecker_result" \
    --arg environment "$environment" \
    --arg unbound_scope "$unbound_scope" \
    --argjson unbound "$unbound_json" \
    "$@" >"$work/report.json"
  publish_report "$work/report.json"
}

# Definitions for the report programs. `artifact` and `creation` need the options in `artifact_args`.
# shellcheck disable=SC2016 # a jq program
report_defs='
  def list: ltrimstr("[") | rtrimstr("]") | split(", ") | map(select(length > 0));
  def files_map: split("\n") | map(select(length > 0) | {(.[66:]): .[0:64]}) | add;'
# shellcheck disable=SC2016 # a jq program
artifact_defs=$report_defs'
  def artifact: {
    dir: $dir, crate: $b[0].crate, target: $b[0].target, compiler: $b[0].compiler, files: ($sums | files_map),
    runtime_bytes_sha256: $runtime_sha
  };
  def creation: {
    theorem: $b[0].creation_theorem, axioms: ($creation_axioms | list), creation_bytes_sha256: $creation_sha
  };'

# Reads the audit and digests of the bound single artifact into `axioms`, `creation_theorem` and `artifact_args`.
read_artifact() {
  local creation_axioms="" creation_sha=""
  axioms=$(axioms_of "$theorem")
  creation_theorem=$(jq -r '.creation_theorem // empty' "$work/binding.json")
  if [[ -n $creation_theorem ]]; then
    creation_axioms=$(axioms_of "$creation_theorem")
    creation_sha=$(bytes_sha "$artifacts/creation.hex")
  fi
  artifact_args=(--arg dir "$artifacts" --arg runtime_sha "$(bytes_sha "$artifacts/runtime.hex")"
    --arg creation_axioms "$creation_axioms" --arg creation_sha "$creation_sha" --rawfile sums "$work/sha256sums")
}

# RFC 0018/0020/0022/0024: theorems over the model, Spec.Pool, and MIR-to-Yul lowering that no single
# artifact binds. Each must pass the audit; the report lists them apart from the binding.
unbound=(BarchanVerify.Proof.DivMod.divmod_certificate BarchanVerify.Proof.DivMod.certificate_unique
  BarchanVerify.Proof.DivMod.exec_divmod_certificate BarchanVerify.Proof.Pool.swap_admitted
  BarchanVerify.Proof.Pool.accounting BarchanVerify.Proof.Pool.accounting_fresh BarchanVerify.Proof.Pool.final_burn
  BarchanVerify.Proof.Pool.approve_pool_admitted
  BarchanVerify.Evm.xrunFrom_of_runFrom BarchanVerify.Proof.XExec.XHalts.ext_call
  BarchanVerify.Proof.Lowering.add_guard_2var_iff BarchanVerify.Proof.Lowering.sub_guard_2var_iff
  BarchanVerify.Proof.Lowering.mul_guard_2var_iff BarchanVerify.Proof.Lowering.div_rem_guard_iff
  BarchanVerify.Proof.Lowering.add_guard_const_iff BarchanVerify.Proof.Lowering.sub_guard_const_iff
  BarchanVerify.Proof.Lowering.mul_guard_const_iff
  BarchanVerify.Proof.Lowering.lowerFn_eval BarchanVerify.Proof.Lowering.lowerFn_correct
  BarchanVerify.Proof.Lowering.admits_iff_eval_some BarchanVerify.Proof.Lowering.admits_iff_yul_returns
  BarchanVerify.Proof.Lowering.admitted_path_computes_result
  BarchanVerify.Proof.Lowering.inlineHelper_wf BarchanVerify.Proof.Lowering.call_inlining_preserves_mir
  BarchanVerify.Proof.Lowering.call_inlining_preserves
  BarchanVerify.Proof.Lowering.mul_guard_fails_at_256
  BarchanVerify.Proof.Lowering.eager_arm_fails_short_circuit)
unbound_scope="RFC 0018/0020/0022/0024: proved over BarchanVerify.Evm, BarchanVerify.Calls, Spec.Pool, and Proof.Lowering, checked in this run; listed apart from this binding"

# Identity of the binder and every built module. Lake replaces a file it rebuilds, so a changed identity shows a
# concurrent rebuild without hashing anything.
build_identity() {
  find "$binder" .lake/build/lib \( -name '*.olean' -o -path "$binder" \) -printf '%p %D:%i %s %T@ %C@\n' | LC_ALL=C sort
}
require_same_build() {
  [[ $(build_identity) == "$build_id" ]] || die "the proofs were rebuilt during this check; run it again"
}

# --- Proof project: build, audit axioms, replay in the kernel. ----------------------------------
# A run that can write .lake always starts with `lake build`, which decides what is out of date. Two cases reuse an
# environment that `--prepare-env` recorded after a full check: `--prepared-env`, for the control scripts, and a
# read-only installation, which holds one in .lake/prepared-env. Both require the built files to be unchanged.
cd "$here"
binder=.lake/build/bin/barchan-verify
[[ -d .lake || ! -w . ]] || mkdir -p .lake
can_build=0
if [[ -w .lake ]] && { : >>.lake/.check.lock; } 2>/dev/null; then
  exec 9>>.lake/.check.lock
  can_build=1
elif [[ -r .lake/.check.lock ]]; then
  # A shared lock needs only read access, and still waits for the owner of an installation to finish a rebuild.
  exec 9<.lake/.check.lock
fi
lock() {
  if [[ -e /proc/self/fd/9 ]] && command -v flock >/dev/null 2>&1; then flock "$@" 9; fi
}

reuse=$prepared_env
if [[ -z $reuse ]] && ((!can_build)); then
  ((!clean)) && [[ -z $prepare_env ]] || die "$here/.lake is not writable; cannot build the proofs"
  reuse=.lake/prepared-env
  [[ -d $reuse ]] || die "$here/.lake is not writable and holds no prepared environment"
fi
if [[ -n $reuse ]]; then
  # The shared lock is held until exit, so a concurrent `--clean` or rebuild cannot replace `.lake/build`.
  lock -s
  build_id=$(build_identity)
  require_prepared "$reuse"
  cat "$reuse/axioms.txt" >"$work/axioms.txt" # not cp, which keeps an installation's read-only mode
  leanchecker_result="ok: every BarchanVerify module, replayed earlier for this environment"
else
  lock -x
  if ((clean)); then
    rm -rf .lake/build .lake/prepared-env .lake/audit-replayed .lake/audit-axioms.txt .lake/leanchecker-replayed
  fi
  [[ -z $prepare_env ]] || sources=$(sources_digest)
  lake build >"$work/build.log" 2>&1 || { cat "$work/build.log" >&2; mismatch KERNEL_CHECK "lake build failed"; }
  build_id=$(build_identity)
  scan=0
  # -R follows symlinks, as Lake does.
  grep -RnE "$forbidden_re" \
    BarchanVerify BarchanVerify.lean Main.lean ProveMain.lean >"$work/forbidden.txt" || scan=$?
  case $scan in
    0) cat "$work/forbidden.txt" >&2; mismatch AXIOM_FORBIDDEN "the proof sources use a forbidden construct" ;;
    1) ;;
    *) die "could not scan the proof sources" ;;
  esac
  # Replays every declaration of every BarchanVerify module in the kernel, not only the final file. The replay
  # and axiom audit depend only on the built environment (and Audit.lean), so each is recorded against the
  # digest of every .olean file and the Lean version, and skipped when this checkout already checked exactly
  # that environment. `--clean` deletes the records with .lake.
  environment=$(olean_digest)
  audit_key=$(printf '%s\n%s\n' "$environment" "$(sha Audit.lean)" | sha256sum | cut -d' ' -f1)
  audit_stamp=.lake/audit-replayed
  audit_cache=.lake/audit-axioms.txt
  if [[ -f $audit_cache && $(cat "$audit_stamp" 2>/dev/null) == "$audit_key" ]]; then
    cp "$audit_cache" "$work/axioms.txt"
  else
    lake env lean Audit.lean >"$work/axioms.txt" 2>&1 || {
      cat "$work/axioms.txt" >&2; mismatch AXIOM_FORBIDDEN "a final theorem depends on a non-standard axiom"; }
    cp "$work/axioms.txt" "$audit_cache"
    echo "$audit_key" >"$audit_stamp"
  fi
  replayed=.lake/leanchecker-replayed
  if [[ $(cat "$replayed" 2>/dev/null) == "$environment" ]]; then
    leanchecker_result="ok: every BarchanVerify module, replayed earlier for this environment"
  else
    LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}" lake env leanchecker BarchanVerify >"$work/leanchecker.log" 2>&1 || {
      cat "$work/leanchecker.log" >&2; mismatch KERNEL_CHECK "leanchecker rejected the proof environment"; }
    echo "$environment" >"$replayed"
    leanchecker_result="ok: every BarchanVerify module"
  fi
  if [[ -n $prepare_env ]]; then
    [[ $(sources_digest) == "$sources" ]] || die "the proof sources changed during the check; run it again"
  fi
  # Downgrade to a shared lock held until exit: allows concurrent readers while blocking `--clean`. The downgrade is
  # not atomic, so a waiting writer may have rebuilt in between, and a plain `lake build` takes no lock at all.
  lock -s
  require_same_build
fi

unbound_json=$(axioms_json "${unbound[@]}") || die "missing axiom audit line for an unbound theorem"

if [[ -n $prepare_env ]]; then
  mkdir -p "$prepare_env"
  cp "$work/axioms.txt" "$prepare_env/axioms.txt"
  prepared_identity "$sources" "$environment" >"$prepare_env/identity"
  exit 0
fi

# --- Swap (RFC 0020), exchange lifecycle (RFC 0024, RFC 0033) and vault (RFC 0033) modes. -------
if [[ -n $mode ]]; then
  bind_args=()
  : >"$work/dirs.jsonl"
  for i in "${!roles[@]}"; do
    digest_dir "${role_dirs[i]}" "$work/${roles[i]}.sums"
    bind_args+=("${role_dirs[i]}" "$work/${roles[i]}.sums")
    jq -n --arg role "${roles[i]}" --arg dir "${role_dirs[i]}" --rawfile sums "$work/${roles[i]}.sums" \
      "$report_defs"' {($role): {dir: $dir, files: ($sums | files_map)}}' \
      >>"$work/dirs.jsonl"
  done
  report_schema="barchan.$mode-proof/1"
  case $mode in
    vault)
      binder_desc="BarchanVerify.Binder.bindVault: unproved comparison of addresses, EVM.json, abi.json, endpoints, storage plans, creation bytes and runtime bytes across both artifact directories"
      label="vault and its asset" ;;
    exchange)
      binder_desc="BarchanVerify.Binder.bindExchange: unproved comparison of addresses, EVM.json, abi.json, endpoints, storage plans, creation bytes and runtime bytes across all three artifact directories"
      label="3-contract exchange lifecycle" ;;
    swap)
      binder_desc="BarchanVerify.Binder.bindSwap: unproved comparison of addresses, EVM.json, abi.json, endpoints, storage plans and runtime bytes across all three artifact directories"
      label="3-contract swap" ;;
  esac
  "$binder" "bind-$mode" "${bind_args[@]}" "${role_addrs[@]}" >"$work/binding.json"

  theorem=$(jq -r .theorem "$work/binding.json")
  mapfile -t bound_theorems < <(jq -r '.theorems[]' "$work/binding.json")
  ((${#bound_theorems[@]} > 0)) || die "bind-$mode returned no theorems"
  axioms=$(axioms_of "$theorem")
  bound_axioms_json=$(axioms_json "${bound_theorems[@]}") || die "missing axiom audit line for a bound theorem"
  # shellcheck disable=SC2016 # a jq program
  write_report \
    --arg schema "$report_schema" \
    --arg kind "$mode" \
    --slurpfile dirs "$work/dirs.jsonl" \
    --arg binder_desc "$binder_desc" \
    --arg cli_desc "compiled execution of barchan-verify bind-$mode" \
    --argjson theorem_axioms "$bound_axioms_json" \
    "$report_defs"'
    {
      schema: $schema,
      result: "proved",
      kind: $kind,
      profile: { name: $b[0].profile, evm: $b[0].evm },
      theorem: $b[0].theorem,
      theorems: $b[0].theorems,
      axioms: ($axioms | list),
      theorem_axioms: $theorem_axioms,
      kernel_check: {
        lake_build: "ok",
        leanchecker: $leanchecker,
        environment_sha256: $environment,
        axioms: ([$theorem_axioms[].axioms[]] | unique)
      },
      leanchecker: $leanchecker,
      provenance: {
        toolchain: $toolchain,
        lean: $lean,
        model_revision: $revision,
        environment_sha256: $environment
      },
      toolchain: $toolchain,
      lean: $lean,
      model_revision: $revision,
      contracts: ($b[0].contracts * ($dirs | add)),
      hypotheses: $b[0].hypotheses,
      scope: $b[0].scope,
      trust_boundary: [
        $binder_desc,
        $cli_desc,
        "sha256sum for artifact file integrity digests",
        "the BarchanVerify.Evm and BarchanVerify.Multi Cancun-subset multi-contract model as a description of Cancun for these opcodes",
        "source proofs are claimed by each build.json and are not re-checked here"
      ],
      unbound_theorems: {
        scope: $unbound_scope,
        theorems: $unbound
      }
    }'
  statuses=$(jq -r '$ARGS.positional as $r | .contracts as $c | $r | map("\(.)=\($c[.].source_proof.status)") | join(", ")' \
    "$work/binding.json" --args "${roles[@]}")
  echo "proved: $theorem ($label; source proofs claimed $statuses by build.json, not re-checked)"
  echo "report: $out/report.json"
  exit 0
fi

# --- Bind the artifacts. Digests are integrity checks; the binder compares the whole runtime. ---
digest_dir "$artifacts" "$work/sha256sums"
"$binder" bind "$artifacts" "$work/sha256sums" >"$work/binding.json"

theorem=$(jq -r .theorem "$work/binding.json")
kind=$(jq -r .kind "$work/binding.json")
proof_mode=$(jq -r '.proof_mode // "registered"' "$work/binding.json")

# --- Automatic kernel-checked proof (RFC 0026). -------------------------------------------------
if [[ $proof_mode == automatic ]]; then
  [[ -z $deployment ]] || die "--deployment applies only to a token build"
  mapfile -t auto_theorems < <(jq -r '.theorems[]' "$work/binding.json")
  ((${#auto_theorems[@]} > 0)) || die "automatic binding returned no theorems"
  jq -r .auto_proof_source "$work/binding.json" >"$work/AutoProof.lean"
  jq -r .auto_audit_source "$work/binding.json" >"$work/AutoAudit.lean"
  auto_scan=0
  grep -rnE "$forbidden_re" "$work/AutoProof.lean" "$work/AutoAudit.lean" >"$work/auto-forbidden.txt" || auto_scan=$?
  case $auto_scan in
    0) cat "$work/auto-forbidden.txt" >&2; mismatch AXIOM_FORBIDDEN "the generated AutoProof.lean uses a forbidden construct" ;;
    1) ;;
    *) die "could not scan generated AutoProof.lean" ;;
  esac
  lean_path=$(project_lean_path)
  LEAN_PATH="$lean_path" lean -R "$work" -o "$work/AutoProof.olean" "$work/AutoProof.lean" >"$work/autoproof.log" 2>&1 || {
    cat "$work/autoproof.log" >&2
    mismatch KERNEL_CHECK "generated AutoProof.lean failed Lean kernel checking"
  }
  LEAN_PATH="$work:$lean_path" leanchecker AutoProof >"$work/auto-leanchecker.log" 2>&1 &
  lc_pid=$!
  LEAN_PATH="$work:$lean_path" lean "$work/AutoAudit.lean" >"$work/auto-axioms.raw" 2>&1 &
  audit_pid=$!
  lc_rc=0
  audit_rc=0
  wait "$lc_pid" || lc_rc=$?
  wait "$audit_pid" || audit_rc=$?
  if ((lc_rc != 0)); then
    cat "$work/auto-leanchecker.log" >&2
    mismatch KERNEL_CHECK "leanchecker rejected generated AutoProof.olean"
  fi
  if ((audit_rc != 0)); then
    cat "$work/auto-axioms.raw" >&2
    mismatch AXIOM_FORBIDDEN "a generated AutoProof theorem depends on a non-standard axiom"
  fi
  # Rewrite each line of `#print axioms` as Audit.lean prints it, and mark anything else. The list must then name
  # exactly the generated theorems, once each, and only Lean's three standard axioms.
  sed -E "s/^'([^']+)' does not depend on any axioms\$/AXIOMS \1 []/; t
    s/^'([^']+)' depends on axioms: (\[[^]]+\])\$/AXIOMS \1 \2/; t
    s/^/UNEXPECTED /" "$work/auto-axioms.raw" >"$work/auto-axioms.txt"
  standard='(propext|Classical\.choice|Quot\.sound)'
  if ! diff <(printf 'AXIOMS %s\n' "${auto_theorems[@]}" | sort) <(cut -d' ' -f1,2 "$work/auto-axioms.txt" | sort) >&2 ||
    grep -vE "^AXIOMS [^ ]+ \[($standard(, $standard)*)?\]\$" "$work/auto-axioms.txt" >&2; then
    mismatch AXIOM_FORBIDDEN "the axiom audit of the generated AutoProof theorems failed"
  fi
  cat "$work/auto-axioms.txt" >>"$work/axioms.txt"

  auto_axioms_json=$(axioms_json "${auto_theorems[@]}") || die "missing axiom audit line for a generated theorem"
  read_artifact
  leanchecker_result+="; ok: AutoProof.olean"

  # shellcheck disable=SC2016 # a jq program
  write_report "${artifact_args[@]}" --argjson theorem_axioms "$auto_axioms_json" "$artifact_defs"'
    ($b[0].family) as $family |
    {
      schema: "barchan.runtime-proof/1",
      result: "proved",
      proof_mode: "automatic",
      family: $family,
      theorem: $b[0].theorem,
      theorems: $b[0].theorems,
      theorem_axioms: $theorem_axioms,
      lean_mir_term: $b[0].lean_mir_term,
      mir_link: "BarchanVerify.AutoMir.analyze_sound",
      k: $b[0].k,
      kind: $b[0].kind,
      profile: { name: $b[0].profile, evm: $b[0].evm },
      kernel_check: {
        lake_build: "ok",
        leanchecker: $leanchecker,
        environment_sha256: $environment,
        axioms: ([$theorem_axioms[].axioms[]] | unique)
      },
      toolchain: $toolchain,
      lean: $lean,
      model_revision: $revision,
      artifact: artifact,
      source_proof: $b[0].source_proof,
      hypotheses: $b[0].assumptions,
      assumptions: $b[0].assumptions,
      scope: (if $family == "stored-counter" then
        "Automatic kernel-checked RFC 0026 proof over these exact runtime and creation bytes on the BarchanVerify.Evm Cancun-subset model (runTx with fuel 256, create with fuel 8). Proves exact agreement with AutoMir.ofStoredMir on every valid single-frame call (get() and increment(), invalid slot values ≥ 256, nonzero value, malformed calldata), read-only get(), untouched slots k ≠ 0, full rollback on revert, and multi-call sequence preservation of CounterRel. Excludes gas accounting (including EIP-2200 SSTORE stipend), multi-frame execution, checked-to-exported MIR correspondence, and agreement between the model and every EVM implementation."
      elif $family == "pure-u16-piecewise" then
        "Automatic kernel-checked RFC 0026 proof over these exact runtime and creation bytes on the BarchanVerify.Evm Cancun-subset model (runTx with fuel 256, create with fuel 8). Proves exact agreement with AutoMir.ofPureMir derived directly from the operational semantics of the exported piecewise u16 MIR function (including strict overflow/underflow reverts, short-circuit branch evaluation, canonical 36-byte ABI decoding, untouched storage on every slot, and empty logs). Excludes gas accounting, multi-frame execution, checked-to-exported MIR correspondence, and agreement between the model and every EVM implementation."
      else
        "Automatic kernel-checked RFC 0026 proof over these exact runtime bytes on the BarchanVerify.Evm Cancun-subset model (runTx with fuel 256). Proves exact agreement with AutoMir.ofPureMir derived directly from the operational semantics of the exported MIR function (including strict overflow reverts, canonical 36-byte ABI decoding, untouched storage on every slot, and empty logs). Excludes gas accounting, multi-frame execution, checked-to-exported MIR correspondence, and agreement between the model and every EVM implementation."
      end),
      trusted: [
        "BarchanVerify.Binder.parseAutoMir: unproved mapping of mir.txt text to an AutoMir.Func term",
        "BarchanVerify.Binder.selectorOf: Keccak-256 ABI selector derivation checked against build.json and abi.json",
        "compiled execution of the binder (manifest, ABI and digest comparisons)",
        "sha256sum for integrity digests",
        "the BarchanVerify.Evm model as a description of Cancun for these opcodes",
        "profile (evm) is claimed by build.json; automatic proofs verify runtime.hex directly and do not re-run solc",
        "source proof status is claimed by build.json and is not re-checked here"
      ],
      unbound_theorems: { scope: $unbound_scope, theorems: $unbound }
    }
    + (if ($b[0].creation_theorem // "") != "" then {
        creation: creation
      } else {} end)
    + (if $family == "stored-counter" then {
        configuration: { kind: "stored-counter", slot: 0 }
      } else {} end)'
  echo "proved: $theorem${creation_theorem:+ and $creation_theorem} (automatic, family=$(jq -r .family "$work/binding.json"); source proof claimed $(jq -r .source_proof.status "$work/binding.json") by build.json, not re-checked)"
  echo "report: $out/report.json"
  exit 0
fi

# --- A token build: its deployment record must agree with the model and the specification. ----
replay_steps=0
if [[ $kind == token ]]; then
  [[ -f $deployment ]] || die "$deployment is not a file"
  replay_status=0
  "$here/replay.sh" "$artifacts" --record "$deployment" --out "$work/replay" >"$work/replay.log" 2>"$work/replay.err" ||
    replay_status=$?
  case $replay_status in
    0) ;;
    2) grep -q '^MISMATCH DEPLOYMENT_MISMATCH' "$work/replay.err" && { cat "$work/replay.err" >&2; exit 2; }
       # One code per failure: replay's own mismatch line becomes detail under DEPLOYMENT_MISMATCH.
       sed 's/^MISMATCH /replay: /' "$work/replay.err" >&2
       mismatch DEPLOYMENT_MISMATCH "the record disagrees with the proved model and specification" ;;
    *) cat "$work/replay.err" >&2; die "replay.sh failed" ;;
  esac
  replay_steps=$(jq -r .steps "$work/replay/summary.json")
elif [[ -n $deployment ]]; then
  die "--deployment applies only to a token build"
fi
read_artifact

# --- Report: staged, then renamed into place only after every check passed. ---------------------
# shellcheck disable=SC2016 # a jq program
write_report "${artifact_args[@]}" \
  --arg deployment "$deployment" \
  --arg deployment_sha "$([[ -z $deployment ]] || sha "$deployment")" \
  --arg replay_steps "$replay_steps" \
  "$artifact_defs"'
  ($b[0].kind) as $kind |
  {
    schema: "barchan.runtime-proof/1",
    result: "proved",
    theorem: $b[0].theorem,
    mir_link: "BarchanVerify.Proof.mir_agrees",
    k: $b[0].k,
    kind: $kind,
    profile: { name: $b[0].profile, evm: $b[0].evm },
    kernel_check: { lake_build: "ok", leanchecker: $leanchecker, environment_sha256: $environment,
      axioms: ($axioms | list) },
    toolchain: $toolchain,
    lean: $lean,
    model_revision: $revision,
    artifact: artifact,
    source_proof: $b[0].source_proof,
    scope: (if $kind == "token" then
      (if $b[0].crate == "token_alt" then
        { tag: "token_alt ", note: " under rootsAlt = {supply: 7, balances: 3, allowances: 5}", roots: "rootsAlt", pfx: "tokenAlt" }
      else
        { tag: "", note: "", roots: "roots", pfx: "token" }
      end) as $t |
      "These exact \($t.tag)runtime and creation bytes on the BarchanVerify.Evm Cancun-subset model, as single-frame transactions (runTx, create), for any hash function keccak, call value, caller, origin and address\($t.note). \($t.pfx)_create: the creation code with any constructor arguments shorter than 2^255 bytes performs Spec.Token.deploy within 200 instructions: it installs exactly the runtime, writes the supply and the holder balance and emits the issuance Transfer log, or reverts with empty data. \($t.pfx)_step: for storage that represents a ledger L on the account list K (R keccak \($t.roots) K σ L), with every account the call names in K, calldata shorter than 2^256 bytes and Distinct keccak \($t.roots) K, the runtime halts within 2000 instructions with exactly Spec.Token.tx (return or revert data, committed storage, ordered logs); the post-state represents the next ledger on K, and every slot outside the write list of the call is unchanged. \($t.pfx)_conservation and \($t.pfx)_lifecycle: over any finite sequence of such calls under one hash, after deployment on fresh storage, the balance slots of K sum to the deployed supply. Excludes gas, multi-frame execution, account state beyond one storage map, Keccak collision resistance (assumed only through Distinct), the compiler in general, MIR-to-runtime correspondence for the token, and agreement between the model and every EVM implementation beyond the replayed record."
    elif $kind == "pool" then
      "These exact pool creation and runtime bytes on the BarchanVerify.Evm and BarchanVerify.Calls models (one frame that calls out, the environment answering every call). pool_create: within 200 instructions, creation with any arguments shorter than 2^255 bytes installs Runtimes.pool and writes distinct nonzero tokenX and tokenY to slots 0 and 1 without touching other slots or emitting logs, reverting with empty data on nonzero value, wrong argument length, dirty addresses, zero token or duplicate tokens. Views (tokenX, tokenY, reserves, totalShares, sharesOf) and dispatch/value/length reverts: within 200 instructions, views return storage without writes or logs and malformed calls revert. swapXForY, swapYForX (within 2000 instructions) and seed, addLiquidity, removeLiquidity (within 5000 instructions): from storage holding token addresses below 2^160 at slots 0 and 1, reserves and totalShares at most CAP = 2^112 - 1, and distinct mapping slots, each endpoint matches Spec.Pool.step (return/revert data, reserve and share writes, ordered Deposit/Withdraw/Swap logs, and ordered transferFrom/transfer calls). Excludes gas, the bound token runtimes (use check.sh --exchange or --swap to discharge Env against the actual token bytecodes in Multi.lean), reentrancy, Keccak collision resistance, pool_alt, the compiler in general, MIR-to-runtime correspondence, and agreement between the model and every EVM implementation."
    elif $kind == "pure" then
      "These exact runtime bytes on the BarchanVerify.Evm Cancun-subset model: for any call value, any calldata shorter than 2^256 bytes, any caller, origin, address and initial storage, execution from pc 0 with an empty stack and zeroed memory halts within 64 instructions with exactly Spec.spec k, the initial storage and no logs. Excludes gas, creation code, deployment, the compiler in general, checked-to-exported MIR correspondence, and agreement between the model and every EVM implementation."
    else
      "These exact runtime and creation bytes on the BarchanVerify.Evm Cancun-subset model, as one single-frame transaction (runTx): for any call value, any calldata shorter than 2^256 bytes, any caller, origin, address and initial storage, the runtime halts within 64 instructions with exactly the reference effect (" + (if $kind == "caller" then "Spec.callerStep for the bound address: storage unchanged, no logs, origin ignored" else "Spec.stored k: return or revert data and the committed slot 0, every other slot unchanged, no logs" end) + "), and a revert restores the initial storage; the creation code returns exactly these runtime bytes, writes no storage and emits no logs. Excludes gas (including the EIP-2200 SSTORE stipend check), multi-frame execution, deployment transactions and account state beyond one storage map, the compiler in general, checked-to-exported MIR correspondence, and agreement between the model and every EVM implementation."
    end),
    trusted: (
      (if $kind == "token" or $kind == "pool" then [] else [
        "BarchanVerify.Binder.parseAutoMir: unproved mapping of mir.txt text to an AutoMir.Func term"
      ] end) + [
      "BarchanVerify.Binder.Profile.evm, literalFor and theoremFor: the tables tying the manifest\u0027s solc profile and MIR constant to a runtime theorem",
      "compiled execution of the binder (byte and field comparisons)",
      "sha256sum for integrity digests",
      "the BarchanVerify.Evm model as a description of Cancun for these opcodes"
    ] + (if $kind == "token" then [
      "BarchanVerify.Binder.bindToken: unproved comparison of EVM.json, the storage plan and the endpoints with the proved token configuration",
      "replay.sh and barchan-verify replay: compiled comparison of the deployment record with the model and the specification"
    ] elif $kind == "pool" then [
      "BarchanVerify.Binder.bindPool: unproved comparison of EVM.json, the storage plan and the endpoint list with the configuration the pool theorems read"
    ] elif $kind == "pure" then [] else [
      "BarchanVerify.Binder.storedFor and callerFor: the tables tying the MIR constant and the configured address to a runtime theorem",
      "BarchanVerify.Binder.bindWrapped: unproved comparison of EVM.json, endpoints and abi.json with the proved configuration"
    ] end))
  }
  + { unbound_theorems: { scope: $unbound_scope, theorems: $unbound } }
  + (if ($b[0].lean_mir_term // "") != "" then { lean_mir_term: $b[0].lean_mir_term } else {} end)
  + (if $kind == "token" then {
      creation: creation,
      lifecycle_theorems: (if $b[0].crate == "token_alt" then
        ["BarchanVerify.Proof.TokenAltCorrect.tokenAlt_correct", "BarchanVerify.Proof.TokenAltCorrect.tokenAlt_conservation",
         "BarchanVerify.Proof.TokenAltCreate.create_R_alt", "BarchanVerify.Proof.TokenAltCreate.tokenAlt_lifecycle"]
      else
        ["BarchanVerify.Proof.TokenCorrect.token_correct", "BarchanVerify.Proof.TokenStep.token_conservation",
         "BarchanVerify.Proof.TokenCreate.create_R", "BarchanVerify.Proof.TokenCreate.token_lifecycle"]
      end),
      hypotheses: [
        "token_step / tokenAlt_step: 2000 ≤ fuel",
        "token_step / tokenAlt_step: call.calldata.length < 2^256",
        "token_step / tokenAlt_step: Distinct call.keccak roots K (the balance, allowance and supply slots of K are pairwise distinct)",
        "token_step / tokenAlt_step: R call.keccak roots K σ L (storage represents the ledger on K)",
        "token_step / tokenAlt_step: Covered K call (every account the decoded call names is in K)",
        "token_create / tokenAlt_create: 200 ≤ fuel",
        "token_create / tokenAlt_create: args.length < 2^255",
        "token_conservation / tokenAlt_conservation: every call is Admitted (same hash, short calldata, covered) and Inv K L holds initially",
        "token_lifecycle / tokenAlt_lifecycle: fresh storage, zero call value, deployArgs and Ledger.create succeed, holder ∈ K, K has no duplicates"
      ],
      deployment: { record: $deployment, record_sha256: $deployment_sha, replayed_steps: ($replay_steps | tonumber),
        result: "every step agrees with BarchanVerify.Evm and Spec.Token" },
      configuration: { kind: $kind, roots: (if $b[0].crate == "token_alt" then { supply: 7, balances: 3, allowances: 5 } else { supply: 0, balances: 1, allowances: 2 } end) }
    } elif $kind == "pool" then {
      pool_theorems: ["BarchanVerify.Proof.PoolCreate.pool_create",
        "BarchanVerify.Proof.PoolCorrect.swapXForY_correct", "BarchanVerify.Proof.PoolCorrect.swapYForX_correct",
        "BarchanVerify.Proof.PoolCorrect.swapOk_iff_step", "BarchanVerify.Proof.PoolCorrect.swapXForY_refines",
        "BarchanVerify.Proof.PoolCorrect.swapYForX_refines",
        "BarchanVerify.Proof.PoolSeed.seed_correct", "BarchanVerify.Proof.PoolAdd.addLiquidity_correct",
        "BarchanVerify.Proof.PoolRemove.removeLiquidity_correct",
        "BarchanVerify.Proof.PoolViews.tokenX_correct", "BarchanVerify.Proof.PoolViews.tokenY_correct",
        "BarchanVerify.Proof.PoolViews.reserves_correct", "BarchanVerify.Proof.PoolViews.totalShares_correct",
        "BarchanVerify.Proof.PoolViews.sharesOf_correct"],
      hypotheses: [
        "pool_create: 200 ≤ fuel, args.length < 2^255",
        "views & dispatch reverts: 200 ≤ fuel, call.calldata.length < 2^256",
        "swaps & seed: 2000 ≤ fuel; addLiquidity & removeLiquidity: 5000 ≤ fuel",
        "EnvWF env: every code size and every return data length the environment reports is below 2^256",
        "σ(0) = tokenX < 2^160, σ(1) = tokenY < 2^160, σ(2) = rx ≤ CAP, σ(3) = ry ≤ CAP, σ(4) = total ≤ CAP, σ(shareSlot caller) = owned ≤ total, shareSlot caller ∉ {0, 1}",
        "use --exchange to discharge the Env hypotheses against the bound token and token_alt runtimes"
      ],
      creation: creation,
      configuration: { kind: $kind, roots: { tokenX: 0, tokenY: 1, reserveX: 2, reserveY: 3, totalShares: 4, sharesOf: 5 } }
    } elif $kind == "pure" then {} else {
      creation: creation,
      configuration: { kind: $kind, allowed: $b[0].allowed }
    } end)'
echo "proved: $theorem${creation_theorem:+ and $creation_theorem} (k=$(jq -r .k "$work/binding.json"); source proof claimed $(jq -r .source_proof.status "$work/binding.json") by build.json, not re-checked)"
echo "report: $out/report.json"
