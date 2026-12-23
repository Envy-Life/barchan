# shellcheck shell=bash disable=SC2154 # work, prepared_env, verify and here come from the sourcing script.
# Negative-control helpers shared by mutants.sh and opt-mutants.sh. Source after lib.sh, with `work` (a scratch
# directory), `prepared_env` (from check.sh --prepare-env), `verify` (the built barchan-verify) and `failures=0` set.

lean_path=$(project_lean_path)
check_env_args=(--prepared-env "$prepared_env")
jobs=${RATTLE_JOBS:-6}
control_seq=0
control_printed=0
control_pids=()
tmpl_seq=0
tmpl_pids=()

# Replace the byte at `offset` (hex) of `file` (default runtime.hex), which must currently be `old`.
patch_byte() {
  local d=$1 offset=$2 old=$3 new=$4 file=${5:-runtime.hex} hex
  hex=$(sed 's/^0x//' "$d/$file" | tr -d '\n')
  local i=$((16#$offset * 2))
  [[ ${hex:i:2} == "$old" ]] || { echo "patch_byte: $file byte 0x$offset is ${hex:i:2}, not $old" >&2; exit 1; }
  printf '0x%s%s%s\n' "${hex:0:i}" "$new" "${hex:i+2}" >"$d/$file"
}

layout_module() {
  case $1 in
    Layout) echo BarchanVerify.Proof.Layout ;;
    OptLayout) echo BarchanVerify.Proof.OptCorrect ;;
    StoredLayout|CallerLayout) echo BarchanVerify.Proof.StatefulLayout ;;
    *) echo BarchanVerify ;;
  esac
}

# What the kernel says of `<layout> mutant <param>` for this runtime: `accepts`, `rejects`, or why Lean gave no answer.
kernel_verdict() {
  local d=$1 layout=$2 param=$3 bytes mod log
  bytes=$(sed 's/^0x//' "$d/runtime.hex" | tr -d '\n' | sed -E 's/(..)/0x\1, /g; s/, $//')
  mod=$(layout_module "$layout")
  if log=$(printf 'import %s\nopen BarchanVerify Proof\nset_option maxRecDepth 100000\ndef mutant : List UInt8 := [%s]\ntheorem t : %s mutant %s := by constructor <;> decide\n' \
    "$mod" "$bytes" "$layout" "$param" | (cd "$here" && LEAN_PATH="$lean_path" lean --stdin 2>&1)); then
    echo accepts
  elif grep -q 'Tactic .decide. proved that the proposition' <<<"$log"; then
    echo rejects
  else
    echo "gives no answer: $(head -c 300 <<<"$log" | tr '\n' ' ')"
  fi
}

# The first case where the model disagrees with the reference: the input fields, then model and
# spec as the last two tab-separated fields.
counterexample() {
  "$verify" "$2" "$(tr -d '\n' <"$1/runtime.hex")" "$3" | awk -F'\t' '$(NF-1) != $NF && !seen { print; seen = 1 }'
}

# Wait until fewer than $jobs background control jobs are active.
throttle_controls() {
  while ((${#control_pids[@]} >= jobs)); do
    local -a still=()
    local pid
    for pid in "${control_pids[@]}"; do
      if kill -0 "$pid" 2>/dev/null; then still+=("$pid"); else wait "$pid" || true; fi
    done
    control_pids=("${still[@]}")
    if ((${#control_pids[@]} >= jobs)); then
      wait "${control_pids[0]}" || true
      control_pids=("${control_pids[@]:1}")
    fi
  done
}

# Queue one completed output line so finish_controls prints every control in exact original order.
queue_line() {
  local fail=$1 line=$2 id=$((++control_seq))
  printf '%s\n' "$line" >"$work/job-$id.out"
  printf '%s\n' "$fail" >"$work/job-$id.fail"
}

# Queue an asynchronous kernel_verdict check, which must be `rejects`, with its own pass/fail line (used by expect_kernel).
queue_kernel_rejects() {
  local name=$1 d=$2 layout=$3 param=$4
  throttle_controls
  local id=$((++control_seq))
  (
    set -euo pipefail
    local verdict
    verdict=$(kernel_verdict "$d" "$layout" "$param")
    if [[ $verdict == rejects ]]; then
      printf 'ok   %s: kernel rejects %s %s\n' "$name" "$layout" "$param" >"$work/job-$id.out"
      printf '0\n' >"$work/job-$id.fail"
    else
      printf 'FAIL %s: kernel %s (%s %s)\n' "$name" "$verdict" "$layout" "$param" >"$work/job-$id.out"
      printf '1\n' >"$work/job-$id.fail"
    fi
  ) &
  control_pids+=($!)
}

# expect <name> <expected-code> <dir> [k]
# expect <name> <expected-code> <dir> <layout> <lean-param> <table-cmd> <table-param>
# With a layout (a bare k means `Layout k` and `table k`), the kernel must reject the runtime and
# the model must show a counterexample against the reference. Controls run concurrently on up to $jobs workers.
expect() {
  local name=$1 code=$2 d=$3 layout=${4:-} param=${5:-} tcmd=${6:-} tparam=${7:-}
  if [[ -n $layout && -z $param ]]; then param=$layout; layout=Layout; tcmd=table; tparam=$param; fi
  throttle_controls
  local id=$((++control_seq))
  (
    set -euo pipefail
    local err="" status=0 got=""
    err=$("$here/check.sh" "${check_env_args[@]}" "$d" --out "$work/report-$name" 2>&1 >/dev/null) || status=$?
    got=$(grep -oE '^MISMATCH [A-Z_]+' <<<"$err" | head -1 | cut -d' ' -f2 || true)
    local line="$name: check.sh exit $status, $got (expected $code)"
    local ok=1
    [[ $status -eq 2 && $got == "$code" && ! -e $work/report-$name ]] || ok=0
    if [[ -n $layout ]]; then
      local verdict cx
      verdict=$(kernel_verdict "$d" "$layout" "$param")
      line+="; kernel $verdict $layout"
      [[ $verdict == rejects ]] || ok=0
      cx=$(counterexample "$d" "$tcmd" "$tparam")
      if [[ -n $cx ]]; then
        local -a f
        IFS=$'\t' read -r -a f <<<"$cx"
        local n=${#f[@]}
        local cd=${f[n-3]}
        line+="; counterexample ${f[*]:0:n-3} calldata=${cd:0:12}…${cd: -4} model '${f[n-2]}' vs spec '${f[n-1]}'"
      else
        line+="; NO COUNTEREXAMPLE"; ok=0
      fi
    fi
    if ((ok)); then
      printf 'ok   %s\n' "$line" >"$work/job-$id.out"
      printf '0\n' >"$work/job-$id.fail"
    else
      printf 'FAIL %s\n' "$line" >"$work/job-$id.out"
      printf '1\n' >"$work/job-$id.fail"
    fi
  ) &
  control_pids+=($!)
}

# Wait for all pending control jobs, print every queued line in original order, and tally failures.
finish_controls() {
  local pid i fail
  if ((${#control_pids[@]})); then
    for pid in "${control_pids[@]}"; do wait "$pid" || true; done
    control_pids=()
  fi
  for ((i = control_printed + 1; i <= control_seq; i++)); do
    if [[ ! -f $work/job-$i.out || ! -s $work/job-$i.fail ]]; then
      echo "FAIL control job $i did not complete"
      failures=$((failures + 1))
      continue
    fi
    cat "$work/job-$i.out"
    fail=$(<"$work/job-$i.fail")
    failures=$((failures + fail))
  done
  control_printed=$control_seq
}

fresh() { rm -rf "${work:?}/${1:?}"; cp -r "$2" "$work/$1"; echo "$work/$1"; }

# Queue a template acceptance or cross-profile rejection check in parallel (bounded by $jobs). A template must accept
# the unmodified runtimes, so that a rejection of a mutant is about its bytes.
#   queue_template accept <dir> <layout> <param>
#   queue_template reject <dir> <layout> <param>
queue_template() {
  local kind=$1 d=$2 layout=$3 param=$4
  while ((${#tmpl_pids[@]} >= jobs)); do
    wait "${tmpl_pids[0]}" || true
    tmpl_pids=("${tmpl_pids[@]:1}")
  done
  local id=$((++tmpl_seq))
  local res=$work/tmpl-$id
  (
    verdict=$(kernel_verdict "$d" "$layout" "$param")
    if [[ $verdict == "${kind}s" ]]; then
      : >"$res"
    else
      echo "error: the kernel $verdict for $layout $param and $d, expected ${kind}s" >"$res"
    fi
  ) &
  tmpl_pids+=($!)
}

# Wait for all queued template checks and fail deterministically on the first error in queue order.
wait_templates() {
  local pid i res
  if ((${#tmpl_pids[@]})); then
    for pid in "${tmpl_pids[@]}"; do wait "$pid" || true; done
    tmpl_pids=()
  fi
  for ((i = 1; i <= tmpl_seq; i++)); do
    res=$work/tmpl-$i
    if [[ ! -f $res ]]; then
      die "template check $i did not complete"
    elif [[ -s $res ]]; then
      cat "$res" >&2
      exit 1
    fi
  done
  tmpl_seq=0
}
