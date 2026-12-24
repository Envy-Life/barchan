#!/bin/bash
# End-to-end executable verification for RFC 0023 (developer experience: first contract to Anvil) and the first
# successful edit of RFC 0031.
#
# Usage:
#   scripts/first-contract-check.sh [--out REPORT_DIR] [--keep] [--cold-bazel]
#
# Options:
#   --out REPORT_DIR  Write step logs, summary.txt and timings.json into REPORT_DIR.
#   --keep            Keep the temporary external work directory after exit (prints its path).
#   --cold-bazel      Also run a full isolated Bazel --output_base clean build check (slow).
#   -h, --help        Show this help text.
#
# Exercises every RFC 0023 requirement in fresh external temp directories outside the compiler
# checkout, cleans up all generated packages under rattle/gen/ on exit, and prints a PASS/FAIL
# line and timing summary for every step.
set -euo pipefail

usage() { sed -n '2,/^[^#]/s/^# \{0,1\}//p' "$0"; }

report_dir=""
keep_work=false
cold_bazel=false

while [ $# -gt 0 ]; do
  case $1 in
    --out)
      shift
      [ $# -gt 0 ] || { echo "first-contract-check: --out requires a directory path" >&2; usage >&2; exit 2; }
      report_dir=$1
      ;;
    --out=*)
      report_dir=${1#--out=}
      [ -n "$report_dir" ] || { echo "first-contract-check: --out requires a directory path" >&2; usage >&2; exit 2; }
      ;;
    --keep) keep_work=true ;;
    --cold-bazel) cold_bazel=true ;;
    -h | --help) usage; exit 0 ;;
    *) echo "first-contract-check: unknown option '$1'" >&2; usage >&2; exit 2 ;;
  esac
  shift
done

repo_root=$(cd "$(dirname "$0")/.." && pwd)
setup_script=$repo_root/scripts/setup-toolchain.sh
foundry_script=$repo_root/examples/foundry-first-contract/run.sh

[ -x "$setup_script" ] || { echo "first-contract-check: missing executable $setup_script" >&2; exit 1; }
[ -x "$foundry_script" ] || { echo "first-contract-check: missing executable $foundry_script" >&2; exit 1; }
command -v python3 > /dev/null 2>&1 || { echo "first-contract-check: missing python3" >&2; exit 1; }
command -v cargo > /dev/null 2>&1 || { echo "first-contract-check: missing cargo" >&2; exit 1; }

# Load pinned toolchain environment variables (PATH, BARCHAN_SOLC/BAZEL/ANVIL/FORGE/MODULE).
eval "$("$setup_script" --env)"

# Always run external projects in a fresh directory outside the compiler checkout.
work=$(mktemp -d "${TMPDIR:-/tmp}/barchan-rfc0023.XXXXXX")
case "$work/" in
  "$repo_root/"*)
    echo "first-contract-check: temp work dir $work must be outside checkout $repo_root" >&2
    rm -rf "$work"
    exit 1
    ;;
esac

if [ -n "$report_dir" ]; then
  mkdir -p "$report_dir/logs"
  report_dir=$(cd "$report_dir" && pwd)
  log_dir=$report_dir/logs
else
  mkdir -p "$work/logs"
  log_dir=$work/logs
fi

watch_pid=""
cold_bazel_base=""
run_started_ms=0
current_step_id=""
current_step_label=""
current_step_t0=0
step_active=false

declare -a step_ids=()
declare -a step_labels=()
declare -a step_statuses=()
declare -a step_ms=()
declare -a step_notes=()

# Recorded benchmark timings for the final incremental-vs-clean comparison.
t_one_edit_ms=""
t_unchanged_ms=""
t_clean_staged_ms=""
t_cold_bazel_ms=""

# Milliseconds of a clock that never steps back, as the wall clock can.
now_ms() {
  local uptime
  if read -r uptime _ 2> /dev/null < /proc/uptime && [[ "$uptime" =~ ^([0-9]+)\.([0-9][0-9])$ ]]; then
    printf '%s\n' "$((BASH_REMATCH[1] * 1000 + 10#${BASH_REMATCH[2]} * 10))"
  else
    python3 -I -c 'import time; print(int(time.monotonic() * 1000))'
  fi
}

run_started_ms=$(now_ms)

write_reports() {
  local total_ms=$1
  local summary_text=""
  local i

  summary_text+=$'=== RFC 0023 First-Contract Check Summary ===\n'
  for i in "${!step_ids[@]}"; do
    local note_suffix=""
    if [ -n "${step_notes[$i]}" ]; then
      note_suffix=" (${step_notes[$i]})"
    fi
    summary_text+=$(printf '  %-4s [%7s ms] %-28s %s%s\n' \
      "${step_statuses[$i]}" "${step_ms[$i]}" "${step_ids[$i]}" "${step_labels[$i]}" "$note_suffix")
    summary_text+=$'\n'
  done
  summary_text+=$(printf 'Total elapsed: %s ms' "$total_ms")$'\n'
  if [ -n "$t_one_edit_ms" ] || [ -n "$t_unchanged_ms" ] || [ -n "$t_clean_staged_ms" ]; then
    summary_text+=$'\nBuild timing comparison (first_counter, step 2):\n'
    [ -n "$t_one_edit_ms" ] && summary_text+=$(printf '  one-edit incremental build:  %s ms' "$t_one_edit_ms")$'\n'
    [ -n "$t_unchanged_ms" ] && summary_text+=$(printf '  unchanged rebuild:           %s ms' "$t_unchanged_ms")$'\n'
    [ -n "$t_clean_staged_ms" ] && summary_text+=$(printf '  --clean staged rebuild:      %s ms' "$t_clean_staged_ms")$'\n'
    [ -n "$t_cold_bazel_ms" ] && summary_text+=$(printf '  --clean --bazel-output-base: %s ms' "$t_cold_bazel_ms")$'\n'
  fi

  printf '\n%s' "$summary_text"

  if [ -n "$report_dir" ]; then
    printf '%s' "$summary_text" > "$report_dir/summary.txt"
    local rows_file=$work/timings-rows.tsv
    : > "$rows_file"
    for i in "${!step_ids[@]}"; do
      printf '%s\t%s\t%s\t%s\t%s\n' \
        "${step_ids[$i]}" "${step_labels[$i]}" "${step_statuses[$i]}" "${step_ms[$i]}" "${step_notes[$i]}" \
        >> "$rows_file"
    done
    python3 -I - "$rows_file" "$report_dir/timings.json" "$total_ms" \
      "$t_one_edit_ms" "$t_unchanged_ms" "$t_clean_staged_ms" "$t_cold_bazel_ms" << 'PY'
import json
import sys

rows_file, out_json, total_ms, t_one_edit, t_unchanged, t_clean, t_cold = sys.argv[1:8]
steps = []
with open(rows_file, encoding="utf-8") as f:
    for line in f:
        line = line.rstrip("\n")
        if not line:
            continue
        parts = line.split("\t")
        while len(parts) < 5:
            parts.append("")
        steps.append({
            "id": parts[0],
            "label": parts[1],
            "status": parts[2],
            "elapsed_ms": int(parts[3]),
            "note": parts[4] or None,
        })

def opt_int(val):
    return int(val) if val else None

payload = {
    "total_elapsed_ms": int(total_ms),
    "build_timings_ms": {
        "one_edit_incremental": opt_int(t_one_edit),
        "unchanged_rebuild": opt_int(t_unchanged),
        "clean_staged": opt_int(t_clean),
        "cold_bazel": opt_int(t_cold),
    },
    "steps": steps,
}
with open(out_json, "w", encoding="utf-8") as f:
    json.dump(payload, f, indent=2)
    f.write("\n")
PY
    echo "Report written to: $report_dir (summary.txt, timings.json, logs/)"
  fi
}

# shellcheck disable=SC2329 # invoked by EXIT trap
cleanup() {
  local exit_status=$?
  set +e

  if $step_active; then
    local elapsed_ms
    elapsed_ms=$(( $(now_ms) - current_step_t0 ))
    step_ids+=("$current_step_id")
    step_labels+=("$current_step_label")
    step_statuses+=("FAIL")
    step_ms+=("$elapsed_ms")
    step_notes+=("aborted with exit status $exit_status")
    printf 'FAIL [%7s ms] %-28s %s (exit %s)\n' \
      "$elapsed_ms" "$current_step_id" "$current_step_label" "$exit_status" >&2
    step_active=false
  fi

  if [ -n "$watch_pid" ]; then
    kill "$watch_pid" 2> /dev/null || true
    wait "$watch_pid" 2> /dev/null || true
    watch_pid=""
  fi

  if [ -n "$cold_bazel_base" ] && [ -d "$cold_bazel_base" ] && [ -n "${BARCHAN_BAZEL:-}" ]; then
    (cd "$repo_root/rattle" && "$BARCHAN_BAZEL" --output_base="$cold_bazel_base" shutdown > /dev/null 2>&1) || true
  fi

  local total_ms
  total_ms=$(( $(now_ms) - run_started_ms ))
  if [ "${#step_ids[@]}" -gt 0 ]; then
    write_reports "$total_ms"
  fi

  if $keep_work; then
    echo "Kept temp work directory: $work"
  else
    rm -rf "$work"
  fi

  exit "$exit_status"
}
trap cleanup EXIT

step_start() {
  current_step_id=$1
  current_step_label=$2
  current_step_t0=$(now_ms)
  step_active=true
}

step_pass() {
  local note=${1:-}
  local elapsed_ms
  elapsed_ms=$(( $(now_ms) - current_step_t0 ))
  step_ids+=("$current_step_id")
  step_labels+=("$current_step_label")
  step_statuses+=("PASS")
  step_ms+=("$elapsed_ms")
  step_notes+=("$note")
  step_active=false
  if [ -n "$note" ]; then
    printf 'PASS [%7s ms] %-28s %s (%s)\n' "$elapsed_ms" "$current_step_id" "$current_step_label" "$note"
  else
    printf 'PASS [%7s ms] %-28s %s\n' "$elapsed_ms" "$current_step_id" "$current_step_label"
  fi
}

fail_step() {
  local reason=$1
  local log_hint=${2:-}
  local elapsed_ms
  elapsed_ms=$(( $(now_ms) - current_step_t0 ))
  step_ids+=("$current_step_id")
  step_labels+=("$current_step_label")
  step_statuses+=("FAIL")
  step_ms+=("$elapsed_ms")
  step_notes+=("$reason")
  step_active=false
  printf 'FAIL [%7s ms] %-28s %s — %s\n' "$elapsed_ms" "$current_step_id" "$current_step_label" "$reason" >&2
  if [ -n "$log_hint" ] && [ -f "$log_hint" ]; then
    echo "--- tail of $log_hint ---" >&2
    tail -n 40 "$log_hint" >&2 || true
    echo "--- end ---" >&2
  fi
  exit 1
}

LAST_RC=0
run_capture() {
  local out_file=$1 err_file=$2
  shift 2
  LAST_RC=0
  "$@" > "$out_file" 2> "$err_file" || LAST_RC=$?
}

assert_rc() {
  local want=$1 out_file=$2 err_file=$3
  if [ "$LAST_RC" -ne "$want" ]; then
    local hint=$err_file
    [ -s "$hint" ] || hint=$out_file
    fail_step "expected exit code $want, got $LAST_RC" "$hint"
  fi
}

snapshot_dir_hashes() {
  local dir=$1 out_json=$2
  python3 -I - "$dir" "$out_json" << 'PY'
import hashlib
import json
import os
import sys

root, out_json = sys.argv[1], sys.argv[2]
if not os.path.isdir(root):
    sys.exit(f"missing directory: {root}")
entries = {}
for name in sorted(os.listdir(root)):
    path = os.path.join(root, name)
    if os.path.islink(path) or not os.path.isfile(path):
        sys.exit(f"unexpected non-regular entry in {root}: {name}")
    h = hashlib.sha256()
    with open(path, "rb") as f:
        h.update(f.read())
    entries[name] = h.hexdigest()
if not entries:
    sys.exit(f"artifact directory is empty: {root}")
with open(out_json, "w", encoding="utf-8") as f:
    json.dump(entries, f, indent=2, sort_keys=True)
    f.write("\n")
PY
}

assert_dir_matches_snapshot() {
  local dir=$1 snap_json=$2
  python3 -I - "$dir" "$snap_json" << 'PY'
import hashlib
import json
import os
import sys

root, snap_json = sys.argv[1], sys.argv[2]
with open(snap_json, encoding="utf-8") as f:
    expected = json.load(f)

actual = {}
for name in sorted(os.listdir(root)):
    path = os.path.join(root, name)
    if os.path.islink(path) or not os.path.isfile(path):
        sys.exit(f"unexpected non-regular entry in {root}: {name}")
    h = hashlib.sha256()
    with open(path, "rb") as f:
        h.update(f.read())
    actual[name] = h.hexdigest()

if actual != expected:
    missing = sorted(set(expected) - set(actual))
    extra = sorted(set(actual) - set(expected))
    diff = sorted(k for k in set(expected) & set(actual) if expected[k] != actual[k])
    sys.exit(f"artifact mismatch in {root}: missing={missing}, extra={extra}, changed={diff}")
PY
}

assert_dirs_identical() {
  local dir_a=$1 dir_b=$2
  shift 2
  python3 -I - "$dir_a" "$dir_b" "$@" << 'PY'
import hashlib
import os
import sys

dir_a, dir_b = sys.argv[1], sys.argv[2]
required = sys.argv[3:]

def hash_dir(root):
    if not os.path.isdir(root):
        sys.exit(f"missing directory: {root}")
    out = {}
    for name in sorted(os.listdir(root)):
        path = os.path.join(root, name)
        if os.path.islink(path) or not os.path.isfile(path):
            sys.exit(f"unexpected non-regular entry in {root}: {name}")
        h = hashlib.sha256()
        with open(path, "rb") as f:
            h.update(f.read())
        out[name] = h.hexdigest()
    return out

ha = hash_dir(dir_a)
hb = hash_dir(dir_b)
for req in required:
    if req not in ha:
        sys.exit(f"missing required output {req} in {dir_a}")
if ha != hb:
    missing = sorted(set(ha) - set(hb))
    extra = sorted(set(hb) - set(ha))
    diff = sorted(k for k in set(ha) & set(hb) if ha[k] != hb[k])
    sys.exit(f"directories differ ({dir_a} vs {dir_b}): missing={missing}, extra={extra}, changed={diff}")
PY
}

wait_for_ndjson_lines() {
  local log_file=$1 want_lines=$2 pid=$3 timeout_s=${4:-180}
  python3 -I - "$log_file" "$want_lines" "$pid" "$timeout_s" << 'PY'
import json
import os
import sys
import time

log_file = sys.argv[1]
want = int(sys.argv[2])
pid = int(sys.argv[3])
timeout_s = float(sys.argv[4])
deadline = time.monotonic() + timeout_s

def read_complete_lines():
    if not os.path.exists(log_file):
        return []
    with open(log_file, encoding="utf-8") as f:
        return [ln for ln in f.read().splitlines() if ln.strip()]

def process_gone():
    try:
        with open(f"/proc/{pid}/stat", encoding="utf-8") as sf:
            stat = sf.read()
        idx = stat.rfind(") ")
        if idx != -1 and idx + 2 < len(stat) and stat[idx + 2] == "Z":
            return True
        return False
    except FileNotFoundError:
        return True
    except OSError:
        try:
            os.kill(pid, 0)
            return False
        except OSError:
            return True

while time.monotonic() < deadline:
    lines = read_complete_lines()
    if len(lines) >= want:
        try:
            json.loads(lines[want - 1])
            sys.exit(0)
        except json.JSONDecodeError:
            pass
    if process_gone():
        lines = read_complete_lines()
        if len(lines) >= want:
            try:
                json.loads(lines[want - 1])
                sys.exit(0)
            except json.JSONDecodeError:
                pass
        sys.exit(f"watch process {pid} exited with only {len(lines)} event(s), expected {want}")
    time.sleep(0.05)

sys.exit(f"timed out after {timeout_s}s waiting for watch event #{want} in {log_file}")
PY
}

# ---------------------------------------------------------------------------
# 0. Build barchan binary
# ---------------------------------------------------------------------------
step_start "00-cargo-build" "Build barchan binary (cargo build --locked)"
run_capture "$log_dir/00-cargo-build.out" "$log_dir/00-cargo-build.err" \
  cargo build --locked --manifest-path "$repo_root/Cargo.toml"
assert_rc 0 "$log_dir/00-cargo-build.out" "$log_dir/00-cargo-build.err"
barchan=$repo_root/target/debug/barchan
[ -x "$barchan" ] || fail_step "expected executable $barchan"
step_pass

# ---------------------------------------------------------------------------
# 1. Setup discovery, diagnosis & selective recovery
# ---------------------------------------------------------------------------
step_start "01a-setup-info" "setup-toolchain.sh --info reports prerequisites & pins"
run_capture "$log_dir/01a-setup-info.out" "$log_dir/01a-setup-info.err" "$setup_script" --info
assert_rc 0 "$log_dir/01a-setup-info.out" "$log_dir/01a-setup-info.err"
python3 -I - "$log_dir/01a-setup-info.out" << 'PY' || fail_step "setup --info missing expected text" "$log_dir/01a-setup-info.out"
import sys

text = open(sys.argv[1], encoding="utf-8").read()
for needle in ("Linux x86_64", "solc", "bazel", "foundry", "Rattle"):
    if needle not in text:
        sys.exit(f"setup-toolchain.sh --info missing {needle!r}")
PY
step_pass

step_start "01b-doctor-ok" "barchan doctor --format json passes every check"
run_capture "$log_dir/01b-doctor-ok.json" "$log_dir/01b-doctor-ok.err" "$barchan" doctor --format json
assert_rc 0 "$log_dir/01b-doctor-ok.json" "$log_dir/01b-doctor-ok.err"
python3 -I - "$log_dir/01b-doctor-ok.json" << 'PY' || fail_step "doctor JSON assertion failed" "$log_dir/01b-doctor-ok.json"
import json
import sys

doc = json.load(open(sys.argv[1], encoding="utf-8"))
assert doc["schema"] == "barchan.diagnostic/1", doc["schema"]
assert doc["command"] == "doctor", doc["command"]
assert doc["ok"] is True, doc["ok"]
assert doc["exit_code"] == 0, doc["exit_code"]
checks = doc["result"]["checks"]
assert len(checks) == 9, f"expected 9 checks, got {len(checks)}"
bad = [c for c in checks if not c.get("ok")]
assert not bad, f"failing doctor checks: {bad}"
PY
step_pass

step_start "01c-doctor-missing-solc" "barchan doctor diagnoses missing solc (exit 3)"
run_capture "$log_dir/01c-doctor-missing.json" "$log_dir/01c-doctor-missing.err" \
  "$barchan" doctor --format json --solc /nonexistent/solc
assert_rc 3 "$log_dir/01c-doctor-missing.json" "$log_dir/01c-doctor-missing.err"
python3 -I - "$log_dir/01c-doctor-missing.json" << 'PY' || fail_step "missing_tool assertion failed" "$log_dir/01c-doctor-missing.json"
import json
import sys

doc = json.load(open(sys.argv[1], encoding="utf-8"))
assert doc["schema"] == "barchan.diagnostic/1"
assert doc["ok"] is False
assert doc["exit_code"] == 3
diag = doc["diagnostic"]
assert diag["category"] == "missing_tool", diag["category"]
assert diag["stage"] == "doctor", diag["stage"]
assert "--only solc" in diag["next_action"], diag["next_action"]
PY
step_pass

step_start "01d-doctor-mismatched-solc" "barchan doctor diagnoses mismatched solc 0.8.29 (exit 3)"
fake_solc=$work/fake-solc
cat > "$fake_solc" << 'EOF'
#!/bin/sh
echo "solc, the solidity compiler commandline interface"
echo "Version: 0.8.29+commit.ab55807c.Linux.g++"
EOF
chmod +x "$fake_solc"
run_capture "$log_dir/01d-doctor-mismatch.json" "$log_dir/01d-doctor-mismatch.err" \
  "$barchan" doctor --format json --solc "$fake_solc"
assert_rc 3 "$log_dir/01d-doctor-mismatch.json" "$log_dir/01d-doctor-mismatch.err"
python3 -I - "$log_dir/01d-doctor-mismatch.json" << 'PY' || fail_step "mismatched_tool assertion failed" "$log_dir/01d-doctor-mismatch.json"
import json
import sys

doc = json.load(open(sys.argv[1], encoding="utf-8"))
assert doc["schema"] == "barchan.diagnostic/1"
assert doc["ok"] is False
assert doc["exit_code"] == 3
diag = doc["diagnostic"]
assert diag["category"] == "mismatched_tool", diag["category"]
assert diag["stage"] == "doctor", diag["stage"]
assert "--only solc" in diag["next_action"], diag["next_action"]
PY
step_pass

step_start "01e-selective-recovery" "setup-toolchain.sh --only forge recovers forge without touching other tools"
tc_root=$work/isolated-toolchain
mkdir -p "$tc_root/scripts" "$tc_root/.toolchain/bin" "$tc_root/.toolchain/dl" "$tc_root/rattle" "$tc_root/verification"
cp "$setup_script" "$tc_root/scripts/setup-toolchain.sh"
chmod +x "$tc_root/scripts/setup-toolchain.sh"
cp "$repo_root/rattle/.bazelversion" "$tc_root/rattle/.bazelversion"
cp "$repo_root/rattle/COMPILER_HASH" "$tc_root/rattle/COMPILER_HASH"
cp "$repo_root/verification/lean-toolchain" "$tc_root/verification/lean-toolchain"

for bin_name in solc-0.8.30 bazel anvil forge; do
  [ -x "$repo_root/.toolchain/bin/$bin_name" ] || fail_step "missing $repo_root/.toolchain/bin/$bin_name"
  cp -p "$repo_root/.toolchain/bin/$bin_name" "$tc_root/.toolchain/bin/$bin_name"
done
if [ -x "$repo_root/.toolchain/bin/cast" ]; then
  cp -p "$repo_root/.toolchain/bin/cast" "$tc_root/.toolchain/bin/cast"
fi
if [ -f "$repo_root/.toolchain/dl/foundry-1.5.1.tgz" ]; then
  ln -s "$repo_root/.toolchain/dl/foundry-1.5.1.tgz" "$tc_root/.toolchain/dl/foundry-1.5.1.tgz"
fi

# Corrupt forge in the isolated toolchain copy and confirm doctor detects it.
cat > "$tc_root/.toolchain/bin/forge" << 'EOF'
#!/bin/sh
echo "corrupted forge binary" >&2
exit 1
EOF
chmod +x "$tc_root/.toolchain/bin/forge"

run_capture "$log_dir/01e-doctor-corrupt-forge.json" "$log_dir/01e-doctor-corrupt-forge.err" \
  "$barchan" doctor --format json --forge "$tc_root/.toolchain/bin/forge"
assert_rc 3 "$log_dir/01e-doctor-corrupt-forge.json" "$log_dir/01e-doctor-corrupt-forge.err"

solc_before=$(stat -c '%i|%Y|%y' "$tc_root/.toolchain/bin/solc-0.8.30")
bazel_before=$(stat -c '%i|%Y|%y' "$tc_root/.toolchain/bin/bazel")
anvil_before=$(stat -c '%i|%Y|%y' "$tc_root/.toolchain/bin/anvil")

run_capture "$log_dir/01e-recover-forge.out" "$log_dir/01e-recover-forge.err" \
  "$tc_root/scripts/setup-toolchain.sh" --only forge
assert_rc 0 "$log_dir/01e-recover-forge.out" "$log_dir/01e-recover-forge.err"

run_capture "$log_dir/01e-forge-version.out" "$log_dir/01e-forge-version.err" \
  "$tc_root/.toolchain/bin/forge" --version
assert_rc 0 "$log_dir/01e-forge-version.out" "$log_dir/01e-forge-version.err"

run_capture "$log_dir/01e-doctor-recovered-forge.json" "$log_dir/01e-doctor-recovered-forge.err" \
  "$barchan" doctor --format json --forge "$tc_root/.toolchain/bin/forge"
assert_rc 0 "$log_dir/01e-doctor-recovered-forge.json" "$log_dir/01e-doctor-recovered-forge.err"

solc_after=$(stat -c '%i|%Y|%y' "$tc_root/.toolchain/bin/solc-0.8.30")
bazel_after=$(stat -c '%i|%Y|%y' "$tc_root/.toolchain/bin/bazel")
anvil_after=$(stat -c '%i|%Y|%y' "$tc_root/.toolchain/bin/anvil")

[ "$solc_before" = "$solc_after" ] || fail_step "solc-0.8.30 inode/mtime changed ($solc_before -> $solc_after)"
[ "$bazel_before" = "$bazel_after" ] || fail_step "bazel inode/mtime changed ($bazel_before -> $bazel_after)"
[ "$anvil_before" = "$anvil_after" ] || fail_step "anvil inode/mtime changed ($anvil_before -> $anvil_after)"
step_pass "solc/bazel/anvil inodes & mtimes unchanged"

# ---------------------------------------------------------------------------
# 2. First-contract exercise — Project 1 (first_counter)
# ---------------------------------------------------------------------------
proj1=$work/first-counter

step_start "02a-proj1-init" "barchan init creates portable first_counter project"
run_capture "$log_dir/02a-proj1-init.json" "$log_dir/02a-proj1-init.err" \
  "$barchan" init "$proj1" --format json
assert_rc 0 "$log_dir/02a-proj1-init.json" "$log_dir/02a-proj1-init.err"
python3 -I - "$log_dir/02a-proj1-init.json" "$proj1" "$work" "$repo_root" << 'PY' \
  || fail_step "proj1 init verification failed" "$log_dir/02a-proj1-init.json"
import json
import os
import re
import sys

doc_path, proj, work, repo = sys.argv[1:5]
doc = json.load(open(doc_path, encoding="utf-8"))
assert doc["schema"] == "barchan.diagnostic/1"
assert doc["ok"] is True
assert doc["result"]["name"] == "first_counter", doc["result"]

# Manifest paths must be relative.
manifest = json.load(open(os.path.join(proj, "barchan.json"), encoding="utf-8"))
for key in ("out", "oracle"):
    val = manifest[key]
    assert not val.startswith("/") and ".." not in val.split("/"), f"non-portable {key}: {val}"

# No absolute host paths in scaffold files.
abs_re = re.compile(r"(?<![A-Za-z0-9_])/(?:home|tmp|var|usr|opt|etc|root|Users)/|file:///")
home = os.environ.get("HOME", "")
for rel in ("barchan.json", "src/lib.rt", "proofs/Lib.antt", "ORACLE", ".gitignore", "README.md"):
    full = os.path.join(proj, rel)
    assert os.path.isfile(full), f"missing scaffold file {rel}"
    text = open(full, encoding="utf-8").read()
    for forbidden in (work, repo, proj):
        assert forbidden not in text, f"{rel} contains absolute path {forbidden!r}"
    if home and len(home) > 1:
        assert home not in text, f"{rel} contains HOME path {home!r}"
    m = abs_re.search(text)
    assert m is None, f"{rel} contains absolute path pattern {m.group(0)!r}"
    # In non-.gitignore files, forbid any non-comment line starting with '/'.
    if rel != ".gitignore":
        for line in text.splitlines():
            stripped = line.strip()
            assert not (stripped.startswith("/") and not stripped.startswith("//")), (
                f"{rel} has leading-slash path: {stripped!r}"
            )
PY
step_pass

step_start "02b-proj1-status-absent" "barchan status reports absent before first build"
run_capture "$log_dir/02b-status-absent.json" "$log_dir/02b-status-absent.err" \
  "$barchan" status "$proj1" --format json
assert_rc 0 "$log_dir/02b-status-absent.json" "$log_dir/02b-status-absent.err"
python3 -I - "$log_dir/02b-status-absent.json" << 'PY' || fail_step "status absent assertion failed" "$log_dir/02b-status-absent.json"
import json
import sys

doc = json.load(open(sys.argv[1], encoding="utf-8"))
assert doc["ok"] is True
assert doc["artifacts"]["status"] == "absent", doc["artifacts"]
PY
step_pass

step_start "02c-proj1-E1-test" "Action E1: barchan test (checked build + host + Anvil)"
run_capture "$log_dir/02c-e1-test.json" "$log_dir/02c-e1-test.err" \
  "$barchan" test "$proj1" --format json
assert_rc 0 "$log_dir/02c-e1-test.json" "$log_dir/02c-e1-test.err"
python3 -I - "$log_dir/02c-e1-test.json" << 'PY' || fail_step "Action E1 test JSON assertion failed" "$log_dir/02c-e1-test.json"
import json
import sys

doc = json.load(open(sys.argv[1], encoding="utf-8"))
assert doc["schema"] == "barchan.diagnostic/1"
assert doc["ok"] is True
assert doc["exit_code"] == 0
vl = doc["verification_layer"]
assert vl["checked_build"] is True, vl
assert vl["unchecked_translation"] is False, vl
assert vl["host_run"] is True, vl
assert vl["evm_test"] is True, vl
assert vl["lean_proof"] == "none", vl
art = doc["artifacts"]
assert art["status"] == "current", art
assert art["proof_status"] == "proved", art
PY
step_pass

step_start "02d-proj1-E1-foundry" "Foundry interop step 1: deploy, runtime check, increment(41)=42, 255 reverts"
run_capture "$log_dir/02d-e1-foundry.out" "$log_dir/02d-e1-foundry.err" \
  "$foundry_script" "$proj1/out/first_counter" 1
assert_rc 0 "$log_dir/02d-e1-foundry.out" "$log_dir/02d-e1-foundry.err"
proj1_step1_snap=$work/proj1-step1.sha256.json
snapshot_dir_hashes "$proj1/out/first_counter" "$proj1_step1_snap" \
  || fail_step "failed to snapshot step-1 artifacts"
step_pass

step_start "02d2-proj1-client-test" "client-test passes the scaffolded tests; a bare forge test does not"
run_capture "$log_dir/02d2-client.json" "$log_dir/02d2-client.err" \
  "$barchan" client-test "$proj1" --format json
assert_rc 0 "$log_dir/02d2-client.json" "$log_dir/02d2-client.err"
# Forge cannot tell which sources a build came from, so on its own it must not report success.
run_capture "$log_dir/02d2-forge.out" "$log_dir/02d2-forge.err" \
  "$BARCHAN_FORGE" test --offline --use "$BARCHAN_SOLC" --root "$proj1"
[ "$LAST_RC" -ne 0 ] || fail_step "a bare forge test passed" "$log_dir/02d2-forge.out"
grep -q 'barchan client-test' "$log_dir/02d2-forge.out" \
  || fail_step "the bare forge failure does not name barchan client-test" "$log_dir/02d2-forge.out"
step_pass

step_start "02e-proj1-E2-proof-fail" "Action E2: body x+2 vs ensures x+1 fails proof (exit 5) & preserves stale artifacts"
cat > "$proj1/src/lib.rt" << 'EOF'
//! Checked u8 increment contract.

#[total]
pub fn increment(x: u8) -> u8
    requires { x < 254 }
    ensures { result ≡ x + 1 }
{
    x + 2
}
EOF

run_capture "$log_dir/02e-e2-proof-fail.json" "$log_dir/02e-e2-proof-fail.err" \
  "$barchan" build "$proj1" --format json
assert_rc 5 "$log_dir/02e-e2-proof-fail.json" "$log_dir/02e-e2-proof-fail.err"
python3 -I - "$log_dir/02e-e2-proof-fail.json" << 'PY' || fail_step "Action E2 JSON assertion failed" "$log_dir/02e-e2-proof-fail.json"
import json
import sys

doc = json.load(open(sys.argv[1], encoding="utf-8"))
assert doc["schema"] == "barchan.diagnostic/1"
assert doc["ok"] is False
assert doc["exit_code"] == 5
diag = doc["diagnostic"]
assert diag["category"] == "proof_failure", diag
assert diag["stage"] == "source_proof", diag
loc = diag["location"]
assert loc is not None and loc["file"] == "src/lib.rt", loc
ob = diag["obligation"]
assert isinstance(ob, str) and ob.strip(), f"missing obligation: {diag}"
assert "returns" in ob, f"obligation does not mention returns: {ob!r}"
# The report names the promise, the code that breaks it and an input that shows it.
for needle in ("`x + 2`", "`result ≡ x + 1`", "at x = 0 it returns 2, not 1"):
    assert needle in diag["message"], f"message lacks {needle!r}: {diag['message']}"
assert (loc["line"], loc["column"]) == (6, 5), loc
related = [(r["location"]["file"], r["location"]["line"], r["location"]["column"]) for r in diag["related"]]
assert related == [("src/lib.rt", 8, 5)], related
art = doc["artifacts"]
assert art["status"] == "stale", art
assert art["preserved"] is True, art
assert "src/lib.rt" in art["changed_inputs"], art
PY

run_capture "$log_dir/02e-e2-human.out" "$log_dir/02e-e2-human.err" \
  "$barchan" build "$proj1"
assert_rc 5 "$log_dir/02e-e2-human.out" "$log_dir/02e-e2-human.err"
python3 -I - "$log_dir/02e-e2-human.err" << 'PY' || fail_step "Action E2 human stderr assertion failed" "$log_dir/02e-e2-human.err"
import sys

err = open(sys.argv[1], encoding="utf-8").read()
for needle in ("proof_failure", "obligation:", "stale", "at: src/lib.rt:6:5", "see: src/lib.rt:8:5",
               "`x + 2`", "`result ≡ x + 1`"):
    assert needle in err, f"human stderr missing {needle!r}:\n{err}"
PY

assert_dir_matches_snapshot "$proj1/out/first_counter" "$proj1_step1_snap" \
  || fail_step "step-1 artifacts were modified after proof failure"

run_capture "$log_dir/02e-e2-status.json" "$log_dir/02e-e2-status.err" \
  "$barchan" status "$proj1" --format json
assert_rc 0 "$log_dir/02e-e2-status.json" "$log_dir/02e-e2-status.err"
python3 -I - "$log_dir/02e-e2-status.json" << 'PY' || fail_step "Action E2 status assertion failed" "$log_dir/02e-e2-status.json"
import json
import sys

doc = json.load(open(sys.argv[1], encoding="utf-8"))
assert doc["ok"] is True
art = doc["artifacts"]
assert art["status"] == "stale", art
assert art["proof_status"] == "proved", art
assert "src/lib.rt" in art["changed_inputs"], art
PY

# Nothing may pass the preserved build off as the edited source.
for refused in "status --check" client-test; do
  # shellcheck disable=SC2086 # a command and its flag
  run_capture "$log_dir/02e-refused.out" "$log_dir/02e-refused.err" "$barchan" $refused "$proj1"
  assert_rc 11 "$log_dir/02e-refused.out" "$log_dir/02e-refused.err"
done
run_capture "$log_dir/02e-test.out" "$log_dir/02e-test.err" "$barchan" test "$proj1"
assert_rc 5 "$log_dir/02e-test.out" "$log_dir/02e-test.err"
run_capture "$log_dir/02e-foundry.out" "$log_dir/02e-foundry.err" "$foundry_script" "$proj1/out/first_counter" 1
assert_rc 11 "$log_dir/02e-foundry.out" "$log_dir/02e-foundry.err"
step_pass "previous artifacts byte-for-byte preserved and refused by every later step"

step_start "02f-proj1-syntax-error" "Syntax error in src/lib.rt exits 4 with location & preserved stale artifacts"
cat > "$proj1/src/lib.rt" << 'EOF'
//! Checked u8 increment contract.

#[total]
pub fn increment(x: u8) -> u8
    requires { x < 255 }
    ensures { result ≡ x + 1 }
{
    x +
}
EOF

run_capture "$log_dir/02f-syntax-error.json" "$log_dir/02f-syntax-error.err" \
  "$barchan" build "$proj1" --format json
assert_rc 4 "$log_dir/02f-syntax-error.json" "$log_dir/02f-syntax-error.err"
python3 -I - "$log_dir/02f-syntax-error.json" << 'PY' || fail_step "syntax_error JSON assertion failed" "$log_dir/02f-syntax-error.json"
import json
import sys

doc = json.load(open(sys.argv[1], encoding="utf-8"))
assert doc["schema"] == "barchan.diagnostic/1"
assert doc["ok"] is False
assert doc["exit_code"] == 4
diag = doc["diagnostic"]
assert diag["category"] == "syntax_error", diag
loc = diag["location"]
assert loc is not None and loc["file"] == "src/lib.rt", loc
art = doc["artifacts"]
assert art["status"] == "stale", art
assert art["preserved"] is True, art
PY

assert_dir_matches_snapshot "$proj1/out/first_counter" "$proj1_step1_snap" \
  || fail_step "step-1 artifacts were modified after syntax error"
step_pass

# Action E3: Repair spec to add 2 with requires { x < 254 }
cat > "$proj1/src/lib.rt" << 'EOF'
//! Checked u8 increment contract.

#[total]
pub fn increment(x: u8) -> u8
    requires { x < 254 }
    ensures { result ≡ x + 2 }
{
    x + 2
}
EOF
printf 'increment add 2\n' > "$proj1/ORACLE"

step_start "02g-proj1-E3-one-edit" "Action E3: one-edit incremental build (x + 2, x < 254)"
t0=$(now_ms)
run_capture "$log_dir/02g-e3-one-edit.json" "$log_dir/02g-e3-one-edit.err" \
  "$barchan" build "$proj1" --format json
t_one_edit_ms=$(( $(now_ms) - t0 ))
assert_rc 0 "$log_dir/02g-e3-one-edit.json" "$log_dir/02g-e3-one-edit.err"
python3 -I - "$log_dir/02g-e3-one-edit.json" << 'PY' || fail_step "Action E3 one-edit build assertion failed" "$log_dir/02g-e3-one-edit.json"
import json
import sys

doc = json.load(open(sys.argv[1], encoding="utf-8"))
assert doc["ok"] is True
assert doc["verification_layer"]["checked_build"] is True
assert doc["artifacts"]["status"] == "current"
assert doc["artifacts"]["proof_status"] == "proved"
PY
step_pass "${t_one_edit_ms} ms"

step_start "02h-proj1-E3-unchanged" "Action E3: unchanged rebuild timing"
t0=$(now_ms)
run_capture "$log_dir/02h-e3-unchanged.json" "$log_dir/02h-e3-unchanged.err" \
  "$barchan" build "$proj1" --format json
t_unchanged_ms=$(( $(now_ms) - t0 ))
assert_rc 0 "$log_dir/02h-e3-unchanged.json" "$log_dir/02h-e3-unchanged.err"
python3 -I - "$log_dir/02h-e3-unchanged.json" << 'PY' || fail_step "Action E3 unchanged build assertion failed" "$log_dir/02h-e3-unchanged.json"
import json
import sys

doc = json.load(open(sys.argv[1], encoding="utf-8"))
assert doc["ok"] is True
assert doc["artifacts"]["status"] == "current"
PY
step_pass "${t_unchanged_ms} ms"

step_start "02i-proj1-E3-test" "Action E3: barchan test passes host + Anvil for step 2"
run_capture "$log_dir/02i-e3-test.json" "$log_dir/02i-e3-test.err" \
  "$barchan" test "$proj1" --format json
assert_rc 0 "$log_dir/02i-e3-test.json" "$log_dir/02i-e3-test.err"
python3 -I - "$log_dir/02i-e3-test.json" << 'PY' || fail_step "Action E3 test assertion failed" "$log_dir/02i-e3-test.json"
import json
import sys

doc = json.load(open(sys.argv[1], encoding="utf-8"))
assert doc["ok"] is True
assert doc["verification_layer"]["checked_build"] is True
assert doc["verification_layer"]["host_run"] is True
assert doc["verification_layer"]["evm_test"] is True
PY
step_pass

step_start "02j-proj1-E3-foundry" "Foundry interop step 2: 41->43, 253->255, 254 reverts"
run_capture "$log_dir/02j-e3-foundry.out" "$log_dir/02j-e3-foundry.err" \
  "$foundry_script" "$proj1/out/first_counter" 2
assert_rc 0 "$log_dir/02j-e3-foundry.out" "$log_dir/02j-e3-foundry.err"
step_pass

step_start "02j2-proj1-E3-client-test" "client-test: the old expectations fail (exit 8), the repaired ones pass"
run_capture "$log_dir/02j2-old.out" "$log_dir/02j2-old.err" "$barchan" client-test "$proj1"
assert_rc 8 "$log_dir/02j2-old.out" "$log_dir/02j2-old.err"
grep -qF 'wrong result for increment(0)' "$log_dir/02j2-old.err" \
  || fail_step "the failure does not name the call" "$log_dir/02j2-old.err"
python3 -I - "$proj1/test/Increment.t.sol" << 'PY' || fail_step "could not repair the client tests"
import sys

path = sys.argv[1]
text = open(path, encoding="utf-8").read()
edits = [("expectReturn(0, 1);", "expectReturn(0, 2);"), ("expectReturn(41, 42);", "expectReturn(41, 43);"),
         ("expectReturn(254, 255);", "expectReturn(253, 255);"),
         ("expectRevert(255);", "expectRevert(254);\n        expectRevert(255);")]
for old, new in edits:
    assert text.count(old) == 1, old
    text = text.replace(old, new)
open(path, "w", encoding="utf-8").write(text)
PY
run_capture "$log_dir/02j2-new.json" "$log_dir/02j2-new.err" "$barchan" client-test "$proj1" --format json
assert_rc 0 "$log_dir/02j2-new.json" "$log_dir/02j2-new.err"
step_pass

step_start "02k-proj1-E3-clean" "Action E3: --clean rebuild agrees byte-for-byte with incremental build"
clean_out=$work/clean-out
t0=$(now_ms)
run_capture "$log_dir/02k-e3-clean.json" "$log_dir/02k-e3-clean.err" \
  "$barchan" build "$proj1" --clean --out "$clean_out" --format json
t_clean_staged_ms=$(( $(now_ms) - t0 ))
assert_rc 0 "$log_dir/02k-e3-clean.json" "$log_dir/02k-e3-clean.err"
assert_dirs_identical "$proj1/out/first_counter" "$clean_out/first_counter" \
  creation.hex runtime.hex abi.json mir.txt first_counter.yul build.json \
  || fail_step "clean staged build artifacts differ from incremental build"
step_pass "${t_clean_staged_ms} ms; all 6 artifact files identical"

if $cold_bazel; then
  step_start "02k2-proj1-E3-cold-bazel" "Action E3 (--cold-bazel): fresh --bazel-output-base agrees byte-for-byte"
  cold_bazel_base=$work/cold-bazel-base
  cold_out=$work/cold-out
  t0=$(now_ms)
  run_capture "$log_dir/02k2-e3-cold-bazel.json" "$log_dir/02k2-e3-cold-bazel.err" \
    "$barchan" build "$proj1" --clean --bazel-output-base "$cold_bazel_base" --out "$cold_out" --format json
  t_cold_bazel_ms=$(( $(now_ms) - t0 ))
  assert_rc 0 "$log_dir/02k2-e3-cold-bazel.json" "$log_dir/02k2-e3-cold-bazel.err"
  assert_dirs_identical "$proj1/out/first_counter" "$cold_out/first_counter" \
    creation.hex runtime.hex abi.json mir.txt first_counter.yul build.json \
    || fail_step "cold-bazel build artifacts differ from incremental build"
  step_pass "${t_cold_bazel_ms} ms; all 6 artifact files identical"
fi

step_start "02l-proj1-E4-reinit" "Action E4: re-init in existing project exits 9 without modifying files"
lib_sha_before=$(sha256sum "$proj1/src/lib.rt" | awk '{print $1}')
run_capture "$log_dir/02l-e4-reinit.json" "$log_dir/02l-e4-reinit.err" \
  "$barchan" init "$proj1" --format json
assert_rc 9 "$log_dir/02l-e4-reinit.json" "$log_dir/02l-e4-reinit.err"
python3 -I - "$log_dir/02l-e4-reinit.json" << 'PY' || fail_step "Action E4 init_conflict assertion failed" "$log_dir/02l-e4-reinit.json"
import json
import sys

doc = json.load(open(sys.argv[1], encoding="utf-8"))
assert doc["schema"] == "barchan.diagnostic/1"
assert doc["ok"] is False
assert doc["exit_code"] == 9
diag = doc["diagnostic"]
assert diag["category"] == "init_conflict", diag
assert diag["stage"] == "init", diag
conflicting = diag.get("details", {}).get("conflicting", [])
assert "src/lib.rt" in conflicting, diag
PY
lib_sha_after=$(sha256sum "$proj1/src/lib.rt" | awk '{print $1}')
[ "$lib_sha_before" = "$lib_sha_after" ] || fail_step "src/lib.rt changed during failed re-init"
step_pass "src/lib.rt unchanged"

# ---------------------------------------------------------------------------
# 3. Portability (second checkout without caches or generated files)
# ---------------------------------------------------------------------------
step_start "03-portability" "Second checkout (committed files only) reproduces byte-identical artifacts"
proj1_copy=$work/second-checkout/moved-dir
mkdir -p "$proj1_copy"
cp "$proj1/barchan.json" "$proj1/ORACLE" "$proj1/.gitignore" "$proj1/README.md" "$proj1/foundry.toml" "$proj1_copy/"
cp -R "$proj1/src" "$proj1/proofs" "$proj1/test" "$proj1_copy/"
[ ! -e "$proj1_copy/out" ] && [ ! -e "$proj1_copy/.barchan" ] || fail_step "unexpected cache/out in second checkout"

run_capture "$log_dir/03-portability-build.json" "$log_dir/03-portability-build.err" \
  "$barchan" build "$proj1_copy" --format json
assert_rc 0 "$log_dir/03-portability-build.json" "$log_dir/03-portability-build.err"
assert_dirs_identical "$proj1/out/first_counter" "$proj1_copy/out/first_counter" \
  creation.hex runtime.hex abi.json mir.txt first_counter.yul build.json \
  || fail_step "second checkout artifacts differ from first checkout"
run_capture "$log_dir/03-client.json" "$log_dir/03-client.err" "$barchan" client-test "$proj1_copy" --format json
assert_rc 0 "$log_dir/03-client.json" "$log_dir/03-client.err"
step_pass "all 6 artifact files match byte-for-byte"

# ---------------------------------------------------------------------------
# 4. Second project with different name and path (including spaces)
# ---------------------------------------------------------------------------
proj2="$work/nested path/tally-app"

step_start "04-second-project" "Second project tally_step in path with space: init, build, test, Foundry"
run_capture "$log_dir/04-proj2-init.json" "$log_dir/04-proj2-init.err" \
  "$barchan" init "$proj2" --name tally_step --format json
assert_rc 0 "$log_dir/04-proj2-init.json" "$log_dir/04-proj2-init.err"
python3 -I - "$log_dir/04-proj2-init.json" << 'PY' || fail_step "proj2 init JSON failed" "$log_dir/04-proj2-init.json"
import json
import sys

doc = json.load(open(sys.argv[1], encoding="utf-8"))
assert doc["ok"] is True
assert doc["result"]["name"] == "tally_step", doc["result"]
PY

run_capture "$log_dir/04-proj2-build.json" "$log_dir/04-proj2-build.err" \
  "$barchan" build "$proj2" --format json
assert_rc 0 "$log_dir/04-proj2-build.json" "$log_dir/04-proj2-build.err"

run_capture "$log_dir/04-proj2-test.json" "$log_dir/04-proj2-test.err" \
  "$barchan" test "$proj2" --format json
assert_rc 0 "$log_dir/04-proj2-test.json" "$log_dir/04-proj2-test.err"
python3 -I - "$log_dir/04-proj2-test.json" << 'PY' || fail_step "proj2 test JSON failed" "$log_dir/04-proj2-test.json"
import json
import sys

doc = json.load(open(sys.argv[1], encoding="utf-8"))
assert doc["ok"] is True
assert doc["verification_layer"]["checked_build"] is True
assert doc["verification_layer"]["host_run"] is True
assert doc["verification_layer"]["evm_test"] is True
assert doc["artifacts"]["status"] == "current"
PY

run_capture "$log_dir/04-proj2-foundry.out" "$log_dir/04-proj2-foundry.err" \
  "$foundry_script" "$proj2/out/tally_step" 1
assert_rc 0 "$log_dir/04-proj2-foundry.out" "$log_dir/04-proj2-foundry.err"
step_pass

# ---------------------------------------------------------------------------
# 5. Watch mode: rapid edit -> failure -> repair, plus CONTRACT edit
# ---------------------------------------------------------------------------
step_start "05a-watch-rapid-repair" "Watch mode: initial -> rapid edits -> proof_failure -> repair (3 NDJSON events)"
watch_log=$log_dir/05a-watch.ndjson
watch_err=$log_dir/05a-watch.err
: > "$watch_log"

"$barchan" watch "$proj1" --format json --interval-ms 100 --debounce-ms 100 --max-runs 3 \
  > "$watch_log" 2> "$watch_err" &
watch_pid=$!

wait_for_ndjson_lines "$watch_log" 1 "$watch_pid" 180 \
  || fail_step "did not receive watch event #1" "$watch_err"

python3 -I - "$watch_log" << 'PY' || fail_step "watch event #1 assertion failed" "$watch_log"
import json
import sys

lines = [ln for ln in open(sys.argv[1], encoding="utf-8").read().splitlines() if ln.strip()]
ev = json.loads(lines[0])
assert ev["schema"] == "barchan.watch-event/1", ev
assert ev["sequence"] == 1, ev
assert ev["ok"] is True, ev
assert ev["artifacts"]["status"] == "current", ev
PY

# Rapid burst of two edits within the 100ms debounce window: first x+3, then 20ms later x+9.
cat > "$proj1/src/lib.rt" << 'EOF'
//! Checked u8 increment contract.

#[total]
pub fn increment(x: u8) -> u8
    requires { x < 254 }
    ensures { result ≡ x + 2 }
{
    x + 3
}
EOF
sleep 0.02
cat > "$proj1/src/lib.rt" << 'EOF'
//! Checked u8 increment contract.

#[total]
pub fn increment(x: u8) -> u8
    requires { x < 254 }
    ensures { result ≡ x + 2 }
{
    x + 9
}
EOF

wait_for_ndjson_lines "$watch_log" 2 "$watch_pid" 180 \
  || fail_step "did not receive watch event #2" "$watch_err"

python3 -I - "$watch_log" << 'PY' || fail_step "watch event #2 assertion failed" "$watch_log"
import json
import sys

lines = [ln for ln in open(sys.argv[1], encoding="utf-8").read().splitlines() if ln.strip()]
ev = json.loads(lines[1])
assert ev["schema"] == "barchan.watch-event/1", ev
assert ev["sequence"] == 2, ev
assert ev["ok"] is False, ev
assert ev["exit_code"] == 5, ev
assert ev["diagnostic"]["category"] == "proof_failure", ev
assert ev["artifacts"]["status"] == "stale", ev
assert ev["artifacts"]["preserved"] is True, ev
assert "src/lib.rt" in ev["artifacts"]["changed_inputs"], ev
PY

# Repair src/lib.rt back to x + 2.
cat > "$proj1/src/lib.rt" << 'EOF'
//! Checked u8 increment contract.

#[total]
pub fn increment(x: u8) -> u8
    requires { x < 254 }
    ensures { result ≡ x + 2 }
{
    x + 2
}
EOF

wait_for_ndjson_lines "$watch_log" 3 "$watch_pid" 180 \
  || fail_step "did not receive watch event #3" "$watch_err"

watch_rc=0
wait "$watch_pid" || watch_rc=$?
watch_pid=""
[ "$watch_rc" -eq 0 ] || fail_step "watch exited with status $watch_rc" "$watch_err"

python3 -I - "$watch_log" << 'PY' || fail_step "watch NDJSON summary assertion failed" "$watch_log"
import json
import sys

lines = [ln for ln in open(sys.argv[1], encoding="utf-8").read().splitlines() if ln.strip()]
assert len(lines) == 3, f"expected 3 NDJSON events, got {len(lines)}"
events = [json.loads(ln) for ln in lines]
for idx, ev in enumerate(events, start=1):
    assert ev["schema"] == "barchan.watch-event/1", ev
    assert ev["sequence"] == idx, ev
assert events[0]["ok"] is True and events[0]["artifacts"]["status"] == "current"
assert events[1]["ok"] is False and events[1]["diagnostic"]["category"] == "proof_failure"
assert events[1]["artifacts"]["status"] == "stale" and events[1]["artifacts"]["preserved"] is True
assert events[2]["ok"] is True and events[2]["artifacts"]["status"] == "current"
assert events[0]["input_digest"] == events[2]["input_digest"]
assert events[0]["input_digest"] != events[1]["input_digest"]
PY
step_pass

step_start "05b-watch-contract-edit" "Watch mode: invalid CONTRACT declaration fails & removing recovers"
proj_watch=$work/watch-contract-app
run_capture "$log_dir/05b-init.json" "$log_dir/05b-init.err" \
  "$barchan" init "$proj_watch" --name watch_contract --format json
assert_rc 0 "$log_dir/05b-init.json" "$log_dir/05b-init.err"

watch_contract_log=$log_dir/05b-watch-contract.ndjson
watch_contract_err=$log_dir/05b-watch-contract.err
: > "$watch_contract_log"

"$barchan" watch "$proj_watch" --format json --interval-ms 100 --debounce-ms 100 --max-runs 3 \
  > "$watch_contract_log" 2> "$watch_contract_err" &
watch_pid=$!

wait_for_ndjson_lines "$watch_contract_log" 1 "$watch_pid" 180 \
  || fail_step "did not receive CONTRACT watch event #1" "$watch_contract_err"

# Add an invalid CONTRACT declaration and confirm watch catches it with CONTRACT location.
printf 'broken declaration\n' > "$proj_watch/CONTRACT"

wait_for_ndjson_lines "$watch_contract_log" 2 "$watch_pid" 180 \
  || fail_step "did not receive CONTRACT watch event #2" "$watch_contract_err"

python3 -I - "$watch_contract_log" << 'PY' || fail_step "CONTRACT watch event #2 assertion failed" "$watch_contract_log"
import json
import sys

lines = [ln for ln in open(sys.argv[1], encoding="utf-8").read().splitlines() if ln.strip()]
ev = json.loads(lines[1])
assert ev["schema"] == "barchan.watch-event/1", ev
assert ev["sequence"] == 2, ev
assert ev["ok"] is False, ev
diag = ev["diagnostic"]
assert diag["category"] in ("syntax_error", "config_error"), diag
loc = diag.get("location")
assert loc is not None and "CONTRACT" in loc.get("file", ""), diag
assert ev["artifacts"]["status"] == "stale", ev
assert ev["artifacts"]["preserved"] is True, ev
assert "CONTRACT" in ev["artifacts"]["changed_inputs"], ev
PY

# Remove invalid CONTRACT and confirm watch recovers.
rm -f "$proj_watch/CONTRACT"

wait_for_ndjson_lines "$watch_contract_log" 3 "$watch_pid" 180 \
  || fail_step "did not receive CONTRACT watch event #3" "$watch_contract_err"

watch_rc=0
wait "$watch_pid" || watch_rc=$?
watch_pid=""
[ "$watch_rc" -eq 0 ] || fail_step "CONTRACT watch exited with status $watch_rc" "$watch_contract_err"

python3 -I - "$watch_contract_log" << 'PY' || fail_step "CONTRACT watch NDJSON summary failed" "$watch_contract_log"
import json
import sys

lines = [ln for ln in open(sys.argv[1], encoding="utf-8").read().splitlines() if ln.strip()]
assert len(lines) == 3, f"expected 3 NDJSON events, got {len(lines)}"
events = [json.loads(ln) for ln in lines]
assert events[0]["ok"] is True and events[0]["artifacts"]["status"] == "current"
assert events[1]["ok"] is False and events[1]["diagnostic"]["category"] in ("syntax_error", "config_error")
assert events[2]["ok"] is True and events[2]["artifacts"]["status"] == "current"
PY
step_pass
