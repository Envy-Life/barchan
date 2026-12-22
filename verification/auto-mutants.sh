#!/usr/bin/env bash
# Positive and negative controls for RFC 0026 automatic kernel-checked Lean runtime proofs:
# pure u8 addition, piecewise u16 branches, and stored-counter wrappers across arbitrary
# constants, custom endpoint names, boundary inputs, boundary-rejection/overflow-admission
# mutants, swapped runtimes, and unsupported contracts.
#
#   verification/auto-mutants.sh [--rattle-evm <bin>] [--solc <bin>]
#
# Exit 0 only when every positive and negative control behaves as expected.
set -euo pipefail

# shellcheck source=verification/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

rattle_evm=""
solc_bin=""
while (($#)); do
  case "$1" in
    --rattle-evm) rattle_evm=${2:?--rattle-evm needs a path}; shift 2 ;;
    --solc) solc_bin=${2:?--solc needs a path}; shift 2 ;;
    *) die "usage: verification/auto-mutants.sh [--rattle-evm <bin>] [--solc <bin>]" ;;
  esac
done

if [[ -z $rattle_evm ]]; then
  if [[ -x $repo/target/debug/rattle-evm ]]; then
    rattle_evm=$repo/target/debug/rattle-evm
  elif [[ -x $repo/target/release/rattle-evm ]]; then
    rattle_evm=$repo/target/release/rattle-evm
  elif command -v rattle-evm >/dev/null 2>&1; then
    rattle_evm=$(command -v rattle-evm)
  else
    die "rattle-evm binary not found; build with 'cargo build --locked' or pass --rattle-evm"
  fi
fi

if [[ -z $solc_bin ]]; then
  if [[ -n ${RATTLE_EVM_SOLC:-} && -x $RATTLE_EVM_SOLC ]]; then
    solc_bin=$RATTLE_EVM_SOLC
  elif [[ -x $repo/.toolchain/bin/solc ]]; then
    solc_bin=$repo/.toolchain/bin/solc
  elif command -v solc >/dev/null 2>&1; then
    solc_bin=$(command -v solc)
  else
    die "solc not found; run scripts/setup-toolchain.sh or pass --solc"
  fi
fi

use_pinned_lean
require_tools python3 jq sha256sum xxd

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
jobs=${RATTLE_JOBS:-6}
prepared_env=$work/env
"$here/check.sh" --prepare-env "$prepared_env" >"$work/prep.log" 2>&1 &
prep_pid=$!

failures=0
job_seq=0
job_pids=()

throttle_jobs() {
  while ((${#job_pids[@]} >= jobs)); do
    local -a still=()
    local pid
    for pid in "${job_pids[@]}"; do
      if kill -0 "$pid" 2>/dev/null; then still+=("$pid"); else wait "$pid" || true; fi
    done
    job_pids=("${still[@]}")
    if ((${#job_pids[@]} >= jobs)); then
      wait "${job_pids[0]}" || true
      job_pids=("${job_pids[@]:1}")
    fi
  done
}

build_pids=()
run_build() {
  while ((${#build_pids[@]} >= jobs)); do
    local -a still=()
    local pid
    for pid in "${build_pids[@]}"; do
      if kill -0 "$pid" 2>/dev/null; then still+=("$pid"); else wait "$pid"; fi
    done
    build_pids=("${still[@]}")
    if ((${#build_pids[@]} >= jobs)); then
      wait "${build_pids[0]}"
      build_pids=("${build_pids[@]:1}")
    fi
  done
  "$@" &
  build_pids+=($!)
}

wait_builds() {
  local pid
  for pid in "${build_pids[@]}"; do
    wait "$pid"
  done
  build_pids=()
}

# FNV-1a 64 over :: segments with 0xff delimiter (matches src/mir/ir.rs::item_id).
item_id() {
  python3 - "$1" <<'PY'
import sys
h = 0xcbf29ce484222325
prime = 0x100000001b3
for seg in sys.argv[1].split("::"):
    for b in seg.encode():
        h = ((h ^ b) * prime) & 0xffffffffffffffff
    h = ((h ^ 0xff) * prime) & 0xffffffffffffffff
print(h)
PY
}

# Build a pure u8 schema 2 artifact directory via `rattle-evm translate`.
build_pure_u8() {
  local crate=$1 fn=$2 op_body=$3 out_root=$4
  local id mir
  id=$(item_id "${crate}::${fn}")
  mir=$work/mir-${crate}.txt
  cat >"$mir" <<EOF
rattle-evm-mir 2
adapter rattle-evm-export 0.2.0
compiler 178810e5606b0129
limits max-type-depth 128
crate $crate
target //examples/$crate:$crate
functions 1
function $id ${crate}::${fn}
generics 0 0
entry start
params 1 u8
result u8
locals 3
local 0 param u8
local 1 var u8
local 2 var u8
$op_body
end
EOF
  "$rattle_evm" translate "$mir" --out "$out_root" --solc "$solc_bin" >/dev/null
}

# Build a piecewise u16 schema 3 artifact directory via `rattle-evm translate`.
build_piecewise() {
  local crate=$1 fn=$2 t=$3 a=$4 m=$5 out_root=$6
  local id mir
  id=$(item_id "${crate}::${fn}")
  mir=$work/mir-${crate}.txt
  cat >"$mir" <<EOF
rattle-evm-mir 3
adapter rattle-evm-export 0.3.0
compiler 178810e5606b0129
limits max-type-depth 128
crate $crate
target //examples/$crate:$crate
functions 1
function $id ${crate}::${fn}
generics 0 0
entry start
params 1 u16
result u16
locals 4
local 0 param u16
local 1 var u16
local 2 var bool
local 3 var u16
ops 3 6
op 0 assign 2 binary lt - u16 copy 0 const u16 $t
op 1 cond copy 2 then 1 else 2
op 1.then.0 assign 1 binary add strict u16 copy 0 const u16 $a
op 1.else.0 assign 3 binary sub strict u16 copy 0 const u16 $t
op 1.else.1 assign 1 binary mul strict u16 copy 3 const u16 $m
op 2 return copy 1
end
EOF
  "$rattle_evm" translate "$mir" --out "$out_root" --solc "$solc_bin" >/dev/null
}

# Build a stored-counter schema 3 artifact directory with arbitrary u8 step K and step name,
# compiled with the pinned solc from the exact Yul template of src/codegen/storage.rs.
build_stored() {
  local crate=$1 fn=$2 k=$3 out_root=$4
  local id dir max_in guard_line add_line yul_file bin_out creation_hex runtime_hex
  id=$(item_id "${crate}::${fn}")
  dir=$out_root/$crate
  mkdir -p "$dir"
  cat >"$dir/mir.txt" <<EOF
rattle-evm-mir 2
adapter rattle-evm-export 0.2.0
compiler 178810e5606b0129
limits max-type-depth 128
crate $crate
target //examples/$crate:$crate
functions 1
function $id ${crate}::${fn}
generics 0 0
entry start
params 1 u8
result u8
locals 2
local 0 param u8
local 1 var u8
ops 2
op 0 assign 1 binary add strict u8 copy 0 const u8 $k
op 1 return copy 1
end
EOF
  printf '{"version":1,"kind":"stored-counter","step":"%s","slot":0}\n' "$fn" >"$dir/EVM.json"
  cat >"$dir/abi.json" <<'EOF'
[
  {
    "type": "function",
    "name": "get",
    "stateMutability": "view",
    "inputs": [],
    "outputs": [
      {
        "name": "",
        "type": "uint8",
        "internalType": "uint8"
      }
    ]
  },
  {
    "type": "function",
    "name": "increment",
    "stateMutability": "nonpayable",
    "inputs": [],
    "outputs": []
  }
]
EOF
  max_in=$((255 - k))
  guard_line="if gt(p_0, $max_in) { revert(0, 0) }"
  add_line="let l_1 := add(p_0, $k)"
  yul_file=$dir/${crate}.yul
  cat >"$yul_file" <<EOF
object "Stored" {
  code {
    datacopy(0, dataoffset("runtime"), datasize("runtime"))
    return(0, datasize("runtime"))
  }
  object "runtime" {
    code {
      if callvalue() { revert(0, 0) }
      switch shr(224, calldataload(0))
      case 0x6d4ce63c {
        if iszero(eq(calldatasize(), 4)) { revert(0, 0) }
        let s := sload(0)
        if gt(s, 255) { revert(0, 0) }
        mstore(0, s)
        return(0, 32)
      }
      case 0xd09de08a {
        if iszero(eq(calldatasize(), 4)) { revert(0, 0) }
        let s := sload(0)
        if gt(s, 255) { revert(0, 0) }
        let next := fn_${fn}(s)
        if gt(next, 255) { revert(0, 0) }
        sstore(0, next)
        return(0, 0)
      }
      default { revert(0, 0) }

      function fn_${fn}(p_0) -> r {
        $guard_line
        $add_line
        r := l_1
      }
    }
  }
}
EOF
  bin_out=$("$solc_bin" --strict-assembly --evm-version cancun --bin "$yul_file")
  creation_hex=$(awk '/Binary representation:/ {getline; print; exit}' <<<"$bin_out")
  # Strip the 11-byte deployer prefix (22 hex chars) to get the exact installed runtime bytes.
  runtime_hex=${creation_hex:22}
  printf '0x%s\n' "$creation_hex" >"$dir/creation.hex"
  printf '0x%s\n' "$runtime_hex" >"$dir/runtime.hex"
  jq -n \
    --arg crate "$crate" \
    --arg target "//examples/$crate:$crate" \
    --arg item "${crate}::${fn}" \
    --arg item_id "$id" \
    --arg yul "${crate}.yul" \
    --arg step "$fn" \
    '{
      schema: "rattle-evm.build/3",
      contract: { crate: $crate, target: $target, object: "Stored" },
      mir: { schema: 2, items: [{ item: $item, item_id: $item_id }] },
      endpoints: [
        { name: "get", signature: "get()", selector: "0x6d4ce63c", inputs: [], outputs: ["uint8"], mutability: "view", source_item: null },
        { name: "increment", signature: "increment()", selector: "0xd09de08a", inputs: [], outputs: [], mutability: "nonpayable", source_item: { item: $item, item_id: $item_id } }
      ],
      wrapper: { version: 1, kind: "stored-counter", step: $step, slot: 0 },
      rattle: { revision: "3237c1496bb7566637d2bacf51c67d8c984d4e56", compiler_source_hash: "178810e5606b0129", max_type_depth: 128, adapter_version: "0.2.0" },
      proof: { status: "unchecked", note: "synthetic stored-counter test build" },
      inputs: { mir_export: { sha256: "" }, "EVM.json": { sha256: "" } },
      tools: { rattle_evm: "0.1.0", solc: "0.8.30+commit.73712a01" },
      evm: { target: "cancun", optimizer: false },
      outputs: {
        ($yul): { sha256: "" },
        "abi.json": { sha256: "" },
        "creation.hex": { sha256: "" },
        "runtime.hex": { sha256: "" },
        "mir.txt": { sha256: "" },
        "EVM.json": { sha256: "" }
      }
    }' >"$dir/build.json"
  reseal "$dir"
}

# Verify a positive control: check.sh must exit 0, emit automatic proof_mode, expected family,
# non-empty lean_mir_term, and only standard Lean axioms. Queued across $jobs workers.
expect_ok() {
  local name=$1 family=$2 dir=$3
  throttle_jobs
  local id=$((++job_seq))
  (
    set -euo pipefail
    local r=$work/report-ok-$name
    if "$here/check.sh" --prepared-env "$prepared_env" "$dir" --out "$r" >"$work/ok-$name.log" 2>&1; then
      if jq -e --arg fam "$family" '
        .schema == "rattle-evm.runtime-proof/1" and
        .result == "proved" and
        .proof_mode == "automatic" and
        .family == $fam and
        (.lean_mir_term | type == "string" and length > 0) and
        (.theorems | length >= 1) and
        (.theorem_axioms | all(.axioms | all(. == "propext" or . == "Classical.choice" or . == "Quot.sound")))
      ' "$r/report.json" >/dev/null 2>&1; then
        printf 'ok   %s: automatic proof ok (family=%s, theorems=%s)\n' \
          "$name" "$family" "$(jq -r '.theorems | length' "$r/report.json")" >"$work/job-$id.out"
        printf '0\n' >"$work/job-$id.fail"
      else
        printf 'FAIL %s: report.json missing required automatic fields or non-standard axioms\n' "$name" >"$work/job-$id.out"
        cp "$r/report.json" "$work/job-$id.err"
        printf '1\n' >"$work/job-$id.fail"
      fi
    else
      printf 'FAIL %s: check.sh failed unexpectedly\n' "$name" >"$work/job-$id.out"
      cp "$work/ok-$name.log" "$work/job-$id.err"
      printf '1\n' >"$work/job-$id.fail"
    fi
  ) &
  job_pids+=($!)
}

# Verify a negative control: check.sh must exit 2 with expected MISMATCH code and write no report.
# Queued across $jobs workers.
expect_fail() {
  local name=$1 code=$2 dir=$3
  throttle_jobs
  local id=$((++job_seq))
  (
    set -euo pipefail
    local r=$work/report-fail-$name
    local err="" status=0 got=""
    err=$("$here/check.sh" --prepared-env "$prepared_env" "$dir" --out "$r" 2>&1 >/dev/null) || status=$?
    got=$(grep -oE '^MISMATCH [A-Z_]+' <<<"$err" | head -1 | cut -d' ' -f2 || true)
    if [[ $status -eq 2 && $got == "$code" && ! -e $r ]]; then
      printf 'ok   %s: exit %s, %s (expected %s), no report written\n' "$name" "$status" "$got" "$code" >"$work/job-$id.out"
      printf '0\n' >"$work/job-$id.fail"
    else
      printf 'FAIL %s: exit %s, %s (expected %s), report_exists=%s\n' \
        "$name" "$status" "${got:-no mismatch}" "$code" "$([[ -e $r ]] && echo yes || echo no)" >"$work/job-$id.out"
      printf '  stderr: %s\n' "$err" >"$work/job-$id.err"
      printf '1\n' >"$work/job-$id.fail"
    fi
  ) &
  job_pids+=($!)
}

finish_jobs() {
  local pid i fail
  for pid in "${job_pids[@]}"; do
    wait "$pid" || true
  done
  job_pids=()
  for ((i = 1; i <= job_seq; i++)); do
    if [[ ! -f $work/job-$i.out || ! -f $work/job-$i.fail ]]; then
      echo "FAIL control job $i did not complete"
      failures=$((failures + 1))
      continue
    fi
    cat "$work/job-$i.out"
    if [[ -f $work/job-$i.err ]]; then
      cat "$work/job-$i.err" >&2
    fi
    fail=$(<"$work/job-$i.fail")
    failures=$((failures + fail))
  done
}

copy_dir() {
  local dst=$work/mut-$1 src=$2
  cp -r "$src" "$dst"
  echo "$dst"
}

patch_hex_once() {
  local file=$1 old=$2 new=$3
  python3 - "$file" "$old" "$new" <<'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
old, new = sys.argv[2], sys.argv[3]
text = p.read_text()
assert old in text, f"{old!r} not found in {p}: {text!r}"
p.write_text(text.replace(old, new, 1))
PY
}

# --- Build all fresh test artifacts into $work/out (in parallel across $jobs). ------------------
out_root=$work/out
mkdir -p "$out_root" "$work/opt-out"

# Pick a function name with a leading-zero selector (0x00...... -> PUSH3 instead of PUSH4).
lead0_fn=$(python3 - <<'PY'
RC = [
  0x0000000000000001,0x0000000000008082,0x800000000000808a,0x8000000080008000,
  0x000000000000808b,0x0000000080000001,0x8000000080008081,0x8000000000008009,
  0x000000000000008a,0x0000000000000088,0x0000000080008009,0x000000008000000a,
  0x000000008000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,
  0x8000000000008002,0x8000000000000080,0x000000000000800a,0x800000008000000a,
  0x8000000080008081,0x8000000000008080,0x0000000080000001,0x8000000080008008,
]
R = [[0,36,3,41,18],[1,44,10,45,2],[62,6,43,15,61],[28,55,25,21,56],[27,20,39,8,14]]
M = (1 << 64) - 1
def rot(x, n): return ((x << n) | (x >> (64 - n))) & M
def keccak256(data):
    st = [[0]*5 for _ in range(5)]
    padded = bytearray(data) + b"\x01"
    while len(padded) % 136 != 0: padded.append(0)
    padded[-1] |= 0x80
    for off in range(0, len(padded), 136):
        for i in range(17):
            lane = int.from_bytes(padded[off+8*i:off+8*i+8], "little")
            st[i % 5][i // 5] ^= lane
        for rc in RC:
            c = [st[x][0]^st[x][1]^st[x][2]^st[x][3]^st[x][4] for x in range(5)]
            d = [c[(x-1)%5]^rot(c[(x+1)%5], 1) for x in range(5)]
            st = [[st[x][y]^d[x] for y in range(5)] for x in range(5)]
            b = [[0]*5 for _ in range(5)]
            for x in range(5):
                for y in range(5): b[y][(2*x+3*y)%5] = rot(st[x][y], R[x][y])
            st = [[b[x][y]^((~b[(x+1)%5][y])&b[(x+2)%5][y]) for y in range(5)] for x in range(5)]
            st[0][0] ^= rc
    return st[0][0].to_bytes(8, "little")[:4]
for i in range(2000):
    name = f"step_{i}"
    if keccak256(f"{name}(uint8)".encode())[0] == 0:
        print(name)
        break
PY
)

# 1. Pure u8 RFC 0026 pair (x + 17 vs x + 16), non-increment name, leading-zero selector, boundaries, chained.
run_build build_pure_u8 add17_box bump $'ops 2\nop 0 assign 1 binary add strict u8 copy 0 const u8 17\nop 1 return copy 1' "$out_root"
run_build build_pure_u8 add16_box bump $'ops 2\nop 0 assign 1 binary add strict u8 copy 0 const u8 16\nop 1 return copy 1' "$out_root"
run_build build_pure_u8 lead0_box "$lead0_fn" $'ops 2\nop 0 assign 1 binary add strict u8 copy 0 const u8 17\nop 1 return copy 1' "$out_root"
run_build build_pure_u8 add0_box id $'ops 2\nop 0 assign 1 binary add strict u8 copy 0 const u8 0\nop 1 return copy 1' "$out_root"
run_build build_pure_u8 add255_box maxk $'ops 2\nop 0 assign 1 binary add strict u8 const u8 255 copy 0\nop 1 return copy 1' "$out_root"
run_build build_pure_u8 chain_box bump $'ops 3\nop 0 assign 1 binary add strict u8 copy 0 const u8 10\nop 1 assign 2 binary add strict u8 copy 1 const u8 7\nop 2 return copy 2' "$out_root"

# 2. Piecewise u16 RFC 0026 pair, repo fixtures (quote, quote_alt), and boundary constants.
run_build build_piecewise price_a price 7 3 5 "$out_root"
run_build build_piecewise price_b price 8 3 5 "$out_root"
run_build build_piecewise pw_edge1 edge1 1 0 1 "$out_root"
run_build build_piecewise pw_edge2 edge2 65535 1 65535 "$out_root"
run_build "$rattle_evm" translate "$repo/tests/fixtures/arithmetic/real-quote.txt" --out "$out_root" --solc "$solc_bin" >/dev/null
run_build "$rattle_evm" translate "$repo/tests/fixtures/arithmetic/real-quote_alt.txt" --out "$out_root" --solc "$solc_bin" >/dev/null
run_build "$rattle_evm" translate "$repo/tests/fixtures/arithmetic/real-quote.txt" --out "$work/opt-out" --solc "$solc_bin" --profile optimized >/dev/null

# 3. Stored-counter RFC 0026 pair (step 17 vs step 16, non-increment step name) and boundaries (0, 255).
run_build build_stored stored17 bump 17 "$out_root"
run_build build_stored stored16 bump 16 "$out_root"
run_build build_stored stored0 id 0 "$out_root"
run_build build_stored stored255 maxk 255 "$out_root"

# 4. Unsupported multi-function pure contract (steps.txt).
run_build "$rattle_evm" translate "$repo/tests/fixtures/steps.txt" --out "$out_root" --solc "$solc_bin" >/dev/null

wait_builds
if ! wait "$prep_pid"; then
  cat "$work/prep.log" >&2
  exit 1
fi

# --- Positive controls. -------------------------------------------------------------------------
expect_ok pure-u8-add17 pure-u8-add "$out_root/add17_box"
expect_ok pure-u8-add16 pure-u8-add "$out_root/add16_box"
expect_ok pure-u8-leading-zero-sel pure-u8-add "$out_root/lead0_box"
expect_ok pure-u8-k0 pure-u8-add "$out_root/add0_box"
expect_ok pure-u8-k255-swapped pure-u8-add "$out_root/add255_box"
expect_ok pure-u8-chained pure-u8-add "$out_root/chain_box"

expect_ok piecewise-7-3-5 pure-u16-piecewise "$out_root/price_a"
expect_ok piecewise-8-3-5 pure-u16-piecewise "$out_root/price_b"
expect_ok piecewise-quote pure-u16-piecewise "$out_root/quote"
expect_ok piecewise-quote_alt pure-u16-piecewise "$out_root/quote_alt"
expect_ok piecewise-edge-1-0-1 pure-u16-piecewise "$out_root/pw_edge1"
expect_ok piecewise-edge-65535-1-65535 pure-u16-piecewise "$out_root/pw_edge2"

expect_ok stored-k17 stored-counter "$out_root/stored17"
expect_ok stored-k16 stored-counter "$out_root/stored16"
expect_ok stored-k0 stored-counter "$out_root/stored0"
expect_ok stored-k255 stored-counter "$out_root/stored255"

# --- Negative controls: boundary-rejection (-1) and overflow-admission (+1) mutants. ------------
# Pure u8 x + 17: guard is 238 (0xee). 0xed rejects boundary 238; 0xef admits overflow 239.
d=$(copy_dir u8-reject "$out_root/add17_box")
patch_hex_once "$d/runtime.hex" 60ee 60ed
reseal "$d"
expect_fail u8-add17-boundary-reject RUNTIME_NOT_PROVED "$d"

d=$(copy_dir u8-admit "$out_root/add17_box")
patch_hex_once "$d/runtime.hex" 60ee 60ef
reseal "$d"
expect_fail u8-add17-overflow-admit RUNTIME_NOT_PROVED "$d"

# Piecewise (7, 3, 5): mul guard is 65535/5 = 13107 (0x3333). 0x3332 rejects boundary 13114; 0x3334 admits 13115.
d=$(copy_dir pw-reject "$out_root/price_a")
patch_hex_once "$d/runtime.hex" 613333 613332
reseal "$d"
expect_fail piecewise-7-3-5-boundary-reject RUNTIME_NOT_PROVED "$d"

d=$(copy_dir pw-admit "$out_root/price_a")
patch_hex_once "$d/runtime.hex" 613333 613334
reseal "$d"
expect_fail piecewise-7-3-5-overflow-admit RUNTIME_NOT_PROVED "$d"

# Piecewise (7, 3, 5): threshold 7 (6007) patched to 6 (6006) mishandles boundary x = 6.
d=$(copy_dir pw-thresh "$out_root/price_a")
patch_hex_once "$d/runtime.hex" 6007 6006
reseal "$d"
expect_fail piecewise-7-3-5-threshold-reject RUNTIME_NOT_PROVED "$d"

# Stored-counter step 17:
# - step guard 238 (0xee) patched to 0xed rejects valid boundary slot value 238;
# - step guard 238 -> 239 AND wrapper's redundant post-guard `if gt(next, 255)` JUMPI disabled
#   admits overflow slot value 239 and writes 256 to slot 0;
# - get() guard `60ff81116066575f52` patched to `60fe...` rejects valid boundary slot value 255.
d=$(copy_dir st-reject "$out_root/stored17")
patch_hex_once "$d/runtime.hex" 60ee 60ed
patch_hex_once "$d/creation.hex" 60ee 60ed
reseal "$d"
expect_fail stored-k17-boundary-reject RUNTIME_NOT_PROVED "$d"

d=$(copy_dir st-admit "$out_root/stored17")
patch_hex_once "$d/runtime.hex" 60ee 60ef
patch_hex_once "$d/creation.hex" 60ee 60ef
patch_hex_once "$d/runtime.hex" 60ff8111604357 60ff8111505b5b
patch_hex_once "$d/creation.hex" 60ff8111604357 60ff8111505b5b
reseal "$d"
expect_fail stored-k17-overflow-admit RUNTIME_NOT_PROVED "$d"

d=$(copy_dir st-get-reject "$out_root/stored17")
patch_hex_once "$d/runtime.hex" 60ff81116066575f52 60fe81116066575f52
patch_hex_once "$d/creation.hex" 60ff81116066575f52 60fe81116066575f52
reseal "$d"
expect_fail stored-k17-get-boundary-reject RUNTIME_NOT_PROVED "$d"

# --- Negative controls: swapped valid runtimes -> MIR_RUNTIME_MISMATCH. -------------------------
d=$(copy_dir swap-u8 "$out_root/add16_box")
cp "$out_root/add17_box/runtime.hex" "$d/runtime.hex"
reseal "$d"
expect_fail swap-u8-17-under-16 MIR_RUNTIME_MISMATCH "$d"

d=$(copy_dir swap-u8-chain "$out_root/add16_box")
cp "$out_root/chain_box/runtime.hex" "$d/runtime.hex"
reseal "$d"
expect_fail swap-u8-chain-under-16 MIR_RUNTIME_MISMATCH "$d"

d=$(copy_dir swap-pw "$out_root/price_a")
cp "$out_root/price_b/runtime.hex" "$out_root/price_b/creation.hex" "$d/"
reseal "$d"
expect_fail swap-piecewise-8-under-7 MIR_RUNTIME_MISMATCH "$d"

d=$(copy_dir swap-stored "$out_root/stored17")
cp "$out_root/stored16/runtime.hex" "$out_root/stored16/creation.hex" "$d/"
reseal "$d"
expect_fail swap-stored-16-under-17 MIR_RUNTIME_MISMATCH "$d"

# --- Negative controls: profile, ABI, creation, and unsupported builds. -------------------------
expect_fail quote-optimized-profile PROFILE_NOT_PROVED "$work/opt-out/quote"

d=$(copy_dir bad-sel "$out_root/add17_box")
jq '.functions[0].selector = "0x00000000"' "$d/build.json" >"$d/b" && mv "$d/b" "$d/build.json"
expect_fail bad-selector ABI_MISMATCH "$d"

d=$(copy_dir bad-create-pw "$out_root/quote")
patch_hex_once "$d/creation.hex" 600b 600c
reseal "$d"
expect_fail bad-creation-piecewise CREATION_MISMATCH "$d"

d=$(copy_dir bad-create-st "$out_root/stored17")
patch_hex_once "$d/creation.hex" 600b 600c
reseal "$d"
expect_fail bad-creation-stored CREATION_MISMATCH "$d"

expect_fail unsupported-steps MIR_FUNCTION_COUNT "$out_root/steps"

finish_jobs
if ((failures)); then
  echo "$failures automatic control(s) failed" >&2
  exit 1
fi
echo "all automatic controls behaved as expected"
