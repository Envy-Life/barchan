#!/bin/bash
# Repeatable offline Foundry interoperability check for barchan artifacts (RFC 0023).
#
# Usage:
#   examples/foundry-first-contract/run.sh <ARTIFACT_DIR> [EXPECTED_STEP]
#
# ARTIFACT_DIR must contain creation.hex, runtime.hex and abi.json (it is never modified). If it lies in a standalone
# project, it must be the project's build of its current sources, before the tests and after them, so that a stale build
# is not tested as the new one. Elsewhere nothing says which sources it is from, and the result says so.
# EXPECTED_STEP defaults to 1 (supports 1 to 214): the contract must return x + EXPECTED_STEP, or revert if that
# exceeds 255.
set -euo pipefail

die() {
  echo "foundry-first-contract: $*" >&2
  exit 1
}

usage() {
  echo "usage: $0 <ARTIFACT_DIR> [EXPECTED_STEP]" >&2
  exit 2
}

[ $# -eq 1 ] || [ $# -eq 2 ] || usage

artifact_input=$1
expected_step=${2:-1}
[[ $expected_step =~ ^[1-9][0-9]{0,2}$ ]] && [ "$expected_step" -le 214 ] ||
  die "EXPECTED_STEP must be 1 to 214, got '$expected_step'"

[ -d "$artifact_input" ] || die "artifact directory does not exist: $artifact_input"
artifact_dir=$(cd "$artifact_input" && pwd)
for required in creation.hex runtime.hex abi.json; do
  [ -f "$artifact_dir/$required" ] || die "missing $required in $artifact_dir"
done

example_dir=$(cd "$(dirname "$0")" && pwd)
repo_root=$(cd "$example_dir/../.." && pwd)
toolchain_bin=$repo_root/.toolchain/bin

resolve_tool() {
  local env_var=$1 toolchain_name=$2 path_name=$3
  local configured=${!env_var:-}
  if [ -n "$configured" ]; then
    [ -x "$configured" ] || die "$env_var is not executable: $configured"
    printf '%s\n' "$configured"
  elif [ -x "$toolchain_bin/$toolchain_name" ]; then
    printf '%s\n' "$toolchain_bin/$toolchain_name"
  elif command -v "$path_name" > /dev/null 2>&1; then
    command -v "$path_name"
  else
    die "could not find $path_name (set $env_var or install into $toolchain_bin/$toolchain_name)"
  fi
}

resolve_optional_tool() {
  local env_var=$1 toolchain_name=$2 path_name=$3
  local configured=${!env_var:-}
  if [ -n "$configured" ]; then
    [ -x "$configured" ] || die "$env_var is not executable: $configured"
    printf '%s\n' "$configured"
  elif [ -x "$toolchain_bin/$toolchain_name" ]; then
    printf '%s\n' "$toolchain_bin/$toolchain_name"
  elif command -v "$path_name" > /dev/null 2>&1; then
    command -v "$path_name"
  fi
}

solc=$(resolve_tool BARCHAN_SOLC solc-0.8.30 solc)
anvil=$(resolve_tool BARCHAN_ANVIL anvil anvil)
forge=$(resolve_tool BARCHAN_FORGE forge forge)
cast=$(resolve_optional_tool BARCHAN_CAST cast cast || true)

command -v python3 > /dev/null 2>&1 || die "missing python3"

# Finds the project around ARTIFACT_DIR, if there is one, whose current sources the build must be of.
project=$artifact_dir
while [ "$project" != / ] && [ ! -f "$project/barchan.json" ]; do project=$(dirname "$project"); done
if [ -f "$project/barchan.json" ]; then
  barchan=${BARCHAN:-}
  for candidate in "$repo_root/bin/barchan" "$repo_root/target/debug/barchan" "$(command -v barchan || true)"; do
    if [ -z "$barchan" ] && [ -x "$candidate" ]; then barchan=$candidate; fi
  done
  [ -n "$barchan" ] || die "could not find barchan, which checks that $artifact_dir is current (set BARCHAN)"
  meta=$(python3 -I -c '
import json, sys
name = json.load(open(sys.argv[1] + "/barchan.json", encoding="utf-8"))["name"]
settings = json.load(open(sys.argv[2] + "/build.json", encoding="utf-8")).get("evm", {})
print(name, settings.get("profile", "default"))
' "$project" "$artifact_dir") || die "could not read the project or its build"
  read -r name profile <<< "$meta"
  [ "$(basename "$artifact_dir")" = "$name" ] || die "$artifact_dir is not the build of project $name in $project"
  freshness="current"
else
  freshness="not checked, since no barchan.json is above the artifacts"
  echo "==> $artifact_dir is in no project, so this run cannot tell whether it is from your current sources"
fi

# Fails if ARTIFACT_DIR is not the build of the project's current sources. Outside a project it does nothing.
check_current() {
  [ "$freshness" = current ] || return 0
  "$barchan" status --check "$project" --out "$(dirname "$artifact_dir")" --profile "$profile" > /dev/null
}

digest() {
  python3 -I -c '
import hashlib, pathlib, sys
for name in ["creation.hex", "runtime.hex", "abi.json", "build.json"]:
    path = pathlib.Path(sys.argv[1], name)
    print(name, hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else "absent")
' "$artifact_dir"
}

tested=$(digest)
check_current

work=$(mktemp -d)
anvil_pid=""
# shellcheck disable=SC2329 # invoked by EXIT trap
cleanup() {
  if [ -n "$anvil_pid" ]; then
    kill "$anvil_pid" 2> /dev/null || true
    wait "$anvil_pid" 2> /dev/null || true
  fi
  rm -rf "$work"
}
trap cleanup EXIT

# Copy the self-contained Foundry project into a fresh scratch directory so neither
# <ARTIFACT_DIR> nor the repository checkout is modified by out/, cache/ or broadcast/.
project_dir=$work/project
mkdir -p "$project_dir/src"
cp "$example_dir/foundry.toml" "$project_dir/foundry.toml"
cp -R "$example_dir/test" "$project_dir/test"
cp -R "$example_dir/script" "$project_dir/script"

port=$(python3 -I -c '
import socket
s = socket.socket()
s.bind(("127.0.0.1", 0))
print(s.getsockname()[1])
s.close()
')
rpc_url="http://127.0.0.1:$port"

"$anvil" --host 127.0.0.1 --port "$port" --hardfork cancun --silent > "$work/anvil.log" 2>&1 &
anvil_pid=$!

python3 -I - "$rpc_url" "$anvil_pid" << 'PY'
import json
import os
import sys
import time
import urllib.request

rpc_url = sys.argv[1]
pid = int(sys.argv[2])
payload = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "eth_chainId", "params": []}).encode()
deadline = time.monotonic() + 15.0

while time.monotonic() < deadline:
    try:
        os.kill(pid, 0)
    except OSError:
        sys.exit("anvil exited before becoming ready")
    try:
        req = urllib.request.Request(rpc_url, data=payload, headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=1.0) as resp:
            body = json.loads(resp.read().decode())
            if "result" in body:
                sys.exit(0)
    except Exception:
        time.sleep(0.005)

sys.exit("timed out waiting for anvil to accept RPC connections")
PY

echo "==> Running forge test against loopback Anvil ($rpc_url) [step=$expected_step]"
(
  cd "$project_dir"
  BARCHAN_ARTIFACT_DIR="$artifact_dir" \
  EXPECTED_STEP="$expected_step" \
    "$forge" test --offline --use "$solc" --fork-url "$rpc_url"
)

# Disposable default Anvil dev account #0 private key (loopback only).
anvil_dev_key=0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80

echo "==> Broadcasting deployment to live loopback Anvil via forge script"
script_json=$work/script-output.json
(
  cd "$project_dir"
  BARCHAN_ARTIFACT_DIR="$artifact_dir" \
  EXPECTED_STEP="$expected_step" \
    "$forge" script script/DeployAndVerify.s.sol:DeployAndVerify \
      --offline \
      --use "$solc" \
      --rpc-url "$rpc_url" \
      --private-key "$anvil_dev_key" \
      --broadcast \
      --json > "$script_json"
)

broadcast_file=$project_dir/broadcast/DeployAndVerify.s.sol/31337/run-latest.json
[ -f "$broadcast_file" ] || die "expected broadcast receipt file at $broadcast_file"

meta=$(python3 -I - "$broadcast_file" "$script_json" "$artifact_dir/abi.json" << 'PY'
import json
import sys

with open(sys.argv[1], encoding="utf-8") as f:
    broadcast = json.load(f)

txs = broadcast.get("transactions", [])
receipts = broadcast.get("receipts", [])
if not txs or not receipts:
    sys.exit("broadcast file contains no transactions or receipts")

create_tx = next((t for t in txs if t.get("transactionType") == "CREATE"), None)
if create_tx is None:
    sys.exit("no CREATE transaction found in broadcast output")

addr = create_tx.get("contractAddress") or receipts[0].get("contractAddress")
if not addr:
    sys.exit("broadcast receipt missing contractAddress")

status = receipts[0].get("status")
if status not in ("0x1", 1, "1"):
    sys.exit(f"deployment transaction failed with status {status!r}")

selector = ""
with open(sys.argv[2], encoding="utf-8") as f:
    for line in f:
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError:
            continue
        returns = obj.get("returns")
        if isinstance(returns, dict) and "selector" in returns:
            selector = returns["selector"]["value"]
            break

if not selector:
    sys.exit("could not read selector from forge script JSON output")

with open(sys.argv[3], encoding="utf-8") as f:
    abi = json.load(f)
if not isinstance(abi, list) or len(abi) < 1 or not isinstance(abi[0], dict):
    sys.exit("abi.json must be a non-empty JSON array")
entry = abi[0]
if entry.get("type") != "function":
    sys.exit(f"abi.json[0].type must be 'function', got {entry.get('type')!r}")
fn_name = entry.get("name")
if not isinstance(fn_name, str) or not fn_name:
    sys.exit("abi.json[0].name must be a non-empty string")
inputs = entry.get("inputs")
outputs = entry.get("outputs")
if not isinstance(inputs, list) or len(inputs) != 1 or not isinstance(inputs[0], dict):
    sys.exit(f"abi.json[0].inputs must have length 1, got {inputs!r}")
if not isinstance(outputs, list) or len(outputs) != 1 or not isinstance(outputs[0], dict):
    sys.exit(f"abi.json[0].outputs must have length 1, got {outputs!r}")
in_type = inputs[0].get("type")
out_type = outputs[0].get("type")
if in_type != "uint8":
    sys.exit(f"expected uint8 input in abi.json[0], got {in_type!r}")
if out_type != "uint8":
    sys.exit(f"expected uint8 output in abi.json[0], got {out_type!r}")
sig_with_ret = f"{fn_name}({in_type})({out_type})"

print(f"{addr} {selector} {sig_with_ret}")
PY
)
read -r deployed_addr selector abi_sig_with_ret <<< "$meta"

echo "Deployed contract address: $deployed_addr (ABI: $abi_sig_with_ret, selector: $selector)"

expected_runtime=$(tr -d '[:space:]' < "$artifact_dir/runtime.hex" | tr '[:upper:]' '[:lower:]')

if [ -n "$cast" ]; then
  echo "==> Verifying live deployed contract on Anvil with cast"
  actual_runtime=$("$cast" code --rpc-url "$rpc_url" "$deployed_addr" | tr -d '[:space:]' | tr '[:upper:]' '[:lower:]')
  [ "$actual_runtime" = "$expected_runtime" ] || die "cast code mismatch against runtime.hex"

  assert_cast_ok() {
    local arg=$1 want=$2 got
    got=$("$cast" call --rpc-url "$rpc_url" "$deployed_addr" "$abi_sig_with_ret" "$arg" | tr -d '[:space:]')
    [ "$got" = "$want" ] || die "cast call $abi_sig_with_ret($arg): got '$got', want '$want'"
  }

  assert_cast_revert() {
    local arg=$1 out
    if out=$("$cast" call --rpc-url "$rpc_url" "$deployed_addr" "$abi_sig_with_ret" "$arg" 2>&1); then
      die "cast call $abi_sig_with_ret($arg) unexpectedly succeeded with '$out'"
    fi
    case $out in
      *[Rr]evert*|*REVERT*|*EvmError*) ;;
      *) die "cast call $abi_sig_with_ret($arg) failed without an EVM revert: $out" ;;
    esac
  }

  assert_cast_ok 41 $((41 + expected_step))
  assert_cast_ok $((255 - expected_step)) 255
  assert_cast_revert $((256 - expected_step))
  assert_cast_revert 255
else
  echo "==> Verifying live deployed contract on Anvil via JSON-RPC (cast not found)"
  python3 -I - "$rpc_url" "$deployed_addr" "$selector" "$expected_runtime" "$expected_step" << 'PY'
import json
import sys
import urllib.request

rpc_url, addr, selector, expected_runtime, step_str = sys.argv[1:6]
step = int(step_str)

def rpc(method, params):
    payload = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    req = urllib.request.Request(rpc_url, data=payload, headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=5.0) as resp:
        return json.loads(resp.read().decode())

code = rpc("eth_getCode", [addr, "latest"]).get("result", "").lower()
if code != expected_runtime:
    sys.exit(f"eth_getCode mismatch: got {len(code)} hex chars, expected {len(expected_runtime)}")

def call_u8(arg):
    data = selector.lower() + f"{arg:064x}"
    return rpc("eth_call", [{"to": addr, "data": data}, "latest"])

def assert_ok(arg, want):
    res = call_u8(arg)
    if "error" in res:
        sys.exit(f"eth_call({arg}) unexpectedly reverted: {res['error']}")
    raw = res["result"]
    if len(raw) != 66 or int(raw, 16) != want:
        sys.exit(f"eth_call({arg}) returned {raw}, want {want}")

def assert_revert(arg):
    res = call_u8(arg)
    if "error" not in res:
        sys.exit(f"eth_call({arg}) unexpectedly succeeded with {res.get('result')}")

assert_ok(41, 41 + step)
assert_ok(255 - step, 255)
assert_revert(256 - step)
assert_revert(255)
PY
fi

check_current
[ "$(digest)" = "$tested" ] || die "$artifact_dir changed during the run"
echo "foundry-first-contract: freshness $freshness"
echo "foundry-first-contract: ok (artifact_dir=$artifact_dir, step=$expected_step, deployed=$deployed_addr)"
