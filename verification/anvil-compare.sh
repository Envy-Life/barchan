#!/usr/bin/env bash
# Compare the executable model and the reference behaviour with Anvil on the call matrix.
#
#   verification/anvil-compare.sh <artifact-dir> --out <new-results-dir> [--source <mir-export>]
#
# Binds the directory first (as check.sh does) and runs a private loopback Anvil node.
#
# - A pure runtime (RFC 0005) is installed at a fixed address with `anvil_setCode`, with one
#   `eth_call` per case from `barchan-verify table`.
# - A storage or caller contract (RFC 0008) is deployed by a mined transaction of its creation.hex,
#   and the installed code must equal runtime.hex. Each case from `table-stored` or `table-caller`
#   sets slot 0 with `anvil_setStorageAt`, then runs `eth_call` and a mined transaction from the
#   case's origin. When the caller differs from the origin, the transaction goes through a
#   forwarder installed at the caller's address for that case only. The result compares the return
#   or revert data and slot 0 afterwards, and checks the receipt status, no logs and slot 4.
#
# `--source` names the export the directory was translated from; its digest must match the
# manifest's `inputs.mir_export`, and the summary records its path. The summary also records
# the build.json digest and the checkout's Git revision.
#
# Exit 0 writes `results.tsv` and `summary.json`; any disagreement among model, reference and Anvil
# prints the rows and exits 2 without results.
set -euo pipefail

# shellcheck source=verification/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

usage="usage: anvil-compare.sh <artifact-dir> --out <dir> [--source <mir-export>]"
artifacts=${1:?$usage}
[[ ${2:-} == --out && -n ${3:-} ]] || die "$usage"
source_path=""
if [[ $# -gt 3 ]]; then
  [[ $# -eq 5 && $4 == --source && -n $5 ]] || die "$usage"
  [[ -f $5 ]] || die "no source export at $5"
  source_path=$(realpath -- "$5")
fi
artifacts=$(cd "$artifacts" && pwd -P)
out=$(fresh_out "$3" "$artifacts")   # resolved now, before the script changes directory

use_pinned_lean
require_tools python3 jq sha256sum realpath xxd git
require_anvil

build_sha=$(sha "$artifacts/build.json")
source_rel=null
if [[ -n $source_path ]]; then
  source_sha=$(sha "$source_path")
  recorded=$(jq -r '.inputs.mir_export.sha256 // empty' "$artifacts/build.json")
  [[ $source_sha == "$recorded" ]] \
    || die "$source_path (sha256 $source_sha) is not the export build.json records (${recorded:-none})"
  case "$source_path" in
    "$repo"/*) source_rel=$(jq -n --arg p "${source_path#"$repo"/}" '$p') ;;
    *) source_rel=$(jq -n --arg p "$source_path" '$p') ;;
  esac
fi
set_provenance

work=$(mktemp -d)
anvil_pid=""
stage=""
cleanup() {
  [[ -z $anvil_pid ]] || kill "$anvil_pid" 2>/dev/null || true
  rm -rf "$work" ${stage:+"$stage"}
}
trap cleanup EXIT

cd "$here"
lake build barchan-verify >"$work/build.log" 2>&1 || { cat "$work/build.log" >&2; die "lake build failed"; }
verify=$here/.lake/build/bin/barchan-verify
(cd "$artifacts" && find . -mindepth 1 -maxdepth 1 -type f -printf '%f\0' | sort -z | xargs -0 sha256sum --) \
  >"$work/sha256sums"
"$verify" bind "$artifacts" "$work/sha256sums" >"$work/binding.json"
k=$(jq -r .k "$work/binding.json")
kind=$(jq -r .kind "$work/binding.json")
runtime=$(tr -d '\n' <"$artifacts/runtime.hex")

# --- A private node on loopback. The OS picks a free port, so no other node can answer. ----------
start_node "$work/anvil.log"

from=0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
if [[ $kind == pure ]]; then
  address=0x00000000000000000000000000000000c0ffee00
  "$verify" table "$runtime" "$k" >"$work/table.tsv"
  python3 - "$url" "$from" "$address" "$runtime" "$work/table.tsv" "$work/results.tsv" <<'PY'
import http.client
import json
import sys
import urllib.parse

url, sender, address, runtime, table_path, out_path = sys.argv[1:]
parsed = urllib.parse.urlparse(url)
conn = http.client.HTTPConnection(parsed.hostname, parsed.port, timeout=30)
req_id = 0

def die(msg):
    sys.stderr.write(f"error: {msg}\n")
    sys.exit(1)

def post(payload):
    conn.request("POST", "/", body=json.dumps(payload), headers={"Content-Type": "application/json"})
    resp = conn.getresponse()
    raw = resp.read()
    if resp.status != 200:
        die(f"HTTP {resp.status}")
    return json.loads(raw)

def rpc(method, params):
    global req_id
    req_id += 1
    return post({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params})

def call_outcome(resp):
    if "result" in resp:
        return "return " + resp["result"]
    err = resp.get("error") or {}
    msg = err.get("message") or ""
    if "revert" in msg:
        data = err.get("data")
        return "revert " + (data if isinstance(data, str) else "0x")
    return "error " + (msg or "unknown")

if "error" in rpc("anvil_setCode", [address, runtime]):
    die("anvil_setCode failed")
if rpc("eth_getCode", [address, "latest"]).get("result") != runtime:
    die("the node did not install the runtime bytes")

rows = []
with open(table_path, "r", encoding="utf-8") as f:
    for line in f:
        line = line.rstrip("\n")
        if line:
            rows.append(line.split("\t"))

with open(out_path, "w", encoding="utf-8") as fout:
    fout.write("value\tcalldata\tmodel\tspec\tanvil\n")
    CHUNK = 128
    for i in range(0, len(rows), CHUNK):
        chunk = rows[i:i + CHUNK]
        batch = []
        for idx, (value, calldata, _model, _spec) in enumerate(chunk, start=1):
            batch.append({
                "jsonrpc": "2.0",
                "id": idx,
                "method": "eth_call",
                "params": [{"from": sender, "to": address, "data": calldata, "value": hex(int(value))}, "latest"],
            })
        resps = post(batch)
        by_id = {r["id"]: r for r in resps}
        for idx, (value, calldata, model, spec) in enumerate(chunk, start=1):
            outcome = call_outcome(by_id[idx])
            fout.write(f"{value}\t{calldata}\t{model}\t{spec}\t{outcome}\n")
PY
  method="anvil_setCode of runtime.hex at a fixed address, then eth_call per case on loopback"
  columns="value, calldata, model (BarchanVerify.Evm.run), spec (Spec.spec k), anvil"
else
  gas=0x200000
  rich=0x56bc75e2d63100000
  zero=0x0000000000000000000000000000000000000000000000000000000000000000
  creation=$(tr -d '\n' <"$artifacts/creation.hex")
  if [[ $kind == stored-counter ]]; then
    "$verify" table-stored "$runtime" "$k" >"$work/table.tsv"
  else
    "$verify" table-caller "$runtime" "$(jq -r .allowed "$work/binding.json")" >"$work/table.tsv"
  fi
  python3 - "$url" "$from" "$gas" "$rich" "$zero" "$creation" "$runtime" "$work/table.tsv" "$work/results.tsv" <<'PY'
import http.client
import json
import sys
import time
import urllib.parse

url, sender, gas, rich, zero, creation, runtime, table_path, out_path = sys.argv[1:]
parsed = urllib.parse.urlparse(url)
conn = http.client.HTTPConnection(parsed.hostname, parsed.port, timeout=30)
req_id = 0

def die(msg, code=1):
    sys.stderr.write(f"{msg}\n")
    sys.exit(code)

def rpc(method, params):
    global req_id
    req_id += 1
    body = json.dumps({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params})
    conn.request("POST", "/", body=body, headers={"Content-Type": "application/json"})
    resp = conn.getresponse()
    raw = resp.read()
    if resp.status != 200:
        die(f"error: {method} HTTP {resp.status}")
    return json.loads(raw)

def call_outcome(resp):
    if "result" in resp:
        return "return " + resp["result"]
    err = resp.get("error") or {}
    msg = err.get("message") or ""
    if "revert" in msg:
        data = err.get("data")
        return "revert " + (data if isinstance(data, str) else "0x")
    return "error " + (msg or "unknown")

def send_tx(frm, to, data, val):
    tx = {"from": frm, "data": data, "value": val, "gas": gas}
    if to:
        tx["to"] = to
    tx_hash = rpc("eth_sendTransaction", [tx]).get("result") or ""
    if not tx_hash:
        return None
    for _ in range(100):
        receipt = rpc("eth_getTransactionReceipt", [tx_hash]).get("result")
        if receipt is not None:
            return receipt
        time.sleep(0.002)
    return None

def storage_at(addr, slot):
    return rpc("eth_getStorageAt", [addr, slot, "latest"]).get("result")

def forwarder(target):
    return "0x365f5f375f5f365f3473" + target.removeprefix("0x") + "5af13d5f5f3e602a573d5ffd5b3d5ff3"

receipt = send_tx(sender, "", creation, "0x0")
if not receipt:
    die("error: the deployment transaction failed")
if receipt.get("status") != "0x1":
    die("error: the deployment transaction reverted")
address = receipt["contractAddress"]
if rpc("eth_getCode", [address, "latest"]).get("result") != runtime:
    die("MISMATCH ANVIL_DISAGREES: creation.hex installed code other than runtime.hex", code=2)
if storage_at(address, "0x0") != zero:
    die("error: creation wrote slot 0")

fwd_code = forwarder(address)
with open(table_path, "r", encoding="utf-8") as fin, open(out_path, "w", encoding="utf-8") as fout:
    fout.write("slot0\tcaller\torigin\tvalue\tcalldata\tmodel\tspec\tanvil\treceipt\n")
    for line in fin:
        line = line.rstrip("\n")
        if not line:
            continue
        slot0, caller, origin, value, calldata, model, spec = line.split("\t")
        if "error" in rpc("anvil_setStorageAt", [address, "0x0", slot0]):
            die("error: anvil_setStorageAt failed")
        to = address
        if caller != origin:
            to = caller
            if "error" in rpc("anvil_setCode", [caller, fwd_code]):
                die("error: could not install the forwarder")
        if "error" in rpc("anvil_impersonateAccount", [origin]):
            die("error: impersonation failed")
        if "error" in rpc("anvil_setBalance", [origin, rich]):
            die("error: anvil_setBalance failed")
        v = hex(int(value))
        outcome = call_outcome(rpc("eth_call", [{"from": origin, "to": to, "data": calldata, "value": v, "gas": gas}, "latest"]))
        receipt = send_tx(origin, to, calldata, v)
        if not receipt:
            die(f"error: the transaction failed to mine for {calldata}")
        after = storage_at(address, "0x0")
        slot4 = storage_at(address, "0x4")
        if caller != origin:
            if "error" in rpc("anvil_setCode", [caller, "0x"]):
                die("error: could not remove the forwarder")
        status = receipt.get("status", "")
        logs = len(receipt.get("logs", []))
        expected_status = "0x1" if outcome.startswith("return") else "0x0"
        check = "ok" if (status == expected_status and logs == 0 and slot4 == zero) else f"status={status} logs={logs} slot4={slot4}"
        fout.write(f"{slot0}\t{caller}\t{origin}\t{value}\t{calldata}\t{model}\t{spec}\t{outcome} slot0={after}\t{check}\n")
PY
  method="mined deployment of creation.hex; per case anvil_setStorageAt of slot 0, eth_call and a mined transaction from the case's origin, through a forwarder at the caller's address when they differ; slot 0 and slot 4 read with eth_getStorageAt"
  columns="slot0 before, caller, origin, value, calldata, model (BarchanVerify.Evm.runTx), spec, anvil (eth_call outcome and slot 0 after the mined transaction), receipt check"
fi

cases=$(($(wc -l <"$work/results.tsv") - 1))
# Model, reference and Anvil are the three columns before the last for a stateful table.
if ! awk -F'\t' -v pure="$([[ $kind == pure ]] && echo 1 || echo 0)" '
    NR == 1 { next }
    pure && !($3 == $4 && $4 == $5) { print; bad = 1 }
    !pure && !($6 == $7 && $7 == $8 && $9 == "ok") { print; bad = 1 }
    END { exit bad }' \
    "$work/results.tsv" >"$work/disagree.tsv"; then
  echo "MISMATCH ANVIL_DISAGREES: model, reference and Anvil differ on these cases:" >&2
  cat "$work/disagree.tsv" >&2
  exit 2
fi

mkdir -p "$(dirname "$out")"
stage=$out.tmp.$$
mkdir "$stage"
cp "$work/results.tsv" "$stage/"
jq -n --slurpfile b "$work/binding.json" --arg anvil "$anvil_version" \
  --arg cases "$cases" --arg runtime_sha "$(bytes_sha "$artifacts/runtime.hex")" \
  --argjson source "$source_rel" --arg build_sha "$build_sha" --arg revision "$revision" \
  --argjson model_clean "$model_clean" --arg method "$method" --arg columns "$columns" \
  '{schema: "barchan.anvil-compare/2", result: "agree", k: $b[0].k, kind: $b[0].kind}
    # RFC 0025: name a non-default profile as check.sh does; a default report keeps its original bytes.
    + (if $b[0].profile == "default" then {} else {profile: {name: $b[0].profile, evm: $b[0].evm}} end)
    + {crate: $b[0].crate,
    runtime_bytes_sha256: $runtime_sha, cases: ($cases | tonumber), anvil: $anvil, hardfork: "cancun",
    method: $method, columns: $columns,
    provenance: {revision: $revision, verification_clean: $model_clean, source: $source,
      build_json_sha256: $build_sha,
      invocation: "verification/anvil-compare.sh <artifact-dir> --out <new-dir> [--source <mir-export>]"}}' \
  >"$stage/summary.json"
# Claim the directory atomically, then publish summary.json last: it is the success marker.
mkdir "$out" 2>/dev/null || mismatch REPORT_EXISTS "$out already exists"
mv "$stage/results.tsv" "$out/"
mv "$stage/summary.json" "$out/"
echo "agree: $cases cases, model = reference = Anvil ($kind, k=$k)"
echo "results: $out"
