#!/usr/bin/env bash
# Compare the model's step rules for the RFC 0008 stage 3, RFC 0018, RFC 0026 and RFC 0033 opcodes with Anvil.
#
#   verification/opcodes.sh --out <new-results-dir>
#
# `barchan-verify opcodes` prints each conformance program of BarchanVerify/Conformance.lean with the
# model's result, and `barchan-verify opcode-accounts` the accounts the call programs reach; those are
# installed first with `anvil_setCode` at the addresses the model uses. Each program is installed at the same fixed address on a private loopback Anvil
# node with `anvil_setCode`, then run by `eth_call` and by a mined transaction. The script compares
# the return or revert data and, for a successful program, every log of the receipt in order: its
# address, topics and data. Any other halt of the model must be an Anvil error and a failed receipt.
#
# Exit 0 writes `results.tsv` and `summary.json`. Any disagreement prints the rows and exits 2 without
# results. The model runs with Keccak.keccak256, so the KECCAK256 rows also check that implementation.
set -euo pipefail

# shellcheck source=verification/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

usage="usage: opcodes.sh --out <dir>"
[[ $# -eq 2 && $1 == --out && -n $2 ]] || die "$usage"
out=$(fresh_out "$2")

use_pinned_lean
require_tools python3 jq git
require_anvil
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
"$here/.lake/build/bin/barchan-verify" opcodes >"$work/cases.tsv"

start_node "$work/anvil.log"

# The address Conformance.address names; the model's logs carry it.
address=0x00000000000000000000000000000000c0ffee00
from=0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
gas=0x1000000

"$here/.lake/build/bin/barchan-verify" opcode-accounts >"$work/accounts.tsv"
python3 - "$url" "$address" "$from" "$gas" "$work/accounts.tsv" "$work/cases.tsv" "$work/results.tsv" <<'PY'
import http.client
import json
import sys
import time
import urllib.parse

url, address, sender, gas, accounts_path, cases_path, out_path = sys.argv[1:]
parsed = urllib.parse.urlparse(url)
conn = http.client.HTTPConnection(parsed.hostname, parsed.port, timeout=30)
req_id = 0

def die(msg):
    sys.stderr.write(f"error: {msg}\n")
    sys.exit(1)

def rpc(method, params):
    global req_id
    req_id += 1
    body = json.dumps({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params})
    conn.request("POST", "/", body=body, headers={"Content-Type": "application/json"})
    resp = conn.getresponse()
    raw = resp.read()
    if resp.status != 200:
        die(f"{method} HTTP {resp.status}")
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

with open(accounts_path, "r", encoding="utf-8") as f:
    for line in f:
        line = line.rstrip("\n")
        if not line:
            continue
        account, code = line.split("\t")
        if "error" in rpc("anvil_setCode", [account, code]):
            die(f"anvil_setCode failed for {account}")
        installed = rpc("eth_getCode", [account, "latest"]).get("result")
        if installed != code:
            die(f"the node did not install the code of {account}")

tx = {"from": sender, "to": address, "data": "0x", "gas": gas}
with open(cases_path, "r", encoding="utf-8") as fin, open(out_path, "w", encoding="utf-8") as fout:
    fout.write("name\tcode\tmodel\tanvil\n")
    for line in fin:
        line = line.rstrip("\n")
        if not line:
            continue
        name, code, model = line.split("\t")
        if "error" in rpc("anvil_setCode", [address, code]):
            die(f"anvil_setCode failed for {name}")
        outcome = call_outcome(rpc("eth_call", [tx, "latest"]))
        tx_hash = rpc("eth_sendTransaction", [tx]).get("result") or ""
        if not tx_hash:
            die(f"the transaction for {name} was not accepted")
        receipt = None
        for _ in range(100):
            receipt = rpc("eth_getTransactionReceipt", [tx_hash]).get("result")
            if receipt is not None:
                break
            time.sleep(0.002)
        if receipt is None:
            die(f"receipt for {name} was not mined")
        status = receipt.get("status", "")
        if outcome.startswith("return"):
            if status != "0x1":
                outcome = f"{outcome} receipt-status={status}"
            logs = "".join(
                " log " + log["address"] + "".join(" " + t for t in log["topics"]) + " data=" + log["data"]
                for log in receipt.get("logs", [])
            )
            outcome += logs
        elif outcome.startswith("error"):
            # The model reports every halt other than a return or revert as `failed`.
            if status == "0x0":
                outcome = "failed"
            else:
                outcome = f"{outcome} receipt-status={status}"
        else:
            if status != "0x0":
                outcome = f"{outcome} receipt-status={status}"
        fout.write(f"{name}\t{code}\t{model}\t{outcome}\n")
PY

cases=$(($(wc -l <"$work/results.tsv") - 1))
[[ $cases -gt 0 ]] || die "barchan-verify printed no programs"
if ! awk -F'\t' 'NR > 1 && $3 != $4 { print; bad = 1 } END { exit bad }' "$work/results.tsv" >"$work/disagree.tsv"; then
  echo "MISMATCH ANVIL_DISAGREES: the model and Anvil differ on these programs:" >&2
  cat "$work/disagree.tsv" >&2
  exit 2
fi

mkdir -p "$(dirname "$out")"
stage=$out.tmp.$$
mkdir "$stage"
cp "$work/results.tsv" "$stage/"
jq -n --arg anvil "$anvil_version" --arg cases "$cases" --arg revision "$revision" --argjson model_clean "$model_clean" \
  '{schema: "barchan.opcodes/2", result: "agree", cases: ($cases | tonumber), anvil: $anvil, hardfork: "cancun",
    method: "anvil_setCode of the called accounts and of each program at fixed addresses, then eth_call and a mined transaction on loopback",
    columns: "name, code, model (BarchanVerify.Evm.runXTx with Keccak.keccak256 and Conformance.env), anvil (eth_call outcome and receipt logs)",
    provenance: {revision: $revision, verification_clean: $model_clean,
      invocation: "verification/opcodes.sh --out <new-dir>"}}' \
  >"$stage/summary.json"
mkdir "$out" 2>/dev/null || mismatch REPORT_EXISTS "$out already exists"
mv "$stage/results.tsv" "$out/"
mv "$stage/summary.json" "$out/"
echo "agree: $cases programs, model = Anvil"
echo "results: $out"
