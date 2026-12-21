#!/usr/bin/env python3
"""RFC 0025: deployment and call gas of counter and add_two in both profiles, on one loopback Anvil node.

Usage: counter_gas.py RPC_URL DEFAULT_DIR OPT_DIR
DEFAULT_DIR and OPT_DIR are `rattle-evm build` roots holding counter/ and add_two/ built with each profile.
Expected outcomes follow the RFC, independently of either build: increment(x) returns x + k for k = 1 (counter)
or 2 (add_two) when x + k <= 255 and reverts otherwise. Each call is a mined transaction; the returned word
comes from eth_call on the same state. Exits 1 if any outcome differs. Stdlib only.
"""
import json
import sys
import time
import urllib.request

RPC, DEF, OPT = sys.argv[1:4]


def rpc(method, params=()):
    req = urllib.request.Request(RPC, json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": list(params)}).encode(),
                                 {"Content-Type": "application/json"})
    r = json.load(urllib.request.urlopen(req))
    if "error" in r:
        return {"error": r["error"]}
    return r["result"]


def send(frm, to, data):
    tx = {"from": frm, "data": "0x" + data, "gas": hex(3_000_000)}
    if to:
        tx["to"] = to
    h = rpc("eth_sendTransaction", [tx])
    for _ in range(200):
        rc = rpc("eth_getTransactionReceipt", [h])
        if rc:
            return rc
        time.sleep(0.02)
    raise RuntimeError(f"no receipt for {h}")


sel = rpc("web3_sha3", ["0x" + b"increment(uint8)".hex()])[2:10]
frm = rpc("eth_accounts")[0]
base = rpc("evm_snapshot")
ok = True
print("crate\tprofile\tcreation_bytes\truntime_bytes\tdeploy_gas\tcall\texpected\tstatus\treturned\tgas")
for crate, k in (("counter", 1), ("add_two", 2)):
    for profile, root in (("default", DEF), ("optimized", OPT)):
        rpc("evm_revert", [base])
        base = rpc("evm_snapshot")
        evm = json.load(open(f"{root}/{crate}/build.json"))["evm"]
        if evm.get("profile", "default") != profile:
            sys.exit(f"{root}/{crate} is not a {profile} build")
        creation = open(f"{root}/{crate}/creation.hex").read().strip().removeprefix("0x")
        runtime = open(f"{root}/{crate}/runtime.hex").read().strip().removeprefix("0x")
        rc = send(frm, None, creation)
        addr, deploy_gas = rc["contractAddress"], int(rc["gasUsed"], 16)
        for x in sorted({254 - k, 255 - k, 256 - k, 255}):
            data = sel + format(x, "064x")
            expected = x + k if x + k <= 255 else None
            call = rpc("eth_call", [{"from": frm, "to": addr, "data": "0x" + data}, "latest"])
            rc = send(frm, addr, data)
            status = int(rc["status"], 16)
            returned = int(call, 16) if isinstance(call, str) and call != "0x" else None
            good = (status == 1 and returned == expected) if expected is not None else (status == 0 and returned is None)
            ok &= good
            print(f"{crate}\t{profile}\t{len(creation) // 2}\t{len(runtime) // 2}\t{deploy_gas}\tincrement({x})\t"
                  f"{'revert' if expected is None else expected}\t{status}\t{'-' if returned is None else returned}\t"
                  f"{int(rc['gasUsed'], 16)}" + ("" if good else "\tMISMATCH"))
print("ALL AGREE" if ok else "DISAGREEMENT")
sys.exit(0 if ok else 1)
