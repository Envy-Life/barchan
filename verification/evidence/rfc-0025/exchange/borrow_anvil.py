#!/usr/bin/env python3
"""Anvil counterpart of Repro25's token theorems: transfer(recip, 1) from a balance of exactly 2^128 (low limb 0).
Usage: borrow_anvil.py RPC_URL DEFAULT_DIR OPT_DIR   (needs anvil --steps-tracing)"""
import os
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "exchange_compare.py")).read().replace("\nmain()\n", "\n")
ec = {}; exec(compile(src, "exchange_compare.py", "exec"), ec); rpc = ec["rpc"]
a, b = rpc("eth_accounts")[:2]
base = rpc("evm_snapshot")
for build, load in (("default", ec["load_default"]), ("opt200", ec["load_opt"])):
    rpc("evm_revert", [base]); base = rpc("evm_snapshot")
    _, rc = ec["send"](a, None, load("token") + ec["addr"](a) + ec["word"](2**128))
    X = rc["contractAddress"]
    h, rc = ec["send"](a, X, ec["sel"]("transfer(address,uint256)") + ec["addr"](b) + ec["word"](1))
    t = rpc("debug_traceTransaction", [h, {}])
    nots = sorted({lg["pc"] for lg in t["structLogs"] if lg["op"] == "NOT"})
    bal = lambda who: int(rpc("eth_call", [{"to": X, "data": "0x" + ec["sel"]("balanceOf(address)") + ec["addr"](who)}, "latest"]), 16)
    print(f"{build}: status={int(rc['status'],16)} return={t['returnValue']} gas={int(rc['gasUsed'],16)} logs={len(rc['logs'])} "
          f"bal(a)={bal(a)} (2^128-1={2**128-1}) bal(b)={bal(b)} NOT pcs executed={nots}")
