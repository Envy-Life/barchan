#!/usr/bin/env python3
"""Which opcodes outside Evm.lean + Calls.lean does each optimized swap actually execute, and at which pcs?

Usage: path_cover.py RPC_URL DEFAULT_DIR OPT_DIR   (reuses exchange_compare.py's setup through import)
Traces every scenario's swap with Anvil's struct logger and attributes each step to the executing contract
(depth 1 = pool, depth 2 = the token the current CALL entered).
"""
import os, sys
UNMODELED = {"NOT", "ADDMOD", "MULMOD", "XOR", "EXP", "SLT", "SGT", "SAR", "BYTE", "SDIV", "SMOD", "SIGNEXTEND",
             "CALLDATACOPY", "MCOPY", "STATICCALL", "INVALID"}
# exchange_compare.py reads the same arguments at load; drop its final main() call to reuse only its setup.
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "exchange_compare.py")).read().replace("\nmain()\n", "\n")
ec = {}; exec(compile(src, "exchange_compare.py", "exec"), ec)
accts = ec["rpc"]("eth_accounts")[:2]
base = ec["rpc"]("evm_snapshot")
for build in ("default", "opt200"):
    for order in (("token", "token_alt"), ("token_alt", "token")):
        for direction, mn in (("x", 906), ("x", 907), ("y", 9), ("y", 10)):
            ec["rpc"]("evm_revert", [base]); base = ec["rpc"]("evm_snapshot")
            r = ec["run"](build, order, direction, mn, accts)
            names = {v.lower(): k for k, v in r["addresses"].items()}
            h = ec["rpc"]("eth_getBlockByNumber", ["latest", False])["transactions"][0]
            t = ec["rpc"]("debug_traceTransaction", [h, {"enableMemory": False, "disableStack": False}])
            stack_of = ["P"]; hits = {}; ops = {}
            for lg in t["structLogs"]:
                while len(stack_of) > lg["depth"]: stack_of.pop()
                who = stack_of[-1]
                if lg["op"] in UNMODELED or lg["op"] == "CODECOPY":
                    hits.setdefault(f"{who}:{lg['op']}", set()).add(lg["pc"])
                ops[who] = ops.get(who, 0) + 1
                if lg["op"] == "CALL":
                    callee = "0x" + format(int(lg["stack"][-2], 16), "040x")
                    stack_of.append(names.get(callee, callee))
            print(f"{build:7} {order[0]:9}/{order[1]:9} swap{direction.upper()} min {mn:3}: steps {ops}; non-base/CODECOPY executed: "
                  + (", ".join(f"{k}@{sorted(v)}" for k, v in sorted(hits.items())) or "none"))
