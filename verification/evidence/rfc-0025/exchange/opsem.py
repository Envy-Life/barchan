#!/usr/bin/env python3
"""NOT and ADDMOD on Anvil vs the candidate model rules an extension of Evm.lean would need.

Usage: opsem.py RPC_URL
Candidate rules (not in the repo): NOT a = 2^256 - 1 - a (BitVec complement `~~~a`);
ADDMOD a b n = 0 if n = 0 else (a + b) mod n computed over naturals (no 2^256 wrap of a + b).
Each case runs init code `PUSH32 n PUSH32 b PUSH32 a ADDMOD|NOT PUSH0 MSTORE PUSH1 32 PUSH0 RETURN` via eth_call.
"""
import json, sys, urllib.request
RPC = sys.argv[1]; M = 2**256 - 1
def rpc(m, p):
    r = json.load(urllib.request.urlopen(urllib.request.Request(RPC, json.dumps({"jsonrpc": "2.0", "id": 1, "method": m, "params": p}).encode(), {"Content-Type": "application/json"})))
    if "error" in r: raise RuntimeError(r["error"])
    return r["result"]
def p32(v): return "7f" + format(v, "064x")
def run(code): return int(rpc("eth_call", [{"data": "0x" + code}, "latest"]), 16)
TAIL = "5f5260205ff3"
ok = True
for a in (0, 1, 2**255, M - 1, M):
    got, want = run(p32(a) + "19" + TAIL), M - a
    ok &= got == want; print(f"NOT {a:#x}: anvil={got:#x} model={want:#x} {'ok' if got == want else 'MISMATCH'}")
cases = [(0, 0, 0), (5, 7, 0), (M, M, 0), (M, 1, 2**256 - 1), (M, M, M), (M, 1, 7), (M, M, 2**255 + 1), (3, 4, 5),
         (2**200, 2**200, 2**64), (123, 0, 2**64), (2**128 + 5, 0, 2**64), (1, 2, 1)]
for a, b, n in cases:
    got = run(p32(n) + p32(b) + p32(a) + "08" + TAIL)
    want = 0 if n == 0 else (a + b) % n
    wrap = 0 if n == 0 else ((a + b) % 2**256) % n
    ok &= got == want
    print(f"ADDMOD a={a:#x} b={b:#x} n={n:#x}: anvil={got:#x} model={want:#x}{' (a wrapping add would give ' + hex(wrap) + ')' if wrap != want else ''} {'ok' if got == want else 'MISMATCH'}")
print("ALL AGREE" if ok else "DISAGREEMENT")
