#!/usr/bin/env python3
"""RFC 0025 exchange comparison: default vs solc-opt-200 builds of (pool, token, token_alt) on a loopback Anvil.

Usage: exchange_compare.py RPC_URL DEFAULT_DIR OPT_DIR [RESULTS_JSON]
  DEFAULT_DIR and OPT_DIR are `rattle-evm build` output roots holding {pool,token,token_alt}/, built with
  `--profile default` and `--profile optimized`; each build.json must record that profile.
  RESULTS_JSON (default exchange_results.json) receives every transaction's status, gas, output and logs.
Stdlib only. Every scenario starts from the same genesis snapshot, so contract addresses agree across builds.
Expected outcomes come from the swap quote transcribed from src/oracle/pool_math.rs (floor(997 d y / (1000 x + 997 d)),
reverting when out == 0 or out < minOut), not from either build.
"""
import json, sys, time, urllib.request

RPC, DEF, OPT = sys.argv[1:4]
RESULTS = sys.argv[4] if len(sys.argv) > 4 else "exchange_results.json"
SUPPLY = 10384593717069655257060992658440192  # 2^113, as in rattle/examples/pool/SCENARIOS
TO_B = 2417851639229258349412352               # 2^81
RX, RY, D = 1000, 10000, 100
_id = 0

def rpc(method, params=()):
    global _id; _id += 1
    req = urllib.request.Request(RPC, json.dumps({"jsonrpc": "2.0", "id": _id, "method": method, "params": list(params)}).encode(),
                                 {"Content-Type": "application/json"})
    r = json.load(urllib.request.urlopen(req))
    if "error" in r: raise RuntimeError(f"{method}: {r['error']}")
    return r["result"]

def sel(sig): return rpc("web3_sha3", ["0x" + sig.encode().hex()])[2:10]
def word(v): return format(v, "064x")
def addr(a): return word(int(a, 16))

def load(root, c, profile):
    evm = json.load(open(f"{root}/{c}/build.json"))["evm"]
    if evm.get("profile", "default") != profile:
        raise SystemExit(f"{root}/{c} is not a {profile} build: {evm}")
    return open(f"{root}/{c}/creation.hex").read().strip().removeprefix("0x")
def load_default(c): return load(DEF, c, "default")
def load_opt(c): return load(OPT, c, "optimized")

def model_out(x, y, d, mn):
    num, den = 997 * d * y, 1000 * x + 997 * d
    out = num // den
    return out if out > 0 and out >= mn else None

def send(frm, to, data, gas=3_000_000):
    tx = {"from": frm, "data": "0x" + data, "gas": hex(gas)}
    if to: tx["to"] = to
    h = rpc("eth_sendTransaction", [tx])
    for _ in range(200):
        rc = rpc("eth_getTransactionReceipt", [h])
        if rc: break
        time.sleep(0.02)
    else: raise RuntimeError(f"no receipt for {h}")
    return h, rc

def trace(h):
    call = rpc("debug_traceTransaction", [h, {"tracer": "callTracer"}])
    pre = rpc("debug_traceTransaction", [h, {"tracer": "prestateTracer"}])
    return call, pre

def run(build, order, direction, minout, accts):
    a, b = accts
    load = load_default if build == "default" else load_opt
    xname, yname = order
    txs = []
    def tx(label, frm, to, data):
        h, rc = send(frm, to, data)
        call, pre = trace(h)
        txs.append({"label": label, "status": int(rc["status"], 16), "gas": int(rc["gasUsed"], 16),
                    "output": call.get("output", "0x"), "error": call.get("error"),
                    "logs": [(l["address"], l["topics"], l["data"]) for l in rc["logs"]], "pre": pre,
                    "contract": rc.get("contractAddress")})
        return rc
    X = tx(f"deploy X ({xname})", a, None, load(xname) + addr(a) + word(SUPPLY))["contractAddress"]
    Y = tx(f"deploy Y ({yname})", a, None, load(yname) + addr(a) + word(SUPPLY))["contractAddress"]
    P = tx("deploy P (pool)", a, None, load("pool") + addr(X) + addr(Y))["contractAddress"]
    S = {k: sel(v) for k, v in {"transfer": "transfer(address,uint256)", "approve": "approve(address,uint256)",
         "seed": "seed(uint256,uint256)", "x": "swapXForY(uint256,uint256)", "y": "swapYForX(uint256,uint256)"}.items()}
    tx("transfer X a->b", a, X, S["transfer"] + addr(b) + word(TO_B))
    tx("transfer Y a->b", a, Y, S["transfer"] + addr(b) + word(TO_B))
    tx("approve X a P 1000", a, X, S["approve"] + addr(P) + word(RX))
    tx("approve Y a P 10000", a, Y, S["approve"] + addr(P) + word(RY))
    tx("seed P 1000 10000", a, P, S["seed"] + word(RX) + word(RY))
    tin = X if direction == "x" else Y
    tx(f"approve {'X' if direction == 'x' else 'Y'} b P {D}", b, tin, S["approve"] + addr(P) + word(D))
    # Storage of every slot any transaction touched, just before and just after the swap.
    touched = {}
    for t in txs:
        for acct, st in t["pre"].items():
            touched.setdefault(acct.lower(), set()).update(st.get("storage", {}).keys())
    def snapshot_storage(slots):
        return {acct: {s: rpc("eth_getStorageAt", [acct, s, "latest"]) for s in sorted(ss)} for acct, ss in sorted(slots.items())}
    pre_swap = snapshot_storage({k: v for k, v in touched.items() if v})
    swap = tx(f"swap{direction.upper()} b {D} min {minout}", b, P, S[direction] + word(D) + word(minout))
    for acct, st in txs[-1]["pre"].items():
        touched.setdefault(acct.lower(), set()).update(st.get("storage", {}).keys())
    touched = {k: v for k, v in touched.items() if v}
    post = snapshot_storage(touched)
    before = {acct: {s: txs[-1]["pre"].get(acct, txs[-1]["pre"].get(acct.lower(), {})).get("storage", {}).get(s) for s in ss}
              for acct, ss in post.items()}
    codes = {n: rpc("eth_getCode", [v, "latest"]) for n, v in (("X", X), ("Y", Y), ("P", P))}
    for t in txs: del t["pre"]
    return {"addresses": {"X": X, "Y": Y, "P": P}, "txs": txs, "pre_swap": pre_swap, "post": post,
            "swap_pre_accessed": {a_: {s: v for s, v in d.items() if v is not None} for a_, d in before.items()},
            "code_bytes": {n: (len(c) - 2) // 2 for n, c in codes.items()}}

def main():
    accts = rpc("eth_accounts")[:2]
    base = rpc("evm_snapshot")
    results, lines, ok_all = {}, [], True
    orders = [("token", "token_alt"), ("token_alt", "token")]
    scen = [("x", 906), ("x", 907), ("y", 9), ("y", 10)]
    for order in orders:
        for direction, mn in scen:
            x, y = (RX, RY) if direction == "x" else (RY, RX)
            exp = model_out(x, y, D, mn)
            key = f"{order[0]}/{order[1]} swap{direction.upper()} min {mn}"
            r = {}
            for build in ("default", "opt200"):
                rpc("evm_revert", [base]); base = rpc("evm_snapshot")
                r[build] = run(build, order, direction, mn, accts)
            results[key] = r
            d, o = r["default"], r["opt200"]
            sd, so = d["txs"][-1], o["txs"][-1]
            # Gate on the independent model.
            def model_ok(s):
                if exp is None: return s["status"] == 0 and s["logs"] == [] and s["output"] == "0x"
                return s["status"] == 1 and int(s["output"], 16) == exp and len(s["logs"]) == 3
            same_addr = d["addresses"] == o["addresses"]
            # A deployment's callTracer output is the installed runtime, which differs by construction: compare it
            # for calls only. Status, error and ordered logs are compared for every transaction, deployments included.
            calls = lambda r_: [t["output"] for t in r_["txs"] if not t["contract"]]
            same = {k: [t[k] for t in d["txs"]] == [t[k] for t in o["txs"]] for k in ("status", "error", "logs")}
            same["call_outputs"] = calls(d) == calls(o)
            same["storage"] = d["post"] == o["post"]
            zero = "0x" + "0" * 64
            no_write = (sd["status"] == 1) or all(o["post"][a_][s] == o["pre_swap"].get(a_, {}).get(s, zero)
                                                  for a_ in o["post"] for s in o["post"][a_])
            ok = model_ok(sd) and model_ok(so) and same_addr and all(same.values()) and no_write
            ok_all &= ok
            lines.append(f"{key}: model={'revert' if exp is None else exp} | default status={sd['status']} out={sd['output']} logs={len(sd['logs'])} gas={sd['gas']}"
                         f" | opt200 status={so['status']} out={so['output']} logs={len(so['logs'])} gas={so['gas']}"
                         f" | same addrs={same_addr} {same} revert_no_write={no_write} | {'PASS' if ok else 'FAIL'}")
            lines.append("    setup gas default/opt200: " + ", ".join(f"{a_['label']}={a_['gas']}/{b_['gas']}" for a_, b_ in zip(d["txs"][:-1], o["txs"][:-1])))
            lines.append(f"    runtime bytes default={d['code_bytes']} opt200={o['code_bytes']}; touched slots compared: "
                         + ", ".join(f"{k[:10]}..:{len(v)}" for k, v in d["post"].items()))
    json.dump(results, open(RESULTS, "w"), indent=1, default=list)
    print("\n".join(lines)); print("ALL PASS" if ok_all else "SOME FAIL")
    sys.exit(0 if ok_all else 1)

main()
