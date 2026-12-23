"""Recount a compat report from the case and inventory files alone: reconcile.py SUITE_DIR OUT_DIR"""
import collections
import glob
import hashlib
import itertools
import json
import os
import sys

suite, out = sys.argv[1:3]
report = json.load(open(f"{out}/report.json"))
bad = []


def check(ok, text):
    if not ok:
        bad.append(text)


caps = {}
for f in sorted(glob.glob(f"{suite}/inventory/*.json")):
    inv = json.load(open(f))
    for c in inv["capabilities"]:
        check(c["id"] not in caps, f"capability twice: {c['id']}")
        caps[c["id"]] = inv["area"]
for f in sorted(glob.glob(f"{suite}/inventory/*.json")):
    for s in json.load(open(f))["sections"]:
        check(set(s["capabilities"]) <= set(caps) and (s["capabilities"] or s.get("note")), f"section {s['docs']}")

cases, expected = {}, set()
for f in sorted(glob.glob(f"{suite}/cases/**/*.json", recursive=True)):
    c = json.load(open(f))
    check(os.path.relpath(f, f"{suite}/cases")[:-5] == c["id"], f"id of {f}")
    check(c["capability"] in caps, f"capability of {c['id']}")
    cases[c["id"]] = c
    parts = c["components"]
    gap = any("gap" in p for p in parts.values())
    names = sorted(n for n, p in parts.items() if p.get("barchan") != {"reference": True})
    subsets = [()] if gap else [s for k in range(1, len(names) + 1) for s in itertools.combinations(names, k)]
    if c["class"] in ("tool-output", "compile-rejection"):
        subsets = [subsets[-1] if subsets else ()]  # nothing is deployed, so one run replaces them all
    expected |= {(c["id"], p, s) for p in ("default", "optimized") for s in subsets}
check({c["capability"] for c in cases.values()} == set(caps), "a capability without a case")

got, tally = collections.Counter(), collections.Counter()
for c in report["cases"]:
    src = cases.get(c["id"])
    check(src is not None, f"unknown case {c['id']}")
    for r in c["runs"]:
        got[(c["id"], r["profile"], tuple(sorted(r["substitution"])))] += 1
        tally[r["outcome"]] += 1
        for f in (r["files"] or {}).values():
            f = f if isinstance(f, str) else f.get("path", "")
            check(os.path.exists(f"{out}/{f}"), f"no file {f}")
        if src:
            gap = any("gap" in p for p in src["components"].values())
            check((r["outcome"] == "missing") == gap or r["outcome"] in ("failed", "skipped", "tool-failure"), f"gap {c['id']}")
            declared = src.get("differs", {}).get("status")
            check(r["outcome"] not in ("partial", "deliberately-different") or r["outcome"] == declared, f"differs {c['id']}")
    if src:
        check(bool(c["mandatory"]) == bool(src.get("mandatory")), f"mandatory {c['id']}")
check(set(got) == expected, f"runs: absent {sorted(expected - set(got))[:5]} extra {sorted(set(got) - expected)[:5]}")
check(all(n == 1 for n in got.values()), "a run twice")
t = report["totals"]
check(t["outcomes"] == len(expected) == sum(tally.values()), "outcome total")
check({k: v for k, v in t["outcomes_by_verdict"].items() if v} == dict(tally), "outcomes by verdict")
check(t["cases"] == len(cases), "case total")
mandatory = {i for i, c in cases.items() if c.get("mandatory")}
check(t["mandatory_cases"] == len(mandatory), "mandatory total")
check(t["capabilities"] == len(caps), "capability total")
blocked = sum(r["outcome"] != "matched" for c in report["cases"] if c["mandatory"] for r in c["runs"])
unmatched = {c["id"] for c in report["cases"] if c["mandatory"] and any(r["outcome"] != "matched" for r in c["runs"])}
freeze = f"{suite}/FREEZE"
if os.path.exists(freeze):
    n = 0
    for line in open(freeze):
        digest, name = line.rstrip("\n").split("  ", 1)
        n += 1
        if os.path.exists(f"{suite}/{name}"):
            check(hashlib.sha256(open(f"{suite}/{name}", "rb").read()).hexdigest() == digest, f"FREEZE {name}")
        else:
            bad.append(f"FREEZE lists absent {name}")
    print("FREEZE lines", n)
print("cases", len(cases), "capabilities", len(caps), "runs", len(expected), dict(tally))
print("mandatory", len(mandatory), "unmatched", len(unmatched), "blocking runs", blocked, "reported blockers", len(report["parity"]["blockers"]))
print("\n".join(["PROBLEMS"] + bad) if bad else "reconciled")
sys.exit(bool(bad))
