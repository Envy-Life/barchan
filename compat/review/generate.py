"""Writes the suite's inventory and case files beside this script. Deterministic, and it runs nothing."""
import json
import pathlib

import exchange
import fuzz
import programs

HERE = pathlib.Path(__file__).parent
TITLES = {"exchange": "Unseen swaps, liquidity and token histories", "rollback": "A failure after a successful inner transfer",
          "programs": "Unseen .barchan programs"}


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=1) + "\n")


assert programs.keccak(b"").hex().startswith("c5d2460186f7233c927e7db2dcc703c0")
for old in HERE.glob("cases/**/*.json"):
    old.unlink()
for case in [*exchange.cases(), *programs.cases()]:
    write(HERE / f"cases/{case['id']}.json", {"schema": "barchan.compat-case/1", "mandatory": True, **case})
for seed in range(1, 13):
    name, barchan, solidity, case = fuzz.case(seed)
    write(HERE / f"cases/fuzz/{name}.json", {"schema": "barchan.compat-case/1", "mandatory": True, **case})
    (HERE / f"cases/fuzz/{name}.barchan").write_text(barchan)
    (HERE / f"cases/fuzz/{name}.sol").write_text(solidity)
write(HERE / "inventory/review.json", {
    "schema": "barchan.compat-inventory/1", "area": "review",
    "sections": [{"docs": "docs/rfcs/0029-compat.md", "capabilities": [f"review.{k}" for k in TITLES]}],
    "capabilities": [{"id": f"review.{k}", "title": t, "owner": "COMPAT3"} for k, t in TITLES.items()]})
