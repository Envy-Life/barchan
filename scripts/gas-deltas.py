#!/usr/bin/env python3
"""RFC 0032: print what changed between two `barchan benchmark` reports, as Markdown.

    scripts/gas-deltas.py BASE.json NEW.json

scripts/gas-baseline.sh writes a BASE for the compiler without its gas optimizations. The first table has every row's
receipt gas in both, its verdict in NEW and the number of calls after which a changed deployment has paid for itself:

    none needed  neither the deployment nor the call got dearer
    N            the deployment got dearer, and N calls save at least that much
    never        the deployment got dearer or stayed the same, and the call saves nothing
    until N      the deployment got cheaper and the call dearer: N calls use the saving up

The others have the code sizes, the kinds of work that a row spends less or more on, and the regressions. Two reports are
comparable only if they did the same work, so the script fails if a row, or the gas of its Solidity side, differs:
    gas-deltas: vault_deposit whole: Solidity used 104582 gas in the first report and 104600 in the second
"""

import json
import sys


def rows(report):
    targets = report["targets"]
    found = targets["mandatory"] + targets["failures"] + targets["controls"]
    return {(row["id"], row["scope"]): row for row in found}


def break_even(deployment, call):
    """`deployment` and `call` are gas in the new report less gas in the old one."""
    if deployment <= 0 and call <= 0:
        return "none needed"
    if deployment < 0:
        return f"until {-deployment // call}"
    return "never" if call >= 0 else str(-(deployment // call))


def compare(base, new):
    """The Markdown for two reports. Raises ValueError if they did not measure the same work."""
    for field in ("schema", "toolchain"):
        if base[field] != new[field]:
            raise ValueError(f"the reports differ in `{field}`")
    old, now = rows(base), rows(new)
    if old.keys() != now.keys():
        raise ValueError(f"only one report has {sorted(old.keys() ^ now.keys())}")
    for key, row in now.items():
        name = " ".join(key)
        if "gas" not in row or "gas" not in old[key]:
            raise ValueError(f"{name}: a report has no gas for it")
        if row["workload"] != old[key]["workload"]:
            raise ValueError(f"{name}: the workloads differ")
        was, gas = old[key]["gas"]["solidity"], row["gas"]["solidity"]
        if was != gas:
            raise ValueError(f"{name}: Solidity used {was} gas in the first report and {gas} in the second")
    delta = {key: now[key]["gas"]["barchan"] - old[key]["gas"]["barchan"] for key in now}

    out = ["| Row | Scope | Before | After | Change | Solidity | Verdict | Break-even calls |"]
    out.append("| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |")
    for (name, scope), row in now.items():
        key = (name, scope)
        calls = "" if row["deployment"] == name else break_even(delta[row["deployment"], scope], delta[key])
        gas = row["gas"]
        out.append(
            f"| {row['label']} | {scope} | {old[key]['gas']['barchan']:,} | {gas['barchan']:,} | {delta[key]:+,} "
            f"| {gas['solidity']:,} | {row['verdict']} | {calls} |"
        )

    out += ["", "| Code | Creation bytes | Runtime bytes |", "| --- | ---: | ---: |"]
    sizes = [(c["name"], b, c) for b, c in zip(base["contracts"], new["contracts"]) if c["language"] == "barchan"]
    for key, row in now.items():
        if "code" in row and key[1] == "subject":
            sizes.append((row["label"], old[key]["code"]["barchan"], row["code"]["barchan"]))
    for name, was, code in sizes:
        cells = (f"{was[f]:,} → {code[f]:,} ({code[f] - was[f]:+,})" for f in ("creation_bytes", "runtime_bytes"))
        out.append(f"| {name} | {' | '.join(cells)} |")

    kinds = list(next(iter(now.values()))["by_work"]["barchan"])
    out += ["", f"| Row | Scope | {' | '.join(kinds)} | refund |", f"| --- | --- |{' ---: |' * (len(kinds) + 1)}"]
    for key, row in now.items():
        was = old[key]
        cells = [row["by_work"]["barchan"][kind] - was["by_work"]["barchan"][kind] for kind in kinds]
        cells.append(was["refund"]["barchan"] - row["refund"]["barchan"])
        if sum(cells) != delta[key]:
            raise ValueError(f"{' '.join(key)}: the kinds of work change by {sum(cells)} and the gas by {delta[key]}")
        out.append(f"| {row['label']} | {key[1]} | {' | '.join(f'{cell:+,}' for cell in cells)} |")

    dearer = [f"- {now[key]['label']} ({key[1]}): {change:+,}" for key, change in delta.items() if change > 0]
    out += ["", f"Regressions: {len(dearer) or 'none'}", *dearer]
    return "\n".join(out)


def main():
    if len(sys.argv) != 3:
        sys.exit("usage: scripts/gas-deltas.py BASE.json NEW.json")
    reports = []
    for path in sys.argv[1:]:
        with open(path, encoding="utf-8") as file:
            reports.append(json.load(file))
    try:
        print(compare(*reports))
    except ValueError as why:
        sys.exit(f"gas-deltas: {why}")


if __name__ == "__main__":
    main()
