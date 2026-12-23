#!/usr/bin/env python3
"""Check that the project's former name has not come back (RFC 0028).

    python3 -I scripts/check-names.py [DIR]...

With no argument, scans every tracked path, symlink target and text file outside the Rattle submodule. Each DIR (for
example an evidence report's `artifacts/`) is scanned in full, with paths taken relative to DIR: generated output has no historical records.

The former names are `rattle-evm` in any spelling (`rattle_evm`, `RATTLE_EVM`, `RattleEvm`, `rattle evm`), the
Lean library `RattleVerify` and `rattle-verify`, and the old skill names `rattle-rfc`, `rattle-review` and
`rattle-cognitive-rust`. Rattle itself, the upstream language, is not a former name.

A tracked file may keep a former name only if ALLOWED lists it, with the reason. Prints `check-names: ok` and
exits 0, or prints one `path:line: former name` line per hit and exits 1. Replace the name with `barchan`,
`BARCHAN`, `Barchan` or `BarchanVerify`; see docs/migrating-to-barchan.md.
"""

import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FORMER = re.compile(
    r"rattle[-_ ]?evm|RattleVerify|rattle[-_]verify|rattle-(?:rfc|review|cognitive-rust)", re.IGNORECASE
)

# Tracked files that keep former names on purpose.
ALLOWED = [
    # Historical records: past RFCs, findings and notes describe the project as it was.
    (re.compile(r"^docs/rfcs/\d{4}-[^/]+\.md$"), "historical RFC"),
    (re.compile(r"^docs/rfcs/wave-\d+\.md$"), "historical wave plan"),
    (re.compile(r"^docs/rfc-\d{4}-[^/]+\.md$"), "historical findings"),
    # Dated evidence keeps its original identities; replay it at its recorded revision.
    (re.compile(r"^verification/evidence/(wave-3|rfc-0019|rfc-0020|rfc-0025)/"), "dated evidence"),
    # Recognizing and rejecting the former names, and explaining the move.
    (re.compile(r"^src/legacy\.rs$"), "rejects former names"),
    (re.compile(r"^tests/(developer_experience|program_verification|translator)\.rs$"), "rejection tests"),
    (re.compile(r"^docs/migrating-to-barchan\.md$"), "migration guide"),
    (re.compile(r"^verification/evidence/rfc-0028/"), "migration acceptance run, which feeds Barchan the former names"),
    (re.compile(r"^scripts/check-names\.py$"), "this check"),
]


def tracked():
    out = subprocess.run(
        ["git", "-C", ROOT, "ls-files", "-z"], capture_output=True, check=True
    ).stdout.decode()
    return [p for p in out.split("\0") if p and not p.startswith("vendor/")]


def scan_file(path, label):
    try:
        with open(path, "rb") as f:
            data = f.read()
    except (IsADirectoryError, FileNotFoundError):
        return []
    if b"\0" in data:
        return []
    hits = []
    for n, line in enumerate(data.decode("utf-8", "replace").splitlines(), 1):
        m = FORMER.search(line)
        if m:
            hits.append(f"{label}:{n}: former name `{m.group(0)}`")
    return hits


def link_target_within(link, top):
    """The part of LINK's target that the scan is responsible for.

    A relative target is checked whole. An absolute one (a project overlay points into its installation) is
    checked only below TOP: the directories above it belong to the machine, not to the output.
    """
    target = os.readlink(link)
    if not os.path.isabs(target):
        return target
    top = os.path.abspath(top)
    if os.path.commonpath([top, target]) == top:
        return os.path.relpath(target, top)
    return ""


def main(args):
    problems = []
    if args:
        for top in args:
            for dirpath, dirnames, filenames in os.walk(top):
                for name in dirnames + filenames:
                    full = os.path.join(dirpath, name)
                    rel = os.path.relpath(full, top)
                    label = os.path.join(top, rel)
                    if FORMER.search(rel):
                        problems.append(f"{label}: former name in path")
                    if os.path.islink(full):
                        if FORMER.search(link_target_within(full, top)):
                            problems.append(f"{label}: former name in symlink target")
                    elif name in filenames:
                        problems.extend(scan_file(full, label))
    else:
        for rel in tracked():
            if any(pattern.match(rel) for pattern, _ in ALLOWED):
                continue
            if FORMER.search(rel):
                problems.append(f"{rel}: former name in path")
            full = os.path.join(ROOT, rel)
            if os.path.islink(full):
                if FORMER.search(os.readlink(full)):
                    problems.append(f"{rel}: former name in symlink target")
            else:
                problems.extend(scan_file(full, rel))
    if problems:
        print("\n".join(problems))
        return 1
    print("check-names: ok")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
