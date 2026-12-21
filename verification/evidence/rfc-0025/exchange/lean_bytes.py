#!/usr/bin/env python3
"""Print the bytes of a `def NAME : List UInt8 := [...]` literal in a Lean file as one hex line.

Usage: lean_bytes.py FILE NAME
run.sh compares the result with the runtime.hex of the build the reproducer claims to describe.
"""
import re
import sys

path, name = sys.argv[1:3]
m = re.search(r"def " + re.escape(name) + r" : List UInt8 := \[(.*?)\]", open(path).read(), re.S)
if not m:
    sys.exit(f"{path}: no List UInt8 literal named {name}")
print(bytes(int(b, 16) for b in re.findall(r"0x([0-9a-fA-F]{2})", m.group(1))).hex())
