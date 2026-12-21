#!/usr/bin/env python3
"""List opcodes unmodeled by Evm.lean+Calls.lean, before the first INVALID instruction boundary; report trailing data and 0x5b in it.

Usage: opscan.py LABEL=RUNTIME_HEX...   (each RUNTIME_HEX is a runtime.hex file; LABEL names it in the output)
"""
import sys
MODELED={0x00,0x01,0x02,0x03,0x04,0x06,0x10,0x11,0x14,0x15,0x16,0x17,0x1b,0x1c,0x20,0x30,0x34,0x35,0x36,0x32,0x33,0x38,0x39,0x50,0x51,0x54,0x55,0x52,0x56,0x57,0x5b,0x5f,0xf3,0xfd,
 0x3b,0x3d,0x3e,0x5a,0xf1}  # last five: Calls.lean / Multi.lean
MODELED|=set(range(0x60,0x80))|set(range(0x80,0xa0))|set(range(0xa0,0xa5))
NAMES={0x19:'NOT',0x08:'ADDMOD',0x09:'MULMOD',0x18:'XOR',0x0a:'EXP',0x12:'SLT',0x13:'SGT',0x1d:'SAR',0x1a:'BYTE',0x05:'SDIV',0x07:'SMOD',0x0b:'SIGNEXTEND',0x37:'CALLDATACOPY',0x5e:'MCOPY',0xfa:'STATICCALL',0xfe:'INVALID'}
for arg in sys.argv[1:]:
    label, path = arg.split('=', 1)
    code=bytes.fromhex(open(path).read().strip().removeprefix('0x'))
    i=0; inv=None; un=[]; jd=[]; c39=[]
    while i<len(code):
        op=code[i]
        if op==0xfe: inv=i; break
        if op==0x5b: jd.append(i)
        if op==0x39: c39.append(i)
        if op not in MODELED: un.append((i,NAMES.get(op,hex(op))))
        i+=1+(op-0x5f if 0x60<=op<=0x7f else 0)
    tail=code[inv+1:] if inv is not None else b''
    # model jumpdests over whole code (Evm.jumpdests scans the full list incl. trailing data)
    j=0; alljd=[]
    while j<len(code):
        op=code[j]
        if op==0x5b: alljd.append(j)
        j+=1+(op-0x5f if 0x60<=op<=0x7f else 0)
    extra=[p for p in alljd if inv is not None and p>inv]
    print(f"{label}: {len(code)} B, first INVALID boundary pc={inv}, trailing {len(tail)} B")
    print("  unmodeled before INVALID:", un)
    print("  CODECOPY pcs:", c39)
    print("  trailing data:", tail.hex())
    print("  0x5b bytes in trailing data (raw offsets):", [inv+1+k for k,b in enumerate(tail) if b==0x5b], " jumpdests recognised past INVALID by linear scan:", extra)
