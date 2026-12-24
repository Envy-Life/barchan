#!/usr/bin/env bash
# Compare specifications with the real contracts on a disposable Anvil node (RFC 0033):
#
#   verification/spec-replay.sh <artifact-dir>... [--seed <n>] [--histories <n>] [--out <new-results-dir>]
#
# Each directory is a build, in any profile, of an example with scenarios below; its specification is
# rattle/examples/<name>/SPEC. `barchan-prove run` evaluates the specification without the bytecode. The node runs the
# bytecode without the specification: it mines the deployment and every call. Each step compares the outcome, the return
# or revert data, every log in order, and all of the account's storage.
#
# The calls are fixed scenarios, some with results written by hand, and histories generated from the seed: short calldata,
# unknown selectors, nonzero value, noncanonical arguments, arithmetic boundaries, repeated recipients, self-payments and
# unauthorized callers. The run fails if an entry point never returned, or never rejected a well-formed call that it could.
#
# This samples calls. It shows that the specification says what the contract does there, not that they always agree. It
# starts from creation, so storage that no call can leave, such as an owner wider than an address, is not tried.
#
# Negative controls: specifications that pay another recipient, log another number, or revert with other data must
# disagree with the same node results, in the storage, the logs and the data. The script also fails if the compiled
# examples in BarchanVerify/Prove/Examples are about another specification text than the committed one.
#
# Exit 0 prints one line per build. Exit 2 prints `MISMATCH SPEC_DISAGREES`, `HAND_WRITTEN`, `COVERAGE`, `CONTROL_AGREES`,
# `EXAMPLE_STALE`, `DIGEST_MISMATCH` or a code of barchan-prove. Exit 1 is a usage or environment error.
set -euo pipefail

# shellcheck source=verification/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

usage="usage: verification/spec-replay.sh <artifact-dir>... [--seed <n>] [--histories <n>] [--out <dir>]"
seed=33 histories=12 out=""
builds=()
while (($#)); do
  case "$1" in
    --seed) seed=${2:?--seed needs a number}; shift 2 ;;
    --histories) histories=${2:?--histories needs a number}; shift 2 ;;
    --out) out=$(fresh_out "${2:?--out needs a directory}"); shift 2 ;;
    -*) die "unknown option $1; $usage" ;;
    *) [[ -d $1 ]] || die "$1 is not a directory"; builds+=("$(cd "$1" && pwd -P)"); shift ;;
  esac
done
((${#builds[@]})) || die "$usage"

use_pinned_lean
export PATH=$repo/.toolchain/bin:$PATH
require_tools jq python3 sha256sum
require_anvil
set_provenance

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"
lake build barchan-prove BarchanVerify.Prove.Examples.Payroll BarchanVerify.Prove.Examples.AllowanceToken \
  >"$work/build.log" 2>&1 || { cat "$work/build.log" >&2; die "lake build failed"; }

cat >"$work/replay.py" <<'PY'
import gzip
import http.client
import json
import random
import subprocess
import sys
import time

MAX = 2**256 - 1
WIDE = 2**160  # An address argument with a bit above it.
DEPLOYER = 0xF39FD6E51AAD88F6F4CE6AB8827279CFFFB92266
CONTRACT = 0x5FBDB2315678AFECB367F032D93F642F64180AA3  # The deployer's first contract.
OWNER, ALICE, BOB, CAROL, DAVE = 0xA0001, 0xA11CE, 0xB0B, 0xCA401, 0xDA7E
PEOPLE = [OWNER, ALICE, BOB, CAROL, DAVE]
TRANSFER = "0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef"
APPROVAL = "0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925"
MINTER_SET = "0x583b0aa0e528532caf4b907c11d7a8158a122fe2a6fb80cd9b09776ebea8d92d"
BATCH_PAID = "0x9676b36934a342787decf655e0469ec8238a1a65fd4aede0389e15c65eeb615b"


def fail(code, message):
    sys.exit(f"MISMATCH {code}: {message}")


def words(*xs):
    return "".join(f"{x % 2**256:064x}" for x in xs)


def address(a):
    return f"0x{a:040x}"


def log(topic, indexed, data):
    return {"address": address(CONTRACT), "topics": [topic] + ["0x" + words(x) for x in indexed], "data": "0x" + words(*data)}


def history(label, args, *calls, value=0, short=0):
    """A creation and its calls. `short` drops bytes from the end of the creation arguments."""
    data = words(*args)
    create = {"caller": address(DEPLOYER), "value": hex_bytes(value), "args": "0x" + data[: len(data) - 2 * short]}
    return {"label": label, "address": address(CONTRACT), "create": create, "calls": list(calls)}


def hex_bytes(n):
    return "0x" + words(n)


class Contract:
    """The entry points of a build, called by name."""

    def __init__(self, build):
        self.entries = {e["name"]: e for e in build["endpoints"]}

    def call(self, caller, name, *args, value=0, cut=None, tail="", want=None):
        """`cut` keeps that many bytes of the calldata. `want` is the result written by hand: `(data)` or
        `(data, logs, {storage name: value})`, where data is a list of words, `"revert"`, `"panic"` for overflow or `"zero"` for a
        division by zero."""
        data = self.entries[name]["selector"] + words(*args) + tail
        if cut is not None:
            data = data[: 2 + 2 * cut]
        return {"caller": address(caller), "value": hex_bytes(value), "data": data, "entry": name, "want": want}

    def arity(self, name):
        return len(self.entries[name]["inputs"])


def raw(caller, data, value=0):
    return {"caller": address(caller), "value": hex_bytes(value), "data": data, "entry": None, "want": "revert"}


def malformed(c, name):
    """Calls that every entry point must reject."""
    n = c.arity(name)
    out = [c.call(OWNER, name, *([1] * n), value=v, want="revert") for v in (1, 10**18)]
    out += [c.call(OWNER, name, *([1] * n), cut=k, want="revert") for k in {0, 1, 3, 4 + 32 * n - 1} | ({4} if n else set())]
    for i, p in enumerate(c.entries[name]["inputs"]):
        t = p["type"]
        bad = {"address": [WIDE + ALICE, MAX], "uint8": [2**8, MAX], "uint16": [2**16], "uint32": [2**32, MAX],
               "bool": [2, MAX], "bytes2": [1, 2**239], "bytes4": [1, 2**223], "int64": [2**63, 2**64 - 1], "int128": [2**127, 2**256 - 2**127 - 1], "uint64": [2**64, MAX],
               "int16": [2**15, 2**16 - 1, 2**256 - 2**15 - 1]}.get(t, [])
        out += [c.call(OWNER, name, *([1] * i + [b] + [1] * (n - i - 1)), want="revert") for b in bad]
    return [x | {"entry": None} for x in out]


def unknown():
    return [raw(OWNER, d) for d in ("0x", "0x00", "0x00000000", "0xffffffff", "0xdeadbeef" + words(1, 2))]


def pay(c, caller, mode, *pairs, count=None, **kw):
    """A batch with the pairs, padded with zeros to the four that `pay` takes."""
    flat = [x for p in pairs for x in p]
    return c.call(caller, "pay", mode, len(pairs) if count is None else count, *(flat + [0] * 8)[:8], **kw)


def transfer(a, b, n):
    return log(TRANSFER, [a, b], [n])


# ---- Fixed scenarios ----


def batches(c, make, payer):
    """What Payroll and Treasury share. `make(supply)` is a creation that gives the payer the supply."""

    def paid(mode, count, total):
        return log(BATCH_PAID, [payer], [mode, count, total])

    def hold(a):
        return f"balances[0x{a:x}]"

    five = [(ALICE, 1), (BOB, 2), (CAROL, 3), (DAVE, 4)]
    return [
        # RFC 0033's example: 4 to Alice and 6 to Bob from 10. With 7 for Bob nothing happens.
        history("acceptance", make(10),
                pay(c, payer, 0, (ALICE, 4), (BOB, 7), want="revert"),
                c.call(ALICE, "balanceOf", ALICE, want=([0], [], {})),
                c.call(ALICE, "balanceOf", payer, want=([10], [], {})),
                pay(c, payer, 0, (ALICE, 4), (BOB, 6),
                    want=([2, 10], [transfer(payer, ALICE, 4), transfer(payer, BOB, 6), paid(0, 2, 10)],
                          {hold(payer): 0, hold(ALICE): 4, hold(BOB): 6})),
                c.call(BOB, "totalSupply", want=([10], [], {}))),
        history("counts", make(100),
                pay(c, payer, 0, *five, want=([4, 10], [transfer(payer, a, n) for a, n in five] + [paid(0, 4, 10)],
                                              {hold(payer): 90} | {hold(a): n for a, n in five})),
                pay(c, payer, 0, *five, count=5, want="revert"),
                pay(c, payer, 1, *five, count=5, want="revert"),
                pay(c, payer, 0, *five, count=MAX, want="revert"),
                pay(c, payer, 0, *five, count=0, want=([0, 0], [paid(0, 0, 0)], {})),
                pay(c, payer, 0, *five, count=1, want=([1, 1], [transfer(payer, ALICE, 1), paid(0, 1, 1)],
                                                       {hold(payer): 89, hold(ALICE): 2}))),
        history("zero payments", make(100),
                pay(c, payer, 0, (ALICE, 1), (BOB, 0), (CAROL, 3), want="revert"),
                pay(c, payer, 1, (ALICE, 1), (BOB, 0), (CAROL, 3),
                    want=([1, 1], [transfer(payer, ALICE, 1), paid(1, 1, 1)], {hold(payer): 99, hold(ALICE): 1})),
                pay(c, payer, 1, (0, 0), (BOB, 2), want=([0, 0], [paid(1, 0, 0)], {})),
                pay(c, payer, 0, (0, 0), want="revert"),
                pay(c, payer, 2, (ALICE, 1), want="revert"),
                pay(c, payer, 0, (ALICE, 1), (0, 1), want="revert"),
                pay(c, payer, 1, (ALICE, 1), (0, 1), want="revert")),
        history("repeated recipients and self-payments", make(100),
                pay(c, payer, 0, (ALICE, 1), (ALICE, 2), (ALICE, 3), (ALICE, 4),
                    want=([4, 10], [transfer(payer, ALICE, n) for n in (1, 2, 3, 4)] + [paid(0, 4, 10)],
                          {hold(payer): 90, hold(ALICE): 10})),
                pay(c, payer, 0, (payer, 90), (payer, 90),
                    want=([2, 180], [transfer(payer, payer, 90)] * 2 + [paid(0, 2, 180)], {})),
                pay(c, payer, 0, (payer, 91), want="revert"),
                pay(c, payer, 0, (ALICE, 90), (payer, 1), want="revert"),
                pay(c, payer, 0, (payer, 5), (ALICE, 5), (payer, 5), (ALICE, 5)),
                pay(c, payer, 0, (CONTRACT, 5), (BOB, 5))),
        history("the unchecked sum of self-payments", make(MAX - MAX % 100),
                pay(c, payer, 0, (payer, 2**255), (payer, 2**255), want="panic"),
                pay(c, payer, 0, (payer, 2**255), (payer, 2**255 - 1)),
                pay(c, payer, 0, (ALICE, 2**255), (BOB, 2**254), (ALICE, 1)),
                pay(c, payer, 0, (ALICE, MAX), want="revert")),
        history("nobody else pays", make(100),
                *[pay(c, a, m, (BOB, 1), want="revert") for a in (ALICE, CONTRACT, DEPLOYER, 0) for m in (0, 1)],
                pay(c, ALICE, 0, count=0, want="revert"),
                c.call(ALICE, "setOwner", ALICE, want="revert"),
                c.call(OWNER, "setOwner", 0, want="revert"),
                c.call(OWNER, "setOwner", ALICE),
                c.call(BOB, "owner", want=([ALICE], [], {})),
                pay(c, OWNER, 0, (BOB, 1), want="revert"),
                pay(c, ALICE, 0, (BOB, 1), want="revert"),
                pay(c, ALICE, 0, count=0)),
    ]


def batch(c):
    return batches(c, lambda n: [OWNER, n], OWNER) + [
        history("no owner", [0, 10]),
        history("a wide owner", [WIDE + OWNER, 10]),
        history("no arguments", []),
        history("a missing byte", [OWNER, 10], short=1),
        history("creation with value", [OWNER, 10], value=1),
        history("extra creation bytes", [OWNER, 10, 99], c.call(BOB, "balanceOf", OWNER, want=([10], [], {}))),
    ]


def batch_alt(c):
    # Treasury creates `units * 100` for the operator, who pays.
    unlimited = lambda n: [OWNER, CAROL, n // 100, MAX]
    shared = batches(c, unlimited, CAROL)
    shared[0] = history("acceptance", unlimited(100),
        pay(c, CAROL, 0, (DAVE, 90)),
        pay(c, CAROL, 0, (ALICE, 4), (BOB, 7), want="revert"),
        pay(c, CAROL, 0, (ALICE, 4), (BOB, 6),
            want=([2, 10], [transfer(CAROL, ALICE, 4), transfer(CAROL, BOB, 6), log(BATCH_PAID, [CAROL], [0, 2, 10])],
                  {f"balances[0x{CAROL:x}]": 0, f"balances[0x{ALICE:x}]": 4, f"balances[0x{BOB:x}]": 6})))
    # CAROL is both the payer and a recipient of the four, so this history differs from Payroll's.
    shared[1] = history("counts", unlimited(100),
        *[pay(c, CAROL, m, (ALICE, 1), (BOB, 2), (OWNER, 3), (DAVE, 4), count=n) for m in (0, 1) for n in (0, 1, 2, 3, 4, 5, MAX)])
    # The wrong callers include the new owner, whom the operator does not follow.
    shared[5] = history("roles", unlimited(100),
        *[pay(c, a, 0, (BOB, 1), want="revert") for a in (ALICE, CONTRACT, DEPLOYER, 0)],
        pay(c, OWNER, 0, count=0), pay(c, OWNER, 0, (BOB, 1), want="revert"),
        pay(c, CAROL, 0, (OWNER, 7)), pay(c, OWNER, 0, (BOB, 7)),
        c.call(CAROL, "setOperator", ALICE, want="revert"), c.call(CAROL, "setOwner", CAROL, want="revert"),
        c.call(OWNER, "setOperator", ALICE), c.call(BOB, "operator", want=([ALICE], [], {})),
        pay(c, CAROL, 0, (BOB, 1), want="revert"), pay(c, ALICE, 0, count=0),
        c.call(OWNER, "setOwner", 0, want="revert"), c.call(OWNER, "setOwner", DAVE), c.call(BOB, "operator", want=([0], [], {})),
        pay(c, ALICE, 0, count=0, want="revert"), pay(c, 0, 0, count=0, want="revert"), pay(c, DAVE, 0, count=0))
    return shared + [
        history("the cap", [OWNER, CAROL, 5, 10], pay(c, CAROL, 0, (ALICE, 10)), pay(c, CAROL, 0, (ALICE, 11), want="revert"),
                pay(c, CAROL, 1, (ALICE, 1), (BOB, 11), want="revert"), c.call(BOB, "cap", want=([10], [], {}))),
        history("no owner", [0, CAROL, 5, 10]), history("no operator", [OWNER, 0, 5, 10]),
        history("the largest supply", [OWNER, CAROL, MAX // 100, MAX], c.call(BOB, "totalSupply")),
        history("too many units", [OWNER, CAROL, MAX // 100 + 1, MAX]),
        history("too many units and no owner", [0, CAROL, MAX, MAX]),
        history("a wide operator", [OWNER, WIDE + CAROL, 5, 10]),
        history("a missing byte", [OWNER, CAROL, 5, 10], short=1),
        history("creation with value", [OWNER, CAROL, 5, 10], value=1),
    ]


def allowance_token(c):
    def approve(a, b, n, **kw):
        return c.call(a, "approve", b, n, **kw)

    def move(caller, a, b, n, **kw):
        return c.call(caller, "transferFrom", a, b, n, **kw)

    def allowance(a, b, n):
        return c.call(DAVE, "allowance", a, b, want=([n], [], {}))

    allowed = f"allowances[0x{OWNER:x}][0x{BOB:x}]"
    return [
        history("nested allowances", [OWNER, 10, ALICE, 5],
                approve(OWNER, BOB, 12), allowance(OWNER, BOB, 12), allowance(BOB, OWNER, 0), allowance(ALICE, BOB, 0),
                # The allowance covers 11 and the balance does not: the allowance stays.
                move(BOB, OWNER, CAROL, 11, want="revert"), allowance(OWNER, BOB, 12),
                move(BOB, OWNER, CAROL, 13, want="revert"), move(CAROL, OWNER, CAROL, 1, want="revert"),
                move(OWNER, OWNER, CAROL, 1, want="revert"), move(BOB, ALICE, CAROL, 1, want="revert"),
                move(BOB, OWNER, CAROL, 4, want=([1], [transfer(OWNER, CAROL, 4)],
                     {allowed: 8, f"balances[0x{OWNER:x}]": 6, f"balances[0x{CAROL:x}]": 4})),
                move(BOB, OWNER, 0, 1, want="revert"), allowance(OWNER, BOB, 8),
                move(BOB, OWNER, OWNER, 6, want=([1], [transfer(OWNER, OWNER, 6)], {allowed: 2})),
                approve(OWNER, BOB, 1), approve(BOB, OWNER, 9), approve(ALICE, BOB, 7), allowance(OWNER, BOB, 1),
                move(BOB, OWNER, BOB, 1), move(BOB, ALICE, BOB, 5), allowance(ALICE, BOB, 2),
                approve(OWNER, OWNER, 3), move(OWNER, OWNER, ALICE, 3), approve(OWNER, 0, 1, want="revert"),
                approve(0, BOB, 1, want="revert"), approve(OWNER, CONTRACT, MAX), move(CONTRACT, OWNER, CONTRACT, 1),
                allowance(OWNER, CONTRACT, MAX - 1)),
        history("transfers", [OWNER, 10, ALICE, 5],
                c.call(OWNER, "transfer", ALICE, 11, want="revert"), c.call(OWNER, "transfer", 0, 1, want="revert"),
                c.call(0, "transfer", ALICE, 0, want="revert"), c.call(BOB, "transfer", ALICE, 1, want="revert"),
                c.call(OWNER, "transfer", ALICE, 10, want=([1], [transfer(OWNER, ALICE, 10)],
                       {f"balances[0x{OWNER:x}]": 0, f"balances[0x{ALICE:x}]": 15})),
                c.call(BOB, "transfer", ALICE, 0, want=([1], [transfer(BOB, ALICE, 0)], {})),
                c.call(ALICE, "transfer", ALICE, 15, want=([1], [transfer(ALICE, ALICE, 15)], {})),
                c.call(ALICE, "transfer", ALICE, 16, want="revert"), c.call(ALICE, "transfer", CONTRACT, 1)),
        history("the largest supply", [OWNER, MAX - 1, ALICE, 1], c.call(OWNER, "transfer", ALICE, MAX - 1),
                c.call(ALICE, "transfer", ALICE, MAX), approve(ALICE, BOB, MAX), move(BOB, ALICE, ALICE, MAX),
                allowance(ALICE, BOB, 0)),
        history("one holder", [OWNER, 4, OWNER, 5], c.call(BOB, "balanceOf", OWNER, want=([9], [], {}))),
        history("a supply too large", [OWNER, MAX, ALICE, 1]),
        history("no first holder", [0, 1, ALICE, 1]), history("no second holder", [OWNER, 1, 0, 1]),
        history("no second holder and a supply too large", [OWNER, MAX, 0, 1]),
        history("a wide holder", [OWNER, 1, WIDE + ALICE, 1]), history("a missing byte", [OWNER, 1, ALICE, 1], short=1),
        history("creation with value", [OWNER, 1, ALICE, 1], value=1),
    ]


def tariff(c):
    def call(name, *args, **kw):
        return c.call(ALICE, name, *args, **kw)

    return [
        history("quotes", [],
                call("quote", 10, 1, want=([2500, 250], [], {})), call("quote", 1000, 0, want=([180000, 180], [], {})),
                call("quote", 2, 2, want=([1000, 500], [], {})),
                *[call("quote", u, s) for u in (0, 1, 999, 1000, 1001, 49999, 50000, 50001, 2**64 - 1) for s in range(4)]),
        history("surcharges", [], call("surcharge", 101, 1, want=([103], [], {})), call("surcharge", MAX, 1, want="panic"),
                *[call("surcharge", p, h) for p in (0, 1, 99, 100, 101, 12345, MAX // 101, MAX // 101 + 1, MAX // 2, MAX // 2 + 1,
                                                    MAX // 2 + 2, MAX - 1, MAX) for h in (0, 1, 99, 100, 101, 9999, 10000, 10001, 65535)]),
        history("budgets and corrections", [],
                *[call("affordable", b) for b in (0, 249, 250, 251, 249750, 249999, 250000, 9999999, 10000000, 10000200, MAX)],
                call("correction", -7, want=([21], [], {})), call("correction", 31, want=([1], [], {})),
                *[call("correction", d) for d in (-2**15, 1 - 2**15, -1, 0, 1, 29, 30, 31, 2**15 - 1)]),
        history("creation with value", [], value=1), history("extra creation bytes", [7], call("quote", 1, 1)),
    ]


def guild_token(c):
    def warden_only(name, *args):
        return [c.call(a, name, *args, want="revert") for a in (ALICE, CONTRACT, 0)]

    def purse(a):
        return f"purses[0x{a:x}]"

    def limit(n):
        return c.call(DAVE, "allowance", ALICE, CAROL, want=([n], [], {}))

    allowed = f"limits[0x{ALICE:x}][0x{CAROL:x}]"
    # The first founder is also the third, so ALICE has 70 % and BOB 30 %.
    start = lambda share: [OWNER, ALICE, BOB, ALICE, share]
    return [
        history("tolls", start(100),
                c.call(DAVE, "balanceOf", ALICE, want=([700], [], {})), c.call(DAVE, "totalSupply", want=([1000], [], {})),
                c.call(ALICE, "transfer", BOB, 250, want=([1], [transfer(ALICE, BOB, 248), transfer(ALICE, OWNER, 2)],
                       {purse(ALICE): 450, purse(BOB): 548, purse(OWNER): 2})),
                c.call(ALICE, "transfer", BOB, 99, want=([1], [transfer(ALICE, BOB, 99)], {purse(ALICE): 351, purse(BOB): 647})),
                c.call(ALICE, "transfer", OWNER, 100, want=([1], [transfer(ALICE, OWNER, 99), transfer(ALICE, OWNER, 1)],
                       {purse(ALICE): 251, purse(OWNER): 102})),
                c.call(OWNER, "transfer", OWNER, 102, want=([1], [transfer(OWNER, OWNER, 101), transfer(OWNER, OWNER, 1)], {})),
                c.call(ALICE, "transfer", ALICE, 200, want=([1], [transfer(ALICE, ALICE, 198), transfer(ALICE, OWNER, 2)],
                       {purse(ALICE): 249, purse(OWNER): 104})),
                c.call(ALICE, "transfer", BOB, 250, want="revert"), c.call(ALICE, "transfer", 0, 1, want="revert"),
                c.call(DAVE, "transfer", BOB, 0, want=([1], [transfer(DAVE, BOB, 0)], {}))),
        history("limits", start(100),
                c.call(ALICE, "approve", CAROL, 200), limit(200),
                c.call(CAROL, "transferFrom", ALICE, BOB, 100, want=([1], [transfer(ALICE, BOB, 99), transfer(ALICE, OWNER, 1)],
                       {allowed: 100, purse(ALICE): 600, purse(BOB): 399, purse(OWNER): 1})),
                c.call(CAROL, "transferFrom", ALICE, BOB, 101, want="revert"),
                c.call(CAROL, "transferFrom", BOB, ALICE, 1, want="revert"), c.call(BOB, "transferFrom", ALICE, BOB, 1, want="revert"),
                # The limit covers 601 and the purse does not: the limit stays.
                c.call(ALICE, "approve", CAROL, 601), c.call(CAROL, "transferFrom", ALICE, BOB, 601, want="revert"), limit(601),
                c.call(ALICE, "approve", CAROL, MAX),
                c.call(CAROL, "transferFrom", ALICE, CAROL, 50, want=([1], [transfer(ALICE, CAROL, 50)],
                       {purse(ALICE): 550, purse(CAROL): 50})), limit(MAX),
                c.call(ALICE, "approve", CAROL, MAX - 1), c.call(CAROL, "transferFrom", ALICE, 0, 1, want="revert"),
                c.call(CAROL, "transferFrom", ALICE, BOB, 1), limit(MAX - 2)),
        history("the warden", start(100),
                *warden_only("mint", BOB, 1), *warden_only("freeze", 1), *warden_only("appoint", ALICE),
                c.call(OWNER, "mint", 0, 1, want="revert"), c.call(OWNER, "appoint", 0, want="revert"),
                c.call(OWNER, "mint", DAVE, 500, want=([], [transfer(0, DAVE, 500)], {"minted": 1500, purse(DAVE): 500})),
                c.call(BOB, "state", want=([OWNER, 0], [], {})), c.call(OWNER, "freeze", 1),
                c.call(BOB, "state", want=([OWNER, 1], [], {})), c.call(ALICE, "transfer", BOB, 1, want="revert"),
                c.call(ALICE, "approve", CAROL, 5), c.call(CAROL, "transferFrom", ALICE, BOB, 1, want="revert"), limit(5),
                # Frozen tokens can still be minted and burned.
                c.call(DAVE, "burn", 100, want=([], [transfer(DAVE, 0, 100)], {"burned": 100, purse(DAVE): 400})),
                c.call(DAVE, "burn", 401, want="panic"), c.call(OWNER, "mint", BOB, 1), c.call(OWNER, "appoint", DAVE),
                c.call(OWNER, "freeze", 0, want="revert"), c.call(DAVE, "freeze", 0), c.call(BOB, "state", want=([DAVE, 0], [], {})),
                c.call(ALICE, "transfer", BOB, 100, want=([1], [transfer(ALICE, BOB, 99), transfer(ALICE, DAVE, 1)],
                       {purse(ALICE): 600, purse(BOB): 400, purse(DAVE): 401})), c.call(BOB, "totalSupply", want=([1401], [], {}))),
        history("the largest supply", start(MAX // 10), c.call(OWNER, "mint", BOB, MAX % 10), c.call(OWNER, "mint", BOB, 1, want="panic"),
                c.call(ALICE, "burn", 7), c.call(OWNER, "mint", BOB, 1, want="panic"), c.call(BOB, "totalSupply", want=([MAX - 7], [], {})),
                c.call(ALICE, "transfer", BOB, MAX // 2)),
        history("one founder", [OWNER, OWNER, OWNER, OWNER, 1], c.call(BOB, "balanceOf", OWNER, want=([10], [], {}))),
        history("a share too large", start(MAX // 10 + 1)), history("no share", start(0), c.call(ALICE, "transfer", BOB, 0)),
        *[history(f"zero for address {i}", [*[OWNER, ALICE, BOB, CAROL][:i], 0, *[OWNER, ALICE, BOB, CAROL][i + 1:], 1]) for i in range(4)],
        history("a wide warden", [WIDE + OWNER, ALICE, BOB, CAROL, 1]), history("a missing byte", start(1), short=1),
        history("creation with value", start(1), value=1),
    ]


def letters(text):
    """Two letters as a `bytes2` argument."""
    return int.from_bytes(text.encode(), "big") << 240


def postage(c):
    def call(name, *args, **kw):
        return c.call(ALICE, name, *args, **kw)

    letter, parcel, freight = range(3)
    zones = ["00", "0z", "10", "3z", "4 ", "ZY", "ZZ", "Z["]
    a, b, z = letters("00"), letters("10"), letters("ZZ")
    return [
        history("zones", [], *[call("zone", letters(p), want=([n], [], {})) for p, n in zip(zones, (0, 0, 1, 1, 2, 2, 3, 2))],
                call("zone", 0), call("zone", 0xFFFF << 240),
                call("label", parcel, letters("ZZ"), want=([int.from_bytes(b"ZZ1", "big") << 232], [], {})),
                *[call("label", k, letters(p)) for k in range(3) for p in zones], call("label", 3, a, want="revert")),
        history("prices", [], call("quote", letter, 50, a, 0, want=([120], [], {})), call("quote", letter, 51, b, 1, want=([540], [], {})),
                call("quote", parcel, 1001, a, 0, want=([240], [], {})), call("quote", parcel, 20001, z, 0, want=([11110], [], {})),
                call("quote", freight, 3000, z, 0, want=([9922], [], {})), call("quote", freight, 3000, z, 1, want="revert"),
                call("quote", letter, 501, a, 0, want="revert"), call("quote", parcel, 0, a, 0, want="revert"),
                call("quote", freight, 1000001, a, 0, want="revert"), call("quote", 3, 1, a, 0, want="revert"),
                *[call("quote", k, g, letters(p), e) for k in range(3) for g in (1, 50, 51, 500, 501, 1000, 1001, 20000, 20001, 1000000)
                  for p in ("00", "ZZ") for e in (0, 1)]),
        history("insurance", [], call("insure", parcel, 1000, a, 100000, 100, want=([1000, 1120], [], {})),
                call("insure", parcel, 1000, a, 4999, 100, want=([50, 170], [], {})),
                call("insure", letter, 1, a, 2**255, 2, want="panic"), call("insure", letter, 1, a, 2**255, 1),
                call("insure", letter, 501, a, MAX, 2, want="revert"), call("insure", parcel, 1, z, MAX, 1), call("insure", parcel, 1, z, MAX, 0)),
        history("accounts", [], call("settle", 100, -150, want=([-50], [], {})), call("settle", -49999, -1, want=([-50000], [], {})),
                call("settle", -49999, -2, want="revert"), call("settle", 2**127 - 1, 1, want="panic"),
                call("settle", -2**127, -1, want="panic"), call("settle", -2**127, 0, want="revert"),
                call("settle", 2**127 - 1, 0), call("settle", 0, 2**63 - 1), call("settle", 2**64, -2**63)),
        history("cooling and discounts", [], call("cooling", -4, want=([-2, -1], [], {})), call("cooling", 12, want=([1, 3], [], {})),
                *[call("cooling", -2**15 + k, want="panic") for k in (0, 4)],
                *[call("cooling", d) for d in (-2**15 + 5, -1, 0, 1, 4, 5, 6, 9, 2**15 - 1)],
                call("discount", ALICE, 1000, want=([1, 25], [], {})), call("discount", BOB, 1000, want=([0, 15], [], {})),
                call("discount", ALICE, 999, want=([1, 10], [], {})), call("discount", BOB, 99, want=([0, 0], [], {})),
                call("discount", 0, 1, want="revert"), call("discount", ALICE, 65535), call("discount", ALICE, 100)),
        history("creation with value", [], value=1),
    ]


def box_office(c):
    def call(name, *args, **kw):
        return c.call(ALICE, name, *args, **kw)

    monday, midweek, weekend = range(3)
    return [
        history("tickets", [], call("ticket", 30, midweek, 0, want=([1200], [], {})), call("ticket", 11, weekend, 1, want=([850], [], {})),
                call("ticket", 65, monday, 0, want=([675], [], {})), call("ticket", 64, monday, 1, want=([765], [], {})),
                call("ticket", 30, 3, 0, want="revert"),
                *[call("ticket", a, d, m) for a in (0, 11, 12, 64, 65, 255) for d in range(3) for m in (0, 1)]),
        history("parties", [], call("party", BOB, 2, 3, midweek, 0, want=([4500, 5], [], {})),
                call("party", ALICE, 2, 3, midweek, 0, want=([3300, 5], [], {})),
                call("party", BOB, 5, 5, weekend, 0, want=([11250, 10], [], {})), call("party", ALICE, 1, 0, monday, 1, want=([0, 1], [], {})),
                call("party", 0, 1, 1, midweek, 0, want="revert"), call("party", BOB, 0, 1, midweek, 0, want="revert"),
                call("party", BOB, 100, 100, midweek, 1), call("party", BOB, 100, 101, midweek, 1, want="revert"),
                call("party", BOB, 65535, 65535, midweek, 0, want="revert")),
        history("takings", [], call("takings", 1200, 10, 500, want=([11500], [], {})), call("takings", 10, 10, 101, want="panic"),
                call("takings", 2**128, 2**128, 0, want="panic"), call("takings", 2**128, 2**128 - 1, 1), call("takings", 0, MAX, 0),
                call("takings", MAX, 1, MAX, want=([0], [], {}))),
        history("refunds and shares", [], call("refund", 101, 47, 0, want=([50, 51], [], {})), call("refund", 101, 48, 0, want=([101, 0], [], {})),
                call("refund", 101, 0, 1, want=([101, 0], [], {})), call("refund", 101, 23, 0, want=([0, 101], [], {})),
                call("refund", 2**128 - 1, 24, 0), call("refund", 1, 100, 1), call("share", 100, 7, want=([14, 2], [], {})),
                call("share", 100, 0, want="zero"), call("share", MAX, 255)),
        history("creation with value", [], value=1),
    ]


def stake_ledger(c):
    def by(caller, name, *args, **kw):
        return c.call(caller, name, *args, **kw)

    def account(who, idle, staked):
        return c.call(DAVE, "accountOf", who, want=([idle, staked], [], {}))

    def totals(deposited, bonded):
        return c.call(DAVE, "totals", want=([deposited, bonded], [], {}))

    start = [OWNER, CAROL]
    return [
        history("a member's stake", start, by(CAROL, "deposit", ALICE, 100), by(CAROL, "deposit", BOB, 50),
                by(ALICE, "bond", 60), account(ALICE, 40, 60), totals(150, 60), by(ALICE, "bond", 41, want="revert"),
                by(ALICE, "unbond", 61, want="revert"), by(ALICE, "unbond", 10), account(ALICE, 50, 50),
                by(CAROL, "withdraw", ALICE, 51, want="revert"), by(CAROL, "withdraw", ALICE, 50), account(ALICE, 0, 50), totals(100, 50),
                by(OWNER, "slash", ALICE, 20, 1), account(ALICE, 0, 30), totals(80, 30),
                by(OWNER, "slash", ALICE, 31, 2), account(ALICE, 0, 0), totals(50, 0), by(OWNER, "slash", ALICE, 5, 0), totals(50, 0),
                account(BOB, 50, 0), by(BOB, "bond", 50), by(BOB, "unbond", 50), account(BOB, 50, 0)),
        history("roles", start, by(DAVE, "roles", want=([OWNER, CAROL, 0], [], {})),
                *[by(a, "deposit", ALICE, 1, want="revert") for a in (OWNER, ALICE, 0)],
                *[by(a, "slash", ALICE, 1, 0, want="revert") for a in (CAROL, ALICE)], by(CAROL, "pause", 1, want="revert"),
                by(CAROL, "grant", 0, CAROL, want="revert"), by(OWNER, "grant", 1, 0, want="revert"), by(OWNER, "grant", 2, BOB, want="revert"),
                by(OWNER, "slash", ALICE, 0, 3, want="revert"),
                by(OWNER, "grant", 1, DAVE), by(CAROL, "deposit", ALICE, 1, want="revert"), by(DAVE, "deposit", ALICE, 9),
                by(DAVE, "deposit", 0, 9, want="revert"), by(OWNER, "grant", 0, BOB), by(OWNER, "pause", 1, want="revert"),
                by(BOB, "pause", 0, want="revert"), by(BOB, "pause", 1), by(ALICE, "roles", want=([BOB, DAVE, 1], [], {}))),
        history("paused", start, by(CAROL, "deposit", ALICE, 10), by(ALICE, "bond", 5), by(OWNER, "pause", 1), by(ALICE, "bond", 1, want="revert"),
                by(ALICE, "unbond", 5), by(CAROL, "withdraw", ALICE, 10), by(CAROL, "deposit", ALICE, 1), by(OWNER, "pause", 1, want="revert"),
                by(OWNER, "pause", 0), by(ALICE, "bond", 1), by(ALICE, "bond", 0, want="revert"), by(ALICE, "unbond", 0, want="revert")),
        history("the largest deposit", start, by(CAROL, "deposit", ALICE, MAX), by(CAROL, "deposit", BOB, 1, want="panic"),
                by(ALICE, "bond", MAX), by(OWNER, "slash", ALICE, MAX, 0), totals(0, 0)),
        history("no admin", [0, CAROL]), history("no operator", [OWNER, 0]), history("a wide operator", [OWNER, WIDE + CAROL]),
        history("a missing byte", start, short=1), history("creation with value", start, value=1),
    ]


def tag(text):
    """Four letters as a `bytes4` argument."""
    return int.from_bytes(text.encode(), "big") << 224


def lockers(c):
    def by(caller, name, *args, **kw):
        return c.call(caller, name, *args, **kw)

    def rental(n, who, end, fee):
        return by(DAVE, "rental", n, want=([who, end, fee], [], {}))

    def account(who, name, balance):
        return by(DAVE, "account", who, tag(name), want=([balance], [], {}))

    top = 2**64 - 1
    return [
        history("a rental", [OWNER], rental(7, 0, 0, 0), by(OWNER, "rent", 7, ALICE, 1000, 25), rental(7, ALICE, 1000, 25),
                account(ALICE, "RENT", -25), by(OWNER, "rent", 7, BOB, 1, 1, want="revert"), by(ALICE, "rent", 8, ALICE, 1, 1, want="revert"),
                by(OWNER, "rent", 8, 0, 1, 1, want="revert"), by(BOB, "extend", 7, 5, want="revert"), by(OWNER, "extend", 7, 5, want="revert"),
                by(ALICE, "extend", 7, 500), rental(7, ALICE, 1500, 25), by(BOB, "release", 7, want="revert"), by(ALICE, "release", 7),
                rental(7, 0, 0, 0), by(ALICE, "release", 7, want="revert"), by(0, "extend", 7, 1, want="revert"),
                by(OWNER, "rent", 65535, BOB, top, 2**32 - 1), by(BOB, "extend", 65535, 1, want="panic"), by(BOB, "extend", 65535, 0),
                rental(65535, BOB, top, 2**32 - 1), by(OWNER, "release", 65535), account(BOB, "RENT", 1 - 2**32)),
        history("accounts", [OWNER], by(OWNER, "settle", ALICE, tag("RENT"), 10), by(OWNER, "settle", ALICE, tag("RENT"), -30),
                account(ALICE, "RENT", -20), by(OWNER, "settle", ALICE, tag("SHOP"), 5), account(ALICE, "SHOP", 5), account(ALICE, "RENT", -20),
                account(BOB, "SHOP", 0), by(ALICE, "settle", ALICE, tag("RENT"), 1, want="revert"),
                *[by(OWNER, "settle", BOB, 0, n) for n in (2**127 - 1, -(2**127), 0)]),
        history("instalments", [OWNER], *[by(BOB, "instalments", *a, want=([q, r], [], {}))
                                          for a, q, r in (((-7, 2), -3, -1), ((7, -2), -3, 1), ((-7, -2), 3, -1), ((9, 3), 3, 0))],
                by(BOB, "instalments", 1, 0, want="zero"), by(BOB, "instalments", -(2**255), -1, want="panic"),
                by(BOB, "instalments", -(2**255), 1), by(BOB, "instalments", 2**255 - 1, -1), by(BOB, "instalments", -(2**255), -(2**255))),
        # Test numbers that card networks publish, one of them with a wrong digit, and a digit that is not decimal.
        history("cards", [OWNER], *[by(BOB, "card", n, want=([ok], [], {})) for n, ok in (
                    (0x4111111111111111, 1), (0x5555555555554444, 1), (0x6011111111111117, 1), (0x4111111111111112, 0), (0, 1), (0x18, 1), (0x81, 0))],
                *[by(BOB, "card", 10 << 4 * i, want="revert") for i in (0, 1, 7, 15)], by(BOB, "card", top, want="revert")),
        history("no clerk", [0]), history("a wide clerk", [WIDE + OWNER]), history("a missing byte", [OWNER], short=1),
        history("creation with value", [OWNER], value=1),
    ]


def managed_supply(c):
    # The results follow from EIP-20 and lib/README.md: every rule reverts with empty data, a transfer to oneself needs the
    # balance, and no allowance is unlimited.
    def by(caller, name, *args, **kw):
        return c.call(caller, name, *args, **kw)

    def minter_set(a, allowed):
        return log(MINTER_SET, [a], [allowed])

    def hold(a):
        return f"balances[0x{a:x}]"

    def supply(n):
        return by(DAVE, "totalSupply", want=([n], [], {}))

    def balance(a, n):
        return by(DAVE, "balanceOf", a, want=([n], [], {}))

    def minter(a, allowed):
        return by(DAVE, "isMinter", a, want=([allowed], [], {}))

    def allowance(a, b, n):
        return by(DAVE, "allowance", a, b, want=([n], [], {}))

    start = [OWNER, ALICE, 1000]
    allowed = f"allowances[0x{ALICE:x}][0x{BOB:x}]"
    return [
        history("minters", start, supply(1000), balance(ALICE, 1000), balance(OWNER, 0), by(DAVE, "owner", want=([OWNER], [], {})),
                # The owner mints only after it appoints itself.
                minter(OWNER, 0), by(OWNER, "mint", OWNER, 1, want="revert"), by(ALICE, "mint", ALICE, 0, want="revert"),
                *[by(a, name, a, want="revert") for a in (ALICE, CONTRACT, DEPLOYER, 0) for name in ("grantMinter", "revokeMinter")],
                by(OWNER, "grantMinter", BOB, want=([], [minter_set(BOB, 1)], {f"minters[0x{BOB:x}]": 1})), minter(BOB, 1), minter(ALICE, 0),
                by(OWNER, "grantMinter", BOB, want=([], [minter_set(BOB, 1)], {})),
                by(BOB, "mint", CAROL, 500, want=([], [transfer(0, CAROL, 500)], {"supply": 1500, hold(CAROL): 500})),
                by(BOB, "mint", BOB, 7, want=([], [transfer(0, BOB, 7)], {"supply": 1507, hold(BOB): 7})),
                by(BOB, "mint", ALICE, 0, want=([], [transfer(0, ALICE, 0)], {})),
                by(BOB, "mint", 0, 1, want="revert"), by(BOB, "mint", 0, 0, want="revert"), supply(1507),
                by(BOB, "grantMinter", CAROL, want="revert"), by(BOB, "revokeMinter", BOB, want="revert"),
                by(OWNER, "revokeMinter", BOB, want=([], [minter_set(BOB, 0)], {f"minters[0x{BOB:x}]": 0})), minter(BOB, 0),
                by(BOB, "mint", CAROL, 1, want="revert"), by(OWNER, "revokeMinter", CAROL, want=([], [minter_set(CAROL, 0)], {})),
                by(OWNER, "grantMinter", OWNER, want=([], [minter_set(OWNER, 1)], {f"minters[0x{OWNER:x}]": 1})),
                by(OWNER, "mint", CONTRACT, 3, want=([], [transfer(0, CONTRACT, 3)], {"supply": 1510, hold(CONTRACT): 3}))),
        history("burning", start,
                by(ALICE, "burn", 400, want=([], [transfer(ALICE, 0, 400)], {"supply": 600, hold(ALICE): 600})),
                by(ALICE, "burn", 601, want="revert"), by(BOB, "burn", 1, want="revert"), by(OWNER, "burn", 1, want="revert"),
                by(0, "burn", 0, want="revert"), by(BOB, "burn", 0, want=([], [transfer(BOB, 0, 0)], {})), supply(600),
                by(ALICE, "burn", 600, want=([], [transfer(ALICE, 0, 600)], {"supply": 0, hold(ALICE): 0})), supply(0),
                by(ALICE, "burn", 1, want="revert"), by(ALICE, "burn", MAX, want="revert")),
        history("transfers", start,
                by(ALICE, "transfer", BOB, 1001, want="revert"), by(ALICE, "transfer", 0, 1, want="revert"), by(ALICE, "transfer", 0, 0, want="revert"),
                by(0, "transfer", BOB, 0, want="revert"), by(BOB, "transfer", ALICE, 1, want="revert"),
                by(ALICE, "transfer", ALICE, 1000, want=([1], [transfer(ALICE, ALICE, 1000)], {})),
                by(ALICE, "transfer", ALICE, 1001, want="revert"), balance(ALICE, 1000),
                by(BOB, "transfer", CAROL, 0, want=([1], [transfer(BOB, CAROL, 0)], {})),
                by(ALICE, "transfer", BOB, 300, want=([1], [transfer(ALICE, BOB, 300)], {hold(ALICE): 700, hold(BOB): 300})),
                by(ALICE, "transfer", CONTRACT, 700, want=([1], [transfer(ALICE, CONTRACT, 700)], {hold(ALICE): 0, hold(CONTRACT): 700})),
                supply(1000)),
        history("allowances", start,
                by(BOB, "transferFrom", ALICE, CAROL, 1, want="revert"),
                by(ALICE, "approve", BOB, 60, want=([1], [log(APPROVAL, [ALICE, BOB], [60])], {allowed: 60})),
                allowance(ALICE, BOB, 60), allowance(BOB, ALICE, 0), by(ALICE, "approve", 0, 1, want="revert"), by(0, "approve", BOB, 1, want="revert"),
                by(BOB, "transferFrom", ALICE, CAROL, 61, want="revert"), by(CAROL, "transferFrom", ALICE, CAROL, 1, want="revert"),
                by(ALICE, "transferFrom", ALICE, CAROL, 1, want="revert"), by(BOB, "transferFrom", ALICE, 0, 1, want="revert"),
                by(BOB, "transferFrom", 0, CAROL, 0, want="revert"), allowance(ALICE, BOB, 60),
                by(BOB, "transferFrom", ALICE, CAROL, 40, want=([1], [transfer(ALICE, CAROL, 40)], {allowed: 20, hold(ALICE): 960, hold(CAROL): 40})),
                # A delegated transfer to the holder itself changes only the allowance.
                by(BOB, "transferFrom", ALICE, ALICE, 15, want=([1], [transfer(ALICE, ALICE, 15)], {allowed: 5})),
                # The allowance covers 961 and the balance does not: the allowance stays.
                by(ALICE, "approve", BOB, 961), by(BOB, "transferFrom", ALICE, CAROL, 961, want="revert"), allowance(ALICE, BOB, 961),
                by(ALICE, "approve", BOB, MAX),
                by(BOB, "transferFrom", ALICE, BOB, 1, want=([1], [transfer(ALICE, BOB, 1)], {allowed: MAX - 1, hold(ALICE): 959, hold(BOB): 1})),
                by(ALICE, "approve", BOB, 0, want=([1], [log(APPROVAL, [ALICE, BOB], [0])], {allowed: 0})),
                by(BOB, "transferFrom", ALICE, CAROL, 1, want="revert"),
                by(DAVE, "transferFrom", BOB, CAROL, 0, want=([1], [transfer(BOB, CAROL, 0)], {}))),
        history("the largest supply", [OWNER, ALICE, MAX - 10], by(OWNER, "grantMinter", BOB),
                # A mint above the limit is refused by a rule, so it has no panic code.
                by(BOB, "mint", CAROL, 11, want="revert"), by(BOB, "mint", ALICE, MAX, want="revert"),
                by(BOB, "mint", CAROL, 10, want=([], [transfer(0, CAROL, 10)], {"supply": MAX, hold(CAROL): 10})),
                by(BOB, "mint", CAROL, 1, want="revert"), by(BOB, "mint", CAROL, 0, want=([], [transfer(0, CAROL, 0)], {})),
                by(CAROL, "burn", 5, want=([], [transfer(CAROL, 0, 5)], {"supply": MAX - 5, hold(CAROL): 5})),
                by(BOB, "mint", ALICE, 6, want="revert"),
                by(BOB, "mint", ALICE, 5, want=([], [transfer(0, ALICE, 5)], {"supply": MAX, hold(ALICE): MAX - 5})),
                by(ALICE, "transfer", ALICE, MAX - 5, want=([1], [transfer(ALICE, ALICE, MAX - 5)], {})),
                by(CAROL, "transfer", ALICE, 5, want=([1], [transfer(CAROL, ALICE, 5)], {hold(CAROL): 0, hold(ALICE): MAX})),
                by(ALICE, "burn", MAX, want=([], [transfer(ALICE, 0, MAX)], {"supply": 0, hold(ALICE): 0}))),
        history("the largest first supply", [OWNER, ALICE, MAX], supply(MAX), balance(ALICE, MAX)),
        history("no first supply", [OWNER, ALICE, 0], supply(0), balance(ALICE, 0)),
        history("the owner is the holder", [OWNER, OWNER, 5], balance(OWNER, 5), minter(OWNER, 0)),
        history("no owner", [0, ALICE, 1]), history("no holder", [OWNER, 0, 1]), history("no holder and no supply", [OWNER, 0, 0]),
        history("a wide owner", [WIDE + OWNER, ALICE, 1]), history("a wide holder", [OWNER, WIDE + ALICE, 1]),
        history("a missing byte", start, short=1), history("creation with value", start, value=1),
    ]


# ---- Generated histories ----


def amount(r, top):
    """Mostly small amounts, so that histories go on, and boundaries."""
    return r.choice([r.randint(0, 9), r.randint(1, max(1, top // 8)), r.randint(1, max(1, top // 2)), 0, top, top + 1,
                     r.choice([MAX, MAX - 1, 2**255, 2**128, r.getrandbits(256)])])


def someone(r):
    return r.choice(PEOPLE * 4 + [0, CONTRACT, r.getrandbits(160)])


def one_batch(c, r, payer, top):
    near = lambda: r.choice([1, 1, 2, 3, r.randint(1, max(1, top // 8))]) if r.random() < 0.85 else amount(r, top) % 2**256
    to = lambda: r.choice(PEOPLE) if r.random() < 0.95 else someone(r)
    caller = payer if r.random() < 0.85 else someone(r)
    count = r.choice([0, 1, 2, 3, 4, 4, 5, r.choice([5, 6, MAX, 2**8, 2**64])])
    return pay(c, caller, r.choice([0, 1]), *[(to(), near()) for _ in range(4)], count=count)


def any_call(name, r, c, top):
    if name in ("batch", "batch_alt"):
        roll = r.random()
        payer = r.choice([OWNER, CAROL]) if name == "batch_alt" else OWNER
        if roll < 0.7:
            return one_batch(c, r, payer, top)
        if roll < 0.75:
            return c.call(r.choice([OWNER, someone(r)]), "setOwner", r.choice([OWNER, OWNER, OWNER, someone(r)]))
        if name == "batch_alt" and roll < 0.85:
            return c.call(r.choice([OWNER, OWNER, someone(r)]), "setOperator", r.choice([CAROL, CAROL, someone(r)]))
        if roll < 0.9:
            return c.call(someone(r), "balanceOf", someone(r))
        return c.call(someone(r), r.choice(["totalSupply", "owner"] + (["operator", "cap"] if name == "batch_alt" else [])))
    if name == "allowance_token":
        roll = r.random()
        few = lambda: r.choice(PEOPLE[:3])
        if roll < 0.25:
            return c.call(few(), "approve", few() if r.random() < 0.9 else someone(r), amount(r, top) % 2**256)
        if roll < 0.7:
            return c.call(few(), "transferFrom", few(), few() if r.random() < 0.9 else someone(r), amount(r, top // 4) % 2**256)
        if roll < 0.9:
            return c.call(few(), "transfer", someone(r), amount(r, top) % 2**256)
        return r.choice([c.call(BOB, "allowance", few(), few()), c.call(BOB, "balanceOf", someone(r)), c.call(BOB, "totalSupply")])
    if name == "guild_token":
        roll = r.random()
        few = lambda: r.choice(PEOPLE[:4])
        warden = OWNER if r.random() < 0.8 else few()
        if roll < 0.35:
            return c.call(few(), "transfer", few() if r.random() < 0.8 else someone(r), amount(r, top) % 2**256)
        if roll < 0.55:
            return c.call(few(), "transferFrom", few(), few(), amount(r, top // 4) % 2**256)
        if roll < 0.7:
            return c.call(few(), "approve", few(), r.choice([MAX, amount(r, top) % 2**256]))
        if roll < 0.8:
            return c.call(few(), "burn", amount(r, top // 8) % 2**256)
        return r.choice([c.call(warden, "mint", someone(r), amount(r, top) % 2**256), c.call(warden, "freeze", int(r.random() < 0.3)),
                         c.call(warden, "freeze", 0), c.call(warden, "appoint", r.choice([OWNER, OWNER, someone(r)])),
                         c.call(BOB, "balanceOf", someone(r)), c.call(BOB, "allowance", few(), few()), c.call(BOB, "state"),
                         c.call(BOB, "totalSupply")])
    if name == "managed_supply":
        roll = r.random()
        few = lambda: r.choice(PEOPLE[:4])
        owner = OWNER if r.random() < 0.8 else few()
        if roll < 0.2:
            return c.call(few(), "transfer", few() if r.random() < 0.8 else someone(r), amount(r, top) % 2**256)
        if roll < 0.4:
            return c.call(few(), "transferFrom", few(), few() if r.random() < 0.9 else someone(r), amount(r, top // 4) % 2**256)
        if roll < 0.55:
            return c.call(few(), "approve", few() if r.random() < 0.9 else someone(r), r.choice([MAX, amount(r, top) % 2**256]))
        if roll < 0.7:
            return c.call(few(), "mint", someone(r), amount(r, top) % 2**256)
        if roll < 0.8:
            return c.call(few(), "burn", amount(r, top // 4) % 2**256)
        if roll < 0.9:
            return c.call(owner, r.choice(["grantMinter", "grantMinter", "revokeMinter"]), few() if r.random() < 0.9 else someone(r))
        return r.choice([c.call(BOB, "balanceOf", someone(r)), c.call(BOB, "allowance", few(), few()), c.call(BOB, "isMinter", few()),
                         c.call(BOB, "owner"), c.call(BOB, "totalSupply")])
    if name == "postage":
        prefix = letters(r.choice(["00", "10", "3z", "4 ", "ZZ"])) if r.random() < 0.6 else r.getrandbits(16) << 240
        parcel = (r.randint(0, 2), r.choice([r.randint(1, 60), r.randint(400, 600), r.randint(1, 30000), r.randint(1, 1000001), r.getrandbits(32)]), prefix)
        near = lambda bits: r.choice([r.randint(-60000, 60000), r.randint(-(2 ** (bits - 1)), 2 ** (bits - 1) - 1)])
        return r.choice([c.call(ALICE, "zone", prefix), c.call(ALICE, "label", parcel[0], prefix), c.call(ALICE, "quote", *parcel, r.randint(0, 1)),
                         c.call(ALICE, "insure", *parcel, r.getrandbits(r.choice([12, 24, 240, 250, 256])), r.getrandbits(r.choice([4, 16]))),
                         c.call(ALICE, "settle", near(128), near(64)), c.call(ALICE, "cooling", r.randint(-(2**15), 2**15 - 1)),
                         c.call(ALICE, "discount", someone(r), r.choice([r.randint(0, 1100), r.getrandbits(16)]))])
    if name == "box_office":
        day, member = r.randint(0, 2), r.randint(0, 1)
        return r.choice([c.call(ALICE, "ticket", r.getrandbits(8), day, member),
                         c.call(ALICE, "party", r.choice([ALICE, BOB, someone(r)]), r.randint(0, 110), r.randint(0, 110), day, member),
                         c.call(ALICE, "takings", r.getrandbits(r.choice([16, 128, 200])), r.getrandbits(r.choice([16, 128])), r.getrandbits(r.choice([8, 40, 256]))),
                         c.call(ALICE, "refund", r.getrandbits(r.choice([16, 128])), r.choice([r.randint(20, 50), r.getrandbits(32)]), member),
                         c.call(ALICE, "share", r.getrandbits(256), r.getrandbits(r.choice([2, 8])))])
    if name == "stake_ledger":
        few = lambda: r.choice([ALICE, BOB, CAROL])
        agent, admin = [x if r.random() < 0.9 else few() for x in (CAROL, OWNER)]
        n = lambda: amount(r, top // 2) % 2**256
        roll = r.random()
        if roll < 0.35:
            return c.call(agent, "deposit", few(), n())
        if roll < 0.75:
            return c.call(few(), r.choice(["bond", "bond", "unbond"]), n())
        return r.choice([c.call(agent, "withdraw", few(), n()), c.call(admin, "slash", few(), n(), r.randint(0, 2)),
                         c.call(admin, "pause", int(r.random() < 0.3)), c.call(admin, "pause", 0), c.call(admin, "grant", 1, r.choice([CAROL, someone(r)])),
                         c.call(BOB, "totals"), c.call(BOB, "roles"), c.call(BOB, "accountOf", few())])
    if name == "lockers":
        few = lambda: r.choice([ALICE, BOB])
        n, label = r.randint(0, 3), r.choice([tag("RENT"), tag("SHOP"), r.getrandbits(32) << 224])
        digits = int("".join(r.choice("0123456789") for _ in range(16)), 16)
        clerk = OWNER if r.random() < 0.9 else few()
        return r.choice([c.call(clerk, "rent", n, few(), r.getrandbits(r.choice([20, 64])), r.getrandbits(32)), c.call(few(), "extend", n, r.getrandbits(32)),
                         c.call(r.choice([OWNER, few()]), "release", n), c.call(BOB, "rental", n), c.call(BOB, "account", few(), label),
                         c.call(clerk, "settle", few(), label, r.randint(-(2**127), 2**127 - 1)), c.call(BOB, "card", r.choice([digits, digits, r.getrandbits(64)])),
                         c.call(BOB, "instalments", r.randint(-(2**255), 2**255 - 1), r.choice([r.randint(-9, 9), r.randint(-(2**255), 2**255 - 1)]))])
    u = r.choice([r.randint(1, 60000), r.randint(990, 1010), r.getrandbits(64)])
    return r.choice([c.call(ALICE, "quote", u, r.randint(0, 3)),
                     c.call(ALICE, "surcharge", r.getrandbits(r.choice([8, 64, 250, 254, 256])), r.choice([r.randint(0, 10001), r.getrandbits(16)])),
                     c.call(ALICE, "affordable", r.getrandbits(r.choice([8, 20, 24, 256]))),
                     c.call(ALICE, "correction", r.randint(-(2**15), 2**15 - 1))])


def spoil(r, call):
    """The call with one thing wrong with it, or with bytes after its arguments."""
    data = call["data"]
    size = len(data) // 2 - 1
    how = r.choice(["cut", "selector", "value", "bits", "tail"])
    out = call | {"entry": None}
    if how == "cut":
        out["data"] = data[: 2 + 2 * r.randrange(size)]
    elif how == "selector":
        out["data"] = f"0x{r.getrandbits(32):08x}" + data[10:]
    elif how == "value":
        out["value"] = hex_bytes(r.choice([1, 10**18]))
    elif how == "bits" and size > 4:
        # One bit in one argument: often above its type, sometimes inside it.
        i = r.randrange((size - 4) // 32)
        at = 10 + 64 * i
        out["data"] = data[:at] + f"{int(data[at:at + 64], 16) ^ (1 << r.randrange(256)):064x}" + data[at + 64:]
    else:
        out["data"] = data + r.randbytes(r.randint(1, 40)).hex()
    return out


def generated(name, r, c, count):
    out = []
    for i in range(count):
        top = r.choice([10, 100, 1000, 10**18, 2**255])
        args = {"batch": [OWNER, top], "batch_alt": [OWNER, CAROL, top // 100 + 1, r.choice([MAX, top // 4 + 2])],
                "allowance_token": [OWNER, top, ALICE, r.randint(0, 50)], "tariff": [], "postage": [], "box_office": [],
                "stake_ledger": [OWNER, CAROL], "lockers": [OWNER], "managed_supply": [OWNER, ALICE, top],
                "guild_token": [OWNER, *[r.choice(PEOPLE) for _ in range(3)], top // 10]}[name]
        calls = [any_call(name, r, c, top) for _ in range(40)]
        out.append(history(f"generated {i}", args, *[spoil(r, x) if r.random() < 0.12 else x for x in calls]))
    return out


SCENARIOS = {"batch": batch, "batch_alt": batch_alt, "allowance_token": allowance_token, "tariff": tariff,
             "guild_token": guild_token, "postage": postage, "box_office": box_office, "stake_ledger": stake_ledger, "lockers": lockers,
             "managed_supply": managed_supply}
START = {"batch": [OWNER, 100], "batch_alt": [OWNER, CAROL, 1, MAX], "allowance_token": [OWNER, 10, ALICE, 5], "tariff": [],
         "guild_token": [OWNER, ALICE, BOB, CAROL, 10], "postage": [], "box_office": [],
         "stake_ledger": [OWNER, CAROL], "lockers": [OWNER], "managed_supply": [OWNER, ALICE, 10]}


def scenarios(name, build, seed, count):
    c = Contract(build)
    rejected = [history(f"malformed {e}", START[name], *malformed(c, e), *unknown()) for e in c.entries]
    return SCENARIOS[name](c) + rejected + generated(name, random.Random(f"{name} {seed}"), c, count)


# ---- The node ----


class Node:
    def __init__(self, url):
        self.conn = http.client.HTTPConnection(url.removeprefix("http://"), timeout=30)

    def ask(self, method, *params):
        body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params})
        self.conn.request("POST", "/", body=body, headers={"Content-Type": "application/json"})
        return json.loads(self.conn.getresponse().read())

    def do(self, method, *params):
        reply = self.ask(method, *params)
        if "error" in reply:
            sys.exit(f"error: {method}: {reply['error']}")
        return reply["result"]

    def mined(self, tx):
        """The receipt, which the node may publish a moment after it takes the transaction."""
        sent = self.do("eth_sendTransaction", tx)
        for _ in range(5000):
            if receipt := self.do("eth_getTransactionReceipt", sent):
                return receipt
            time.sleep(0.001)
        sys.exit(f"error: not mined: {tx}")

    def storage(self):
        """Every nonzero word of the contract's account."""
        state = json.loads(gzip.decompress(bytes.fromhex(self.do("anvil_dumpState")[2:])))
        words_ = state["accounts"].get(address(CONTRACT), {}).get("storage", {})
        return {hex_bytes(int(k, 16)): hex_bytes(int(v, 16)) for k, v in words_.items() if int(v, 16)}

    def step(self, caller, value, data, to=None):
        """Simulates the transaction for its data, then mines it for its status, logs and storage."""
        tx = {"from": caller, "value": hex(int(value, 16)), "data": data, "gas": "0x1000000"} | ({"to": to} if to else {})
        self.do("anvil_setBalance", caller, "0x56bc75e2d63100000")
        reply = self.ask("eth_call", tx, "latest")
        if "result" in reply:
            out = {"outcome": "returned", "data": reply["result"]}
        elif "revert" in reply["error"]["message"]:
            out = {"outcome": "reverted", "data": reply["error"].get("data") or "0x"}
        else:
            out = {"outcome": "failed: " + reply["error"]["message"], "data": "0x"}
        receipt = self.mined(tx)
        if (receipt["status"] == "0x1") != (out["outcome"] == "returned"):
            sys.exit(f"error: the simulated and the mined transaction differ: {tx}")
        out["logs"] = [{k: x[k] for k in ("address", "topics", "data")} for x in receipt["logs"]]
        out["storage"] = self.storage()
        return out, receipt


def observe(url, histories, creation, runtime):
    node = Node(url)
    out = []
    for h in histories:
        node.do("anvil_reset")
        node.do("anvil_autoImpersonateAccount", True)
        create = h["create"]
        first, receipt = node.step(create["caller"], create["value"], creation + create["args"][2:])
        steps = [first]
        if first["outcome"] == "returned":
            if int(receipt["contractAddress"], 16) != CONTRACT or node.do("eth_getCode", address(CONTRACT), "latest") != runtime:
                sys.exit("error: the deployment installed other code or another address")
            first["data"] = "0x"  # The installed code, compared above.
            steps += [node.step(c["caller"], c["value"], c["data"], h["address"])[0] for c in h["calls"]]
        out.append(steps)
    return out


# ---- Comparing ----


def specified(prover, spec, build, calls):
    """What the specification says, with the changed words of each step added up to the whole storage."""
    r = subprocess.run([prover, "run", spec, build, calls], capture_output=True, text=True)
    if r.returncode:
        sys.exit(r.stderr.strip())
    out = json.loads(r.stdout)
    for steps in out:
        now = {}
        for s in steps:
            s["changed"] = {w["name"]: int(w["value"], 16) for w in s.get("storage", [])}
            now = {k: v for k, v in (now | {w["slot"]: w["value"] for w in s.get("storage", [])}).items() if int(v, 16)}
            s["storage"] = now
            s.setdefault("logs", [])
            s.setdefault("data", "0x")
    return out


def difference(histories, model, node):
    """The first step where they differ: `(kind, text)`."""
    for h, ms, ns in zip(histories, model, node, strict=True):
        calls = ["create"] + h["calls"]
        for i, (m, n) in enumerate(zip(ms, ns)):
            for kind in ("outcome", "data", "logs", "storage"):
                if m[kind] != n[kind]:
                    return kind, f"{h['label']}, step {i}: {json.dumps(calls[i])}\n  specification {kind}: {json.dumps(m[kind])}\n  node {kind}: {json.dumps(n[kind])}"
        if len(ms) != len(ns):
            return "outcome", f"{h['label']}: {len(ms)} steps in the specification and {len(ns)} on the node"
    return None


def check_by_hand(histories, model):
    """The outcomes written by hand. Returns how many there are."""
    count = 0
    for h, steps in zip(histories, model):
        for c, s in zip(h["calls"], steps[1:]):
            want = c["want"]
            if want is None:
                continue
            count += 1
            if want == "revert":
                ok = (s["outcome"], s["data"]) == ("reverted", "0x")
            elif want in ("panic", "zero"):
                ok = (s["outcome"], s["data"]) == ("reverted", "0x4e487b71" + words(0x11 if want == "panic" else 0x12))
            else:
                data, logs, changed = want
                ok = (s["outcome"], s["data"], s["logs"], s["changed"]) == ("returned", "0x" + words(*data), logs, changed)
            if not ok:
                fail("HAND_WRITTEN", f"{h['label']}: {json.dumps(c)}\n  got {json.dumps(s)}")
    return count


# The entry points that can reject a well-formed call.
PARTIAL = {"create", "pay", "setOwner", "setOperator", "approve", "transfer", "transferFrom", "quote", "surcharge",
           "mint", "burn", "freeze", "appoint", "insure", "settle", "cooling", "discount",
           "party", "takings", "share", "grant", "pause", "deposit", "withdraw", "bond", "unbond", "slash", "rent", "extend", "release",
           "instalments", "card", "grantMinter", "revokeMinter"}
# Of those, the ones that never reject one in a given contract.
TOTAL = {"guild_token": {"approve"}, "lockers": set()}


def coverage(name, build, histories, node):
    """How often each entry point returned and reverted on well-formed calls."""
    seen = {}
    for h, steps in zip(histories, node):
        for c, s in zip([{"entry": "create"}] + h["calls"], steps):
            if c["entry"]:
                seen.setdefault(c["entry"], {"returned": 0, "reverted": 0})[s["outcome"]] += 1
    for entry in ["create"] + [e["name"] for e in build["endpoints"]]:
        for outcome in ["returned"] + (["reverted"] if entry in PARTIAL - TOTAL.get(name, set()) else []):
            if not seen.get(entry, {}).get(outcome):
                fail("COVERAGE", f"{name}.{entry} never {outcome} on a well-formed call")
    return seen


CREDIT = "balances[to] := balances[to] + amount"
BATCH_CONTROLS = [
    ("pays the first recipient every time", CREDIT, "balances[to0] := balances[to0] + amount", "storage"),
    ("logs the count as the total", "emit BatchPaid(caller, mode, paid, total)", "emit BatchPaid(caller, mode, paid, paid)", "logs"),
    ("panics with another code", "panic 0x11 unless total", "panic 0x12 unless total", "data"),
]
CONTROLS = {
    "batch": BATCH_CONTROLS,
    "batch_alt": BATCH_CONTROLS,
    "allowance_token": [
        ("pays the caller", CREDIT, "balances[caller] := balances[caller] + amount", "storage"),
        ("uses up the allowance in the other direction", "allowances[from][caller] := allowances[from][caller] - amount",
         "allowances[caller][from] := allowances[from][caller] - amount", "storage"),
        ("logs the caller as the holder", "emit Transfer(from, to, amount)", "emit Transfer(caller, to, amount)", "logs"),
    ],
    "tariff": [("takes a twentieth off", "normal / 10", "normal / 20", "data"),
               ("panics with another code", "panic 0x11", "panic 0x12", "data")],
    "guild_token": [
        ("keeps the toll", "purses[warden] := purses[warden] + toll", "purses[warden] := purses[warden] + 0", "storage"),
        ("uses up the largest limit", "!= MAX - 1", "!= MAX", "storage"),
        ("logs the whole amount", "emit Transfer(from, to, amount - toll)", "emit Transfer(from, to, amount)", "logs"),
    ],
    "box_office": [("keeps the odd cent for the customer", "paid / 2 : 0", "(paid + 1) / 2 : 0", "data"),
                   ("charges a host who comes in person", "due - each : due", "due : due", "data")],
    "stake_ledger": [
        ("credits a deposit to the operator", "idle[who] := idle[who] + amount", "idle[caller] := idle[caller] + amount", "storage"),
        ("lets nobody leave", "require stakes[caller] >= amount", "require stakes[caller] > amount", "outcome"),
        ("logs the asked amount", "emit Slashed(who, reason, taken)", "emit Slashed(who, reason, amount)", "logs"),
    ],
    "lockers": [
        ("loses the fee when a rental is extended", "later * 2 ** 32 + word % 2 ** 32", "later * 2 ** 32", "storage"),
        ("rounds down", "low(256, quot(whole, parts))", "low(256, whole / parts)", "data"),
        ("charges another account", "accounts[renter][RENT] := low", "accounts[caller][RENT] := low", "storage"),
    ],
    "managed_supply": [
        ("mints without raising the supply", "supply := supply + value", "supply := supply + 0", "storage"),
        ("lets the owner mint", "require minters[caller] == 1", "require minters[caller] == 1 || caller == admin", "outcome"),
        ("keeps the largest allowance", "allowances[from][caller] := allowances[from][caller] - value",
         "allowances[from][caller] := allowances[from][caller] == MAX ? MAX : allowances[from][caller] - value", "storage"),
        ("logs a burn as a mint", "emit Transfer(caller, 0, value)", "emit Transfer(0, caller, value)", "logs"),
    ],
    "postage": [
        ("puts the islands in the outer zone", "prefix == ISLANDS ? 3 : 2", "prefix == ISLANDS ? 2 : 2", "data"),
        ("counts from 6 degrees", "signed(celsius) - 5", "signed(celsius) - 6", "data"),
        ("prints the class one digit too high", "48 + class", "49 + class", "data"),
    ],
}


def main(url, prover, spec, build_dir, seed, count, work):
    read = lambda f: open(f"{build_dir}/{f}", encoding="utf-8").read().strip()
    build = json.loads(read("build.json"))
    name = build["contract"]["name"]
    histories = scenarios(name, build, int(seed), int(count))
    calls = f"{work}/calls.json"
    with open(calls, "w", encoding="utf-8") as f:
        json.dump(histories, f)
    node = observe(url, histories, read("creation.hex"), read("runtime.hex"))
    model = specified(prover, spec, build_dir, calls)
    if found := difference(histories, model, node):
        fail("SPEC_DISAGREES", f"{name}: {found[1]}")
    by_hand = check_by_hand(histories, model)
    seen = coverage(name, build, histories, node)
    text = open(spec, encoding="utf-8").read()
    controls = []
    for what, old, new, kind in CONTROLS[name]:
        if old not in text:
            sys.exit(f"error: the control `{what}` finds nothing to change in {spec}")
        wrong = f"{work}/SPEC.control"
        with open(wrong, "w", encoding="utf-8") as f:
            f.write(text.replace(old, new))
        found = difference(histories, specified(prover, wrong, build_dir, calls), node)
        if not found or found[0] != kind:
            fail("CONTROL_AGREES", f"{name}: a specification that {what} should differ in the {kind} first; found {found}")
        controls.append({"specification": what, "differs_in": kind})
    profile = build["evm"].get("profile", "default")
    steps = [s for h in node for s in h]
    summary = {"contract": name, "profile": profile, "histories": len(histories), "steps": len(steps), "checked_by_hand": by_hand,
               "outcomes": seen, "controls": controls}
    with open(f"{work}/summary.json", "w", encoding="utf-8") as f:
        json.dump(summary, f)
    reverted = sum(s["outcome"] == "reverted" for s in steps)
    print(f"agree: {name} ({profile}), {len(steps)} steps in {len(histories)} histories ({reverted} reverted, {by_hand} also checked "
          f"by hand); {len(controls)} wrong specifications disagree")


main(*sys.argv[1:])
PY

# The end of one job: stops its node and writes its exit status where the script reads it.
finish() {
  echo "$1" >"$2.status"
  [[ -z ${anvil_pid-} ]] || kill "$anvil_pid" 2>/dev/null || true
}

# One build on its own node.
replay() {
  local artifacts=$1 dir=$2 name
  mkdir "$dir"
  jq -r '.outputs | to_entries[] | "\(.value.sha256)  \(.key)"' "$artifacts/build.json" >"$dir/sums"
  (cd "$artifacts" && sha256sum --check --strict --quiet "$dir/sums") >"$dir/sums.log" 2>&1 ||
    mismatch DIGEST_MISMATCH "$artifacts: $(head -1 "$dir/sums.log")"
  name=$(jq -r .contract.name "$artifacts/build.json")
  grep -qF "\"$name\": $name" "$work/replay.py" || die "there are no scenarios for $name"
  start_node "$dir/anvil.log"
  python3 -I "$work/replay.py" "$url" "$here/.lake/build/bin/barchan-prove" "$repo/rattle/examples/$name/SPEC" "$artifacts" \
    "$seed" "$histories" "$dir"
}

# The compiled examples must be about the specifications as they are now.
examples_current() {
  cat >"$work/Current.lean" <<LEAN
import BarchanVerify.Prove.Examples.Payroll
import BarchanVerify.Prove.Examples.AllowanceToken
open BarchanVerify.Prove.Examples
example : Payroll.payroll = spec_model% "$repo/rattle/examples/batch/SPEC" $1 := rfl
example : AllowanceToken.token = spec_model% "$repo/rattle/examples/allowance_token/SPEC" $2 := rfl
LEAN
  lake env lean "$work/Current.lean" >"$work/current.log" 2>&1 ||
    mismatch EXAMPLE_STALE "rebuild BarchanVerify/Prove/Examples, a SPEC changed after it was compiled: $(head -1 "$work/current.log")"
}

# Each replay runs a node beside its client, so three jobs at a time are six processes at most.
(trap 'finish $? "$work/examples"' EXIT
  examples_current '"0 admin address, 1 supply uint256, 2 balances address uint256"' \
    '"0 minted uint256, 1 balances address uint256, 2 allowances address address uint256"') &
for i in "${!builds[@]}"; do
  while (($(jobs -rp | wc -l) >= 3)); do wait -n || true; done
  (trap 'finish $? "$work/$i"' EXIT; replay "${builds[$i]}" "$work/$i") &
done
wait || true
worst=0
for job in examples "${!builds[@]}"; do
  status=$(cat "$work/$job.status" 2>/dev/null || echo 1)
  # A mismatch says more than an environment error.
  if ((status != 0 && worst != 2)); then worst=$status; fi
done
((worst == 0)) || exit "$worst"

if [[ -n $out ]]; then
  mkdir -p "$(dirname "$out")"
  mkdir "$out" 2>/dev/null || mismatch REPORT_EXISTS "$out already exists"
  jq -s --arg revision "$revision" --argjson clean "$model_clean" --arg anvil "$anvil_version" --arg seed "$seed" '
    {schema: "barchan.spec-replay/1", result: "agree", evidence: "sampled calls, not a proof", seed: ($seed | tonumber), anvil: $anvil,
     provenance: {revision: $revision, verification_clean: $clean}, builds: .}' "$work"/*/summary.json >"$out/summary.json"
  echo "results: $out/summary.json"
fi
