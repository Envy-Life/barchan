"""The program half of the suite: each case's sources are in cases/programs/, and Python computes what they must do."""
import itertools
import math

OVERFLOW, ZERO, INDEX, ENUM, ASSERT = "0x11", "0x12", "0x32", "0x21", "0x01"
A = int("11" * 20, 16)


class Panic(Exception):
    pass


def fit(t, v):
    """Checks v against the type t, as the checked operators do."""
    lo, hi = bounds(t)
    if not lo <= v <= hi:
        raise Panic(OVERFLOW)
    return v


def wrap(t, v):
    n = int(t.lstrip("uint"))
    v %= 2**n
    return v - 2**n if t.startswith("int") and v >= 2 ** (n - 1) else v


def div(a, b):
    if b == 0:
        raise Panic(ZERO)
    return abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)


def rem(a, b):
    return a - b * div(a, b)


def bounds(t):
    n = int(t.lstrip("uint"))
    return (0, 2**n - 1) if t.startswith("uint") else (-(2 ** (n - 1)), 2 ** (n - 1) - 1)


def keccak(data):
    """Keccak-256, for the slots of mapping entries."""
    m = 2**64 - 1
    rot = lambda v, n: (v << n | v >> 64 - n) & m if n else v
    data += b"\x01" + b"\0" * (-(len(data) + 1) % 136)
    data = data[:-1] + bytes([data[-1] | 0x80])
    s = [[0] * 5 for _ in range(5)]
    for start in range(0, len(data), 136):
        for i in range(17):
            s[i % 5][i // 5] ^= int.from_bytes(data[start + 8 * i:start + 8 * i + 8], "little")
        r = 1
        for _ in range(24):
            c = [s[x][0] ^ s[x][1] ^ s[x][2] ^ s[x][3] ^ s[x][4] for x in range(5)]
            s = [[s[x][y] ^ c[x - 1] ^ rot(c[(x + 1) % 5], 1) for y in range(5)] for x in range(5)]
            x, y, held = 1, 0, s[1][0]
            for t in range(24):
                x, y = y, (2 * x + 3 * y) % 5
                held, s[x][y] = s[x][y], rot(held, (t + 1) * (t + 2) // 2 % 64)
            s = [[s[x][y] ^ (~s[(x + 1) % 5][y] & s[(x + 2) % 5][y]) for y in range(5)] for x in range(5)]
            for j in range(7):
                r = (r << 1 ^ (r >> 7) * 0x171) & 0xFF
                if r & 2:
                    s[0][0] ^= 1 << (1 << j) - 1
    return b"".join(s[i % 5][i // 5].to_bytes(8, "little") for i in range(4))


def word(v):
    return "0x%064x" % (v % 2**256)


def entry(slot, *keys):
    for k in keys:
        slot = int.from_bytes(keccak((k % 2**256).to_bytes(32, "big") + slot.to_bytes(32, "big")), "big")
    return slot


def show(v):
    return v if isinstance(v, (bool, str)) else str(v)


class Case:
    def __init__(self, name, title, args=(), types=None, logs=(), layout=None):
        self.name, self.title = name, title
        self.component = {"reference": {"source": f"{name}.sol", "contract": "C"},
                          "barchan": {"program": f"{name}.barchan"}}
        if layout:
            reason, writes = layout
            self.component["layout"] = {"reason": reason, "at": [
                {"step": step, "observable": "storage",
                 "observed": {"C": {word(slot): word(value) for slot, value in words.items()}}}
                for step, words in writes.items()]}
        self.steps = [{"deploy": "C", "from": "a", "args": [show(a) for a in args],
                       "expect": {"status": "success", "logs": list(logs)}}]
        if types:
            self.steps[0]["types"] = types
        self.failures = 0

    def run(self, signature, args, types, compute, who="a", kind="call", **extra):
        """`compute` returns the results, or raises Panic; None stands for a revert with no data."""
        try:
            got = compute()
            expect = {"status": "revert"} if got is None else \
                {"status": "success", "returns": {"types": f"({types})", "values": [show(v) for v in got]}}
        except Panic as p:
            expect = {"status": "revert", "panic": p.args[0]}
        self.failures += expect["status"] == "revert"
        if expect["status"] == "revert":
            extra.pop("logs", None)
        self.steps.append({kind: "C", "from": who, "signature": signature, "args": [show(a) for a in args],
                           "expect": {**expect, **extra}})

    def view(self, *a, **k):
        self.run(*a, kind="view", **k)


def log(event, *args):
    return {"emitter": "C", "event": event, "args": [show(a) for a in args]}


def widths():
    c = Case("widths", "Checked arithmetic at odd widths, on each side of each bound")
    for name, t, op, pairs in [
        ("add24", "uint24", lambda a, b: a + b, [(16777000, 215), (16777000, 216), (0, 0)]),
        ("sub136", "uint136", lambda a, b: a - b, [(2**135, 2**135), (2**135, 2**135 + 1), (2**136 - 1, 1)]),
        ("mul40", "int40", lambda a, b: a * b, [(-(2**20), 2**19), (2**20, 2**19), (-(2**39), -1), (-734003, 748982)]),
        ("mul248", "uint248", lambda a, b: a * b, [(2**124, 2**124), (2**124, 2**124 - 1), (2**247 + 1, 2), (0, 2**248 - 1)]),
        ("mul256", "int256", lambda a, b: a * b, [(-(2**255), 1), (-(2**255), -1), (-1, -(2**255)), (2**128, -(2**127)),
                                                  (2**128, 2**127), (2**254, -2), (2**254, 2)]),
    ]:
        for a, b in pairs:
            c.view(f"{name}({t},{t})", [a, b], t, lambda: [fit(t, op(a, b))])
    for a in (-(2**71), -(2**71) + 1, 5):
        c.view("neg72(int72)", [a], "int72", lambda: [fit("int72", -a)])
    for a, b in ((65535, 2**48), (65535, 2**48 + 4294967297), (2, 2**63 - 1), (2, 2**63 - 2), (0, 2**64 - 1)):
        c.view("widen(uint16,uint64)", [a, b], "uint64", lambda: [fit("uint64", fit("uint64", a * b) + a)])
    return c


def division():
    c = Case("division", "Division rounds to zero and the remainder follows the dividend")
    for a, b in ((-32768, -1), (-32768, 7), (32767, -10), (-9, 10), (-32768, -32768), (13, 0), (0, -5)):
        c.view("quot(int16,int16)", [a, b], "int16", lambda: [fit("int16", div(a, b))])
        c.view("rest(int16,int16)", [a, b], "int16", lambda: [rem(a, b)])
        c.view("wrap_quot(int16,int16)", [a, b], "int16", lambda: [wrap("int16", div(a, b))])
    for a, b in ((-(2**255), -1), (-(2**255), 3), (2**255 - 1, -(2**255))):
        c.view("quot256(int256,int256)", [a, b], "int256", lambda: [fit("int256", div(a, b))])
    for a, b in ((2**96 - 1, 1013), (4, 5), (4, 0)):
        c.view("udiv(uint96,uint96)", [a, b], "uint96,uint96", lambda: [div(a, b), rem(a, b)])
    return c


def wrapping():
    c = Case("wrapping", "Wrapping operators match unchecked blocks")
    for a, b in ((-(2**55), -(2**55)), (2**55 - 1, 2**55 - 1), (-(2**55), 1), (123456789012345, -9876543210)):
        c.view("all56(int56,int56)", [a, b], "int56,int56,int56,int56",
               lambda: [wrap("int56", v) for v in (a + b, a - b, a * b, -a)])

    def mix(h, n):
        for i in range(n):
            h = (h ^ i) * 16777619 % 2**32
            h = (h + (h << 5)) % 2**32
        return h
    for h, n in ((2166136261, 19), (0, 255), (7, 0)):
        c.view("hash(uint32,uint8)", [h, n], "uint32", lambda: [mix(h, n)])
    for a, b in ((2**127, 2), (2**128 - 1, 1), (2**64 + 3, 2**64 + 5)):
        c.view("mixed(uint128,uint128)", [a, b], "uint128", lambda: [fit("uint128", a * b % 2**128 + 1)])
    return c


def shifts():
    c = Case("shifts", "Shifts drop bits, extend signs and take amounts past the width")
    for a, n in ((-5, 1), (-(2**71), 71), (-(2**71), 72), (2**71 - 1, 3), (-1, 65535), (12345678901234567, 60)):
        c.view("signed(int72,uint16)", [a, n], "int72,int72", lambda: [wrap("int72", a << n), a >> n])
    for a, n in ((2**40 - 1, 39), (2**40 - 1, 40), (0x9876543210, 12), (1, 2**256 - 1), (1, 256)):
        c.view("unsigned(uint40,uint256)", [a, n], "uint40,uint40",
               lambda: [(a << n) % 2**40 if n < 40 else 0, a >> n if n < 40 else 0])
    for a, n in ((0x0123456789, 4), (0xFEDCBA9876, 39), (0xFEDCBA9876, 40), (0, 255)):
        c.view("fixed_bytes(bytes5,uint8)", ["0x%010x" % a, n], "bytes5,bytes5,bytes5",
               lambda: ["0x%010x" % (v % 2**40) for v in (a << n, a >> n, ~a)])
    text = bytes(range(0xC0, 0xE0))
    for i in (0, 17, 31):
        c.view("nth(bytes32,uint8)", ["0x" + text.hex(), i], "bytes1", lambda: ["0x%02x" % text[i]])
    return c


def casts():
    c = Case("casts", "Chains of conversions keep the low bits of integers and the first bytes of bytesN")
    for x in (0x1FF80, 0x7F, 2**256 - 1, 0xAB00):
        low = x % 256
        s = wrap("int8", low)
        c.view("chain(uint256)", [x], "uint8,int8,int64,uint64,uint24", lambda: [low, s, s, s % 2**64, s % 2**24])
    for b in (0x80FF0102, 0x00000001):
        c.view("bytes_and_ints(bytes4)", ["0x%08x" % b], "uint32,bytes2,bytes8,uint64",
               lambda: [b, "0x%04x" % (b >> 16), "0x%08x00000000" % b, b << 32])
    a = 0xDEAD00000000000000000000000000000000BEEF
    c.view("account(address)", ["0x%040x" % a], "uint160,bytes20,address",
           lambda: [a, "0x%040x" % a, "0x%040x" % (a ^ 0xFF)])
    return c


def sieve():
    c = Case("sieve", "Nested loops with break and continue sieve primes")
    for limit in (0, 2, 3, 30, 200, 201, 230):
        found = [n for n in range(2, limit) if all(n % d for d in range(2, n))]

        def run():
            if limit > 200:  # 14 * 14 = 196, so 2 marks 200 first
                raise Panic(INDEX)
            return [len(found), found[-1] if found else 0]
        c.view("primes(uint16)", [limit], "uint256,uint256", run)
    return c


def euclid():
    c = Case("euclid", "While loops: a common divisor, a square root and a Collatz walk")
    for a, b in ((2**127, 6 * 5**20), (0, 9), (1071, 462), (3**80, 3**40 * 2)):
        c.view("gcd(uint128,uint128)", [a, b], "uint128", lambda: [math.gcd(a, b)])
    for n in (0, 1, 2, 3, 99, 10**40 - 1, 2**256 - 1):
        c.view("root(uint256)", [n], "uint256", lambda: [math.isqrt(n)])

    def walk(n):
        steps, top = 0, n
        while n != 1:
            n = n // 2 if n % 2 == 0 else fit("uint64", 3 * n + 1)
            steps, top = steps + 1, max(n, top)
        return [steps, top]
    for n in (1, 27, 97, 2**64 - 1):
        c.view("collatz(uint64)", [n], "uint32,uint64", lambda: walk(n))
    return c


def diamond():
    ran = lambda who, t: log("Ran(uint8 indexed,uint256)", who, t)
    c = Case("diamond", "A diamond's constructors and super calls follow the linearization", [4], "(uint256)",
             [ran(0, 5), ran(2, 56), ran(3, 567)])
    c.view("read()", [], "uint256", lambda: [5679])
    # C.step -> Right -> Left -> Root: n is tripled, then doubled, then incremented.
    c.run("step(uint256)", [11], "uint256", lambda: [((11 * 3 * 2 + 1) + 7) * 5], logs=[ran(1, 5679321)])
    c.run("left(uint256)", [11], "uint256", lambda: [11 * 2 + 1], logs=[ran(1, 567932121)])
    c.view("read()", [], "uint256", lambda: [567932121])
    return c


def events():
    c = Case("events", "Indexed and plain fields of small types, and logs lost to a later failure")
    mixed = "Mixed(int8 indexed,bytes4 indexed,bool indexed,uint24,int40,bytes3,uint8)"
    for a, b, flag, d, e, f, g in ((-7, "0x01020304", True, 2**24 - 1, -(2**39), "0xaabbcc", 2),
                                   (127, "0xffffffff", False, 0, -1, "0x000001", 0)):
        logs = [log(mixed, a, b, flag, d, e, f, g), log("Bare()")]
        if flag:
            logs.append(log("Where(address indexed,address,uint8 indexed)", "@a", "@C", g))
        c.run("all(int8,bytes4,bool,uint24,int40,bytes3,uint8)", [a, b, flag, d, e, f, g], "", lambda: [], logs=logs)
    for n in (2, 3, 4, 0):
        def run():
            if n == 4:
                raise Panic(ASSERT)
            return None if n == 3 else []
        c.run("lost(uint8)", [n], "", run, logs=[log("Bare()")] * n)
    c.run("all(int8,bytes4,bool,uint24,int40,bytes3,uint8)", [0, "0x00000000", True, 0, 0, "0x000000", 3], "", lambda: None)
    return c


def slots():
    c = Case("slots", "Fields and nested mapping entries land at Solidity's slots")
    tag = 0xF00D << 200
    who = A
    c.run("write(uint256,int256,bytes32)", [300, 5, word(tag)], "", lambda: [], logs=[], storage={"C": {
        word(0): word(300), word(entry(1, who, 300)): word(-5), word(2): word(tag), word(entry(3, tag)): word(1),
        word(entry(4, -1)): word(300), word(entry(4, 44)): word(1)}})
    c.run("write(uint256,int256,bytes32)", [255, -(2**255), word(tag)], "", over)
    c.run("write(uint256,int256,bytes32)", [255, -1, word(tag)], "", lambda: [], logs=[], storage={"C": {
        word(0): word(555), word(entry(1, who, 255)): word(1), word(entry(3, tag)): word(0), word(entry(4, -1)): word(256)}})
    c.view("scored(int8)", [-1], "uint16", lambda: [256])
    c.run("write(uint256,int256,bytes32)", [65535, 0, word(tag)], "", over)
    c.view("read(address,uint256)", ["@a", 300], "int256", lambda: [-5])
    return c


def over():
    raise Panic(OVERFLOW)


def states():
    c = Case("states", "An enum drives a sale, through a checked uint8 counter",
             layout=("Solidity packs the enum, the uint8 and the uint64 into one slot. Barchan gives each a slot.",
                     # state, bids and best take slots 0, 1 and 2.
                     {2: {0: 1}, 3: {1: 100, 2: 5}, 6: {0: 2, 1: 200, 2: 2**64 - 1}, 9: {0: 3}}))
    moved = lambda a, b: log("Moved(uint8 indexed,uint8)", a, b)
    read = lambda *v: c.view("read()", [], "uint8,uint8,uint64,bool", lambda: v)
    c.run("bid(uint64)", [5], "", lambda: None)
    c.run("open()", [], "", lambda: [], logs=[moved(0, 1)])
    c.run("bid(uint64)", [5], "", lambda: [], logs=[])
    c.run("bid(uint64)", [5], "", lambda: None)
    read(1, 100, 5, False)
    c.run("bid(uint64)", [2**64 - 1], "", lambda: [], logs=[moved(1, 2)])
    read(2, 200, 2**64 - 1, True)

    def bad():
        raise Panic(ENUM)
    c.run("jump(uint8)", [4], "", bad)
    c.run("jump(uint8)", [3], "", lambda: [], logs=[moved(2, 3)])
    read(3, 200, 2**64 - 1, True)
    return c


def matrix():
    c = Case("matrix", "Nested arrays of structs, and an insertion sort by tuple swaps")
    for seed, r, col in ((-9, 1, 2), (2**62, 0, 0), (-(2**63), 1, 1), (5, 2, 0), (5, 0, 3)):
        def run():
            if seed == -(2**63):  # -2^63 * -1
                raise Panic(OVERFLOW)
            if r > 1 or col > 2:
                raise Panic(INDEX)
            return [seed * (col - 1), r * 3 + col, 0]
        c.view("pick(int64,uint256,uint256)", [seed, r, col], "int64,uint8,int256", run)
    for x in itertools.islice(itertools.permutations([7, 2**32 - 1, 7, 0]), 0, 24, 5):
        c.view("sorted(uint32,uint32,uint32,uint32)", x, "uint32,uint32,uint32,uint32", lambda: sorted(x))
    return c


def lazy():
    c = Case("lazy", "Only the operands that are needed run")
    hits = 0
    for a, b, d in ((True, False, True), (False, True, False), (True, True, False)):
        hits |= 1 | (2 if a else 0) | (4 if not (a and b) else 0)
        c.run("logic(bool,bool,bool)", [a, b, d], "bool", lambda: [a and b or d], logs=[])
        c.view("read()", [], "uint256", lambda: [hits])
    for a in (False, True):
        hits |= 16 | (32 if a else 64)
        c.run("choose(bool)", [a], "uint256", lambda: [hits if a else hits + 1000], logs=[])
    for d in (0, 10, 11):
        c.view("guard(uint256)", [d], "bool", lambda: [d == 0 or 100 // d > 9])
    return c


def bits():
    c = Case("bits", "Library functions count, scan and reverse bits")
    for x in (0, 2**256 - 1, 0xF0F << 100):
        c.view("count(uint256)", [x], "uint8", lambda: [bin(x).count("1")] if x != 2**256 - 1 else over())
        c.view("log2(uint256)", [x], "uint256", lambda: [x.bit_length() - 1] if x else None)
        m = 2**256 - 1
        c.view("mask(uint256)", [x], "uint256,uint256,uint256", lambda: [x & 0xFF, x | 0xFE, (x ^ m) & 0xF0F0])
    for x in (1, 0x80000001, 0x12345678):
        c.view("reverse(uint32)", [x], "uint32", lambda: [int(f"{x:032b}"[::-1], 2)])
    return c


def recursion():
    c = Case("recursion", "Deep, mutual and nested recursion")
    for m, n, v in ((2, 3, 9), (3, 3, 61), (0, 0, 1)):
        c.view("ack(uint256,uint256)", [m, n], "uint256", lambda: [v])
    for n in (0, 77, 200):
        c.view("even(uint256)", [n], "bool", lambda: [n % 2 == 0])
    for b, e in ((3, 161), (3, 162), (2, 255), (7, 0), (0, 5)):
        c.view("power(uint256,uint256)", [b, e], "uint256", lambda: [fit("uint256", b**e)])
    return c


def roles():
    c = Case("roles", "Two files, a private base state and an overridden limit", ["@b"], "(address)")
    put = lambda who, v, s: log("Put(address indexed,uint128,uint256)", who, v, s)
    big = 2**128 - 1
    c.run("put(uint128)", [big], "", lambda: [], logs=[put("@a", big, big)])
    c.run("put(uint128)", [big], "", lambda: [], who="c", logs=[put("@c", big, 2 * big)])
    c.run("take(uint128)", [1], "", over, who="b")
    c.run("take(uint128)", [big], "", lambda: [], logs=[])
    c.run("take(uint128)", [1], "", over)
    c.run("take(uint128)", [1], "", lambda: [], who="c", logs=[])
    c.run("put(uint128)", [0], "", lambda: None)
    c.run("reset()", [], "", lambda: None)
    c.run("reset()", [], "", lambda: [], who="b", logs=[log("Paused(address indexed,uint256)", "@b", 4)])
    c.run("put(uint128)", [0], "", lambda: [], logs=[put("@a", 0, big - 1)])
    c.view("total()", [], "uint256", lambda: [big - 1])
    return c


def compound():
    c = Case("compound", "Compound assignments to mapping entries whose keys have side effects")
    at, cursor = {}, 0
    for n in (3, 6, 0):
        for i in range(n):
            cursor += 1
            at[i % 4] = at.get(i % 4, 0) + cursor * 10
            cursor += 1
            at[cursor] = i
        cursor += 1
        at[cursor] = ((at.get(cursor, 0) ^ 0xABC) << 3) % 1001 // 7
        c.run("spread(uint256)", [n], "uint256", lambda: [at[cursor]], logs=[])
        for i in (0, 1, 2, 3, 8):
            c.view("read(uint256)", [i], "uint256", lambda: [at.get(i, 0)])
    return c


def comparisons():
    c = Case("comparisons", "Order and equality across widths, signs, bytes and addresses")
    for a, b in ((-1, 1), (-(2**23), 2**23 - 1), (5, 5), (-2, -3)):
        c.view("ints(int24,int24)", [a, b], "bool,bool,bool,bool,bool", lambda: [a < b, a <= b, a > b, a >= b, a == b])
    for a, b in ((-128, -128), (-1, 2**199 - 1), (0, -(2**199))):
        c.view("mixed(int8,int200)", [a, b], "bool,bool", lambda: [a < b, a != b])
    for a, b in ((0x1234, 0x123400000000), (0x1234, 0x123400000001), (0xFF00, 0x00FF00000000)):
        c.view("fixed_bytes(bytes2,bytes6)", ["0x%04x" % a, "0x%012x" % b], "bool,bool,bool",
               lambda: [a << 32 < b, a << 32 == b, a << 32 > b])
    for a, b in ((2**160 - 1, 1), (1, 2**159)):
        c.view("people(address,address)", ["0x%040x" % a, "0x%040x" % b], "bool,address",
               lambda: [a < b, "0x%040x" % max(a, b)])
    return c


def cases():
    for make in (widths, division, wrapping, shifts, casts, sieve, euclid, diamond, events, slots, states, matrix, lazy,
                 bits, recursion, roles, compound, comparisons):
        c = make()
        yield {
            "id": f"programs/{c.name}",
            "title": c.title,
            "capability": "review.programs",
            "class": "runtime-failure" if c.failures else "valid",
            "derivation": f"programs.py, `{c.name}`: computed in Python integers from the language reference.",
            "components": {"C": c.component},
            "steps": c.steps,
        }
