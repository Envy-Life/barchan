"""The exchange half of the suite: an integer model of two ERC-20s and a pool, and histories run on it.

The model follows the RFC's constant product (out = floor(997 d y / (1000 x + 997 d)), whole amounts below 2^112)
and the ERC-20 rules. It never looks at a contract, and it predicts the outcome, logs and every view of each step.
"""
import copy
import random

CAP = 2**112 - 1
MAX = 2**256 - 1
FIX = "../../../../tests/fixtures/"
TOKEN = {"reference": {"source": FIX + "token/ReferenceToken.sol", "contract": "ReferenceToken"},
         "barchan": {"example": "token", "mir": FIX + "token/real-token.txt"}}
POOL = {"reference": {"source": FIX + "pool/ReferencePool.sol", "contract": "ReferencePool"},
        "barchan": {"example": "pool", "mir": FIX + "pool/real-pool.txt"}}
SOLIDITY = {"reference": True}
TRANSFER = "Transfer(address indexed,address indexed,uint256)"
APPROVAL = "Approval(address indexed,address indexed,uint256)"


class Revert(Exception):
    def __init__(self, **data):
        self.data = data


def need(ok, **data):
    if not ok:
        raise Revert(**data)


class Token:
    def __init__(self, holder, supply):
        self.supply, self.bal, self.allow = supply, {holder: supply}, {}

    def move(self, w, me, src, dst, v):
        need(src != 0 and dst != 0 and self.bal.get(src, 0) >= v)
        self.bal[src] = self.bal.get(src, 0) - v
        self.bal[dst] = self.bal.get(dst, 0) + v
        w.log(me, TRANSFER, src, dst, v)

    def transfer(self, w, me, who, dst, v):
        self.move(w, me, who, dst, v)
        return [True]

    def approve(self, w, me, who, spender, v):
        need(spender != 0)
        self.allow[who, spender] = v
        w.log(me, APPROVAL, who, spender, v)
        return [True]

    def transferFrom(self, w, me, who, src, dst, v):
        need(self.allow.get((src, who), 0) >= v)
        self.allow[src, who] = self.allow.get((src, who), 0) - v
        self.move(w, me, src, dst, v)
        return [True]


class Moody(Token):
    mood = reentered = 0

    def setMood(self, w, me, who, m):
        self.mood = m
        return []

    def fund(self, w, me, who, pool, v):
        self.move(w, me, who, me, v)
        self.approve(w, me, me, pool, v)
        return []

    def transfer(self, w, me, who, dst, v):
        m = self.mood
        if m == 4:
            self.mood = 0
            self.reentered = w.c[who].swapYForX(w, who, me, 77, 0)[0]
        need(m in (0, 4))  # the pool accepts only one canonical true word, so every other mood fails it
        return super().transfer(w, me, who, dst, v)


class Pool:
    def __init__(self, x, y):
        self.t, self.r, self.total, self.shares = (x, y), [0, 0], 0, {}

    def pull(self, w, me, who, i, v):
        w.c[self.t[i]].transferFrom(w, self.t[i], me, who, me, v)

    def pay(self, w, me, who, i, v):
        w.c[self.t[i]].transfer(w, self.t[i], me, who, v)

    def swap(self, w, me, who, i, d, least):
        x, y = self.r[i], self.r[1 - i]
        need(d <= CAP and least <= CAP and x and y and d and x + d <= CAP)
        out = quote(x, y, d)
        need(out and out >= least)
        self.r[i], self.r[1 - i] = x + d, y - out
        self.pull(w, me, who, i, d)
        self.pay(w, me, who, 1 - i, out)
        w.log(me, "Swap(address indexed,uint256,uint256,bool)", who, d, out, i == 0)
        return [out]

    def swapXForY(self, w, me, who, d, least):
        return self.swap(w, me, who, 0, d, least)

    def swapYForX(self, w, me, who, d, least):
        return self.swap(w, me, who, 1, d, least)

    def seed(self, w, me, who, ax, ay):
        need(self.total == 0 and 0 < ax <= CAP and 0 < ay <= CAP)
        return self.mint(w, me, who, ax, [ax, ay])[:1]

    def mint(self, w, me, who, s, cost):
        self.r = [r + c for r, c in zip(self.r, cost)]
        self.total += s
        self.shares[who] = self.shares.get(who, 0) + s
        for i in (0, 1):
            self.pull(w, me, who, i, cost[i])
        w.log(me, "Deposit(address indexed,uint256,uint256,uint256)", who, s, *cost)
        return cost

    def addLiquidity(self, w, me, who, s, *most):
        need(s <= CAP and max(most) <= CAP and self.total and s)
        cost = [-(-s * r // self.total) for r in self.r]
        need(all(c <= m for c, m in zip(cost, most)))
        need(self.total + s <= CAP and all(r + c <= CAP for r, c in zip(self.r, cost)))
        return self.mint(w, me, who, s, cost)

    def removeLiquidity(self, w, me, who, s, *least):
        need(s <= CAP and max(least) <= CAP and 0 < s <= self.shares.get(who, 0))
        paid = [s * r // self.total for r in self.r]
        need(all(p and p >= m for p, m in zip(paid, least)))
        self.r = [r - p for r, p in zip(self.r, paid)]
        self.total -= s
        self.shares[who] -= s
        for i in (0, 1):
            self.pay(w, me, who, i, paid[i])
        w.log(me, "Withdraw(address indexed,uint256,uint256,uint256)", who, s, *paid)
        return paid


class Router:
    def __init__(self, pool, x, y):
        self.pool, self.x, self.y = pool, x, y

    def enter(self, w, me, who, d):
        w.c[self.x].transferFrom(w, self.x, me, who, me, d)
        w.c[self.x].approve(w, self.x, me, self.pool, d)

    def one(self, w, me, who, d, least):
        self.enter(w, me, who, d)
        out = w.c[self.pool].swapXForY(w, self.pool, me, d, least)[0]
        w.c[self.y].transfer(w, self.y, me, who, out)
        return out

    def swapThenCheck(self, w, me, who, d, wanted):
        out = self.one(w, me, who, d, 0)
        need(out >= wanted, error={"signature": "Short(uint256,uint256)", "args": [str(out), str(wanted)]})
        return [out]

    def swapTwice(self, w, me, who, first, second, least):
        return [self.one(w, me, who, first, 0), self.one(w, me, who, second, least)]

    def trySwap(self, w, me, who, d, least):
        self.enter(w, me, who, d)
        before = copy.deepcopy((w.c, w.logs))
        ok, out = True, 0
        try:
            out = w.c[self.pool].swapXForY(w, self.pool, me, d, least)[0]
        except Revert:
            (w.c, w.logs), ok = before, False
        w.log(me, "Tried(bool,uint256,uint256)", ok, out, 0)
        return []


def quote(x, y, d):
    return 997 * d * y // (1000 * x + 997 * d)


SIGNATURES = {
    "transfer": ("address,uint256", "bool"), "approve": ("address,uint256", "bool"),
    "transferFrom": ("address,address,uint256", "bool"), "swapXForY": ("uint256,uint256", "uint256"),
    "swapYForX": ("uint256,uint256", "uint256"), "seed": ("uint256,uint256", "uint256"),
    "addLiquidity": ("uint256,uint256,uint256", "uint256,uint256"),
    "removeLiquidity": ("uint256,uint256,uint256", "uint256,uint256"), "setMood": ("uint256", ""),
    "fund": ("address,uint256", ""), "swapThenCheck": ("uint256,uint256", "uint256"),
    "swapTwice": ("uint256,uint256,uint256", "uint256,uint256"), "trySwap": ("uint256,uint256", ""),
}


def show(v):
    if isinstance(v, bool):
        return v
    if isinstance(v, str):
        return "@" + v
    return "0x" + "00" * 20 if v is None else str(v)


class World:
    """`x` and `y` are the pool's first and second token, whichever of X and Y each is."""

    def __init__(self, order, seed=None, supply=(10**21, 10**21), moody=None, router=False, approve=None):
        self.c, self.logs, self.steps, self.failures = {}, [], [], 0
        self.x, self.y = ("X", "Y") if order == "xy" else ("Y", "X")
        self.components = {"X": TOKEN, "Y": TOKEN, "P": POOL}
        self.people = ["a", "b", "c", "P"]
        peers = "Peers.sol"
        if moody is not None:
            name = (self.x, self.y)[moody]
            self.components[name] = {"reference": {"source": peers, "contract": "Moody"}, "barchan": SOLIDITY}
            self.people.append(name)
        for name in "XY":
            i = (self.x, self.y).index(name)
            made = (Moody if moody == i else Token)("a", supply[i])
            self.c[name] = made
            self.deploy(name, "a", "(address,uint256)", ["@a", str(supply[i])], [(name, TRANSFER, 0, "a", supply[i])])
        self.c["P"] = Pool(self.x, self.y)
        self.deploy("P", "a", "(address,address)", ["@" + self.x, "@" + self.y], [])
        if router:
            self.people.append("R")
            self.components["R"] = {"reference": {"source": peers, "contract": "Router"}, "barchan": SOLIDITY}
            self.c["R"] = Router("P", self.x, self.y)
            self.deploy("R", "a", "(address,address,address)", ["@P", "@" + self.x, "@" + self.y], [])
        if seed:
            for t, v in zip((self.x, self.y), approve or supply):
                self.do("a", t, "approve", "P", v)
            self.do("a", "P", "seed", *seed)

    def log(self, emitter, event, *args):
        self.logs.append((emitter, event, *args))

    def deploy(self, name, who, types, args, logs):
        self.logs = logs
        self.steps.append({"deploy": name, "from": who, "types": types, "args": args, "expect": self.expect({})})

    def expect(self, data):
        logs = []
        for emitter, event, *args in self.logs:
            kinds = event[event.index("(") + 1:-1].split(",")
            shown = [show(None if v == 0 and "address" in k else v) for v, k in zip(args, kinds)]
            logs.append({"emitter": emitter, "event": event, "args": shown})
        return {"status": "success", **data, "logs": logs, "views": self.views()}

    def views(self):
        def view(of, signature, types, values, *args):
            return {"of": of, "signature": signature, "args": list(args),
                    "returns": {"types": f"({types})", "values": [show(v) for v in values]}}
        out = []
        deployed = {s.get("deploy") for s in self.steps}
        for t in "XY":
            if t not in deployed:
                continue
            token = self.c[t]
            out.append(view(t, "totalSupply()", "uint256", [token.supply]))
            for p in self.people:
                if p not in "abc" and p not in deployed:
                    continue
                out.append(view(t, "balanceOf(address)", "uint256", [token.bal.get(p, 0)], "@" + p))
            for (o, s), v in sorted(token.allow.items()):
                out.append(view(t, "allowance(address,address)", "uint256", [v], "@" + o, "@" + s))
        if "P" in deployed:
            pool = self.c["P"]
            out.append(view("P", "reserves()", "uint256,uint256", pool.r))
            out.append(view("P", "totalShares()", "uint256", [pool.total]))
            for p in "abc":
                out.append(view("P", "sharesOf(address)", "uint256", [pool.shares.get(p, 0)], "@" + p))
        return out

    def do(self, who, target, name, *args):
        """Runs one call on the model, records its step, and returns its results, or None if it reverts."""
        before = copy.deepcopy(self.c)
        self.logs = []
        params, results = SIGNATURES[name]
        try:
            values = getattr(self.c[target], name)(self, target, who, *args)
            data = {"returns": {"types": f"({results})", "values": [show(v) for v in values]}}
        except Revert as r:
            self.c, self.logs, values, data = before, [], None, {"status": "revert", **r.data}
            self.failures += 1
        kinds = params.split(",")
        shown = [show(None if v == 0 and k == "address" else v) for v, k in zip(args, kinds)]
        self.steps.append({"call": target, "from": who, "signature": f"{name}({params})", "args": shown,
                           "expect": self.expect(data)})
        return values

    def raw(self, who, target, calldata, value="0"):
        """A malformed call: it must fail with no data and change nothing."""
        self.logs = []
        self.failures += 1
        self.steps.append({"call": target, "from": who, "calldata": calldata, "value": value,
                           "expect": self.expect({"status": "revert"})})

    def give(self, who, t, v):
        """Hands `who` v of t and lets the pool spend it."""
        self.do("a", t, "transfer", who, v)
        self.do(who, t, "approve", "P", v)

    def ok(self, *a):
        assert self.do(*a) is not None, a

    def fails(self, *a):
        assert self.do(*a) is None, a


def scenarios(order):
    """Yields (name, title, world) for one token order."""
    w = World(order, (7919, 104729))
    w.ok("a", "P", "swapXForY", 613, quote(7919, 104729, 613))
    yield "exact-minimum", "The minimum is exactly the quote", w

    w = World(order, (7919, 104729))
    w.fails("a", "P", "swapXForY", 613, quote(7919, 104729, 613) + 1)
    w.ok("a", "P", "swapXForY", 613, quote(7919, 104729, 613))
    yield "one-above-minimum", "One above the quote fails, then the quote passes", w

    w = World(order, (60013, 4099))
    out = quote(4099, 60013, 271)
    w.fails("a", "P", "swapYForX", 271, out + 1)
    w.ok("a", "P", "swapYForX", 271, out)
    yield "other-direction", "The same boundary for the second token in", w

    w = World(order, (2**111 + 12345, CAP), (MAX, MAX))
    room = CAP - w.c["P"].r[0]
    w.fails("a", "P", "swapXForY", room + 1, 0)
    w.ok("a", "P", "swapXForY", room, quote(2**111 + 12345, CAP, room))
    w.fails("a", "P", "swapXForY", 1, 0)
    w.ok("a", "P", "swapYForX", 3, 0)
    yield "reserve-cap", "A reserve reaches 2^112 - 1 and no further", w

    w = World(order, (10**18, 5000))
    d = -(-1000 * 10**18 // (997 * 4999))
    assert quote(10**18, 5000, d) == 1 and quote(10**18, 5000, d - 1) == 0
    w.fails("a", "P", "swapXForY", d - 1, 0)
    w.ok("a", "P", "swapXForY", d, 1)
    yield "smallest-payout", "The smallest input that pays 1, and one less", w

    w = World(order, (333, 777))
    w.fails("a", "P", "swapXForY", 0, 0)
    w.fails("a", "P", "swapXForY", 10, CAP + 1)
    w.fails("a", "P", "swapYForX", 10, MAX)
    w.fails("a", "P", "swapYForX", MAX, 0)
    w.ok("a", "P", "swapYForX", 10, 0)
    yield "extreme-arguments", "Zero and oversized arguments fail before any transfer", w

    w = World(order, (88811, 23456))
    w.give("b", w.x, 4001)
    w.ok("b", "P", "swapXForY", 4001, quote(88811, 23456, 4001))
    w.fails("b", "P", "swapXForY", 1, 0)
    w.fails("c", "P", "swapXForY", 1, 0)
    yield "exact-allowance", "Another caller spends all it has, then fails", w

    w = World(order, (88811, 23456))
    w.ok("a", w.x, "transfer", "c", 9000)
    w.ok("c", w.x, "approve", "P", 1999)
    w.fails("c", "P", "swapXForY", 2000, 0)
    w.ok("c", w.x, "approve", "P", 2000)
    w.ok("c", "P", "swapXForY", 2000, 0)
    yield "allowance-one-short", "An allowance one short, then exact", w

    w = World(order, (88811, 23456))
    w.ok("a", w.y, "transfer", "b", 1233)
    w.ok("b", w.y, "approve", "P", MAX)
    w.fails("b", "P", "swapYForX", 1234, 0)
    w.ok("b", "P", "swapYForX", 1233, 0)
    yield "balance-one-short", "A balance one short under the largest allowance, which is finite", w

    w = World(order, (1_000_003, 2_000_029))
    w.give("b", w.x, 50_000)
    w.give("b", w.y, 50_000)
    for i, (who, d) in enumerate([("a", 7001), ("b", 13), ("a", 90011), ("b", 20011), ("b", 29976), ("a", 1)]):
        w.do(who, "P", ("swapXForY", "swapYForX")[i % 2], d, 0)
    w.ok("b", "P", "swapYForX", 20026, 0)
    yield "alternating-history", "Two callers alternate directions", w

    w = World(order, (1009, 10007))
    w.give("b", w.x, 400)
    w.give("b", w.y, 4000)
    x, y = -(-333 * 1009 // 1009), -(-333 * 10007 // 1009)
    w.fails("b", "P", "addLiquidity", 333, x, y - 1)
    w.fails("b", "P", "addLiquidity", 333, x - 1, y)
    w.ok("b", "P", "addLiquidity", 333, x, y)
    w.fails("b", "P", "addLiquidity", 0, 10, 10)
    yield "join-rounds-up", "Joining costs the ceiling, at the exact maxima and one below", w

    w = World(order, (1009, 10007))
    w.ok("a", "P", "swapXForY", 97, 0)
    r = w.c["P"].r
    px, py = 501 * r[0] // 1009, 501 * r[1] // 1009
    w.fails("a", "P", "removeLiquidity", 501, px + 1, py)
    w.fails("a", "P", "removeLiquidity", 501, px, py + 1)
    w.ok("a", "P", "removeLiquidity", 501, px, py)
    w.fails("a", "P", "removeLiquidity", 509, 0, 0)
    w.ok("a", "P", "removeLiquidity", 508, 0, 0)
    yield "leave-rounds-down", "Leaving pays the floor, at the exact minima and one above", w

    w = World(order, (5150, 90210))
    w.ok("a", "P", "removeLiquidity", 5150, 5150, 90210)
    w.fails("a", "P", "swapXForY", 5, 0)
    w.give("b", w.x, 31)
    w.give("b", w.y, 37)
    w.ok("b", "P", "seed", 31, 37)
    w.fails("a", "P", "seed", 1, 1)
    yield "drain-and-reseed", "A drained pool takes a new seed from another caller", w

    w = World(order)
    w.fails("a", "P", "swapXForY", 10, 0)
    w.fails("a", "P", "addLiquidity", 1, 10, 10)
    w.fails("a", "P", "removeLiquidity", 1, 0, 0)
    w.ok("a", w.x, "approve", "P", CAP)
    w.ok("a", w.y, "approve", "P", CAP)
    w.fails("a", "P", "seed", 0, 5)
    w.fails("a", "P", "seed", 5, 0)
    w.fails("a", "P", "seed", CAP + 1, 5)
    w.ok("a", "P", "seed", 1, 1)
    w.fails("a", "P", "swapXForY", 1000000, 0)
    yield "empty-pool", "Nothing works before a seed, and a reserve of 1 never pays out", w

    w = World(order, (4242, 1717))
    w.ok("a", w.y, "transfer", "P", 999)
    w.ok("a", "P", "swapXForY", 100, quote(4242, 1717, 100))
    yield "donation-is-ignored", "Tokens sent straight to the pool change no quote", w

    w = World(order, (4096, 65536))
    w.give("b", w.x, 1024)
    w.give("b", w.y, 16384)
    w.ok("b", "P", "addLiquidity", 1024, 1024, 16384)
    for d in (4000, 7000, 11000):
        w.ok("a", "P", "swapYForX", d, 0)
    w.fails("b", "P", "removeLiquidity", 1025, 0, 0)
    w.ok("b", "P", "removeLiquidity", 1024, 0, 0)
    yield "fees-to-providers", "A second provider leaves with a share of the fees", w

    w = World(order, supply=(MAX, 12345))
    w.ok("a", w.x, "approve", "b", MAX)
    w.ok("b", w.x, "transferFrom", "a", "c", MAX - 5)
    w.fails("b", w.x, "transferFrom", "a", "c", 6)
    w.ok("b", w.x, "transferFrom", "a", "c", 5)
    w.ok("c", w.x, "transfer", "c", MAX)
    w.fails("a", w.x, "transfer", "b", 1)
    yield "largest-supply", "The whole word moves, and the largest allowance is finite", w

    w = World(order, supply=(901, 902))
    w.ok("b", w.y, "transfer", "c", 0)
    w.ok("a", w.y, "approve", "a", 500)
    w.ok("a", w.y, "transferFrom", "a", "a", 400)
    w.fails("a", w.y, "transferFrom", "a", "a", 101)
    w.ok("a", w.y, "approve", "a", 2000)
    w.fails("a", w.y, "transferFrom", "a", "a", 903)
    w.ok("a", w.y, "transferFrom", "a", "b", 902)
    yield "self-transfers", "A transfer to oneself still needs balance and allowance", w

    w = World(order, supply=(901, 902))
    w.fails("a", w.x, "transfer", 0, 1)
    w.fails("a", w.x, "approve", 0, 1)
    w.fails("b", w.x, "transferFrom", 0, "b", 0)
    w.fails("a", w.x, "transferFrom", "a", 0, 0)
    w.ok("a", w.x, "transfer", "b", 901)
    w.fails("a", w.x, "transfer", "b", 1)
    yield "zero-address", "The zero address neither receives, spends nor pays", w

    w = World(order, (640, 480))
    word = "%064x"
    w.raw("a", w.x, "0xa9059cbb" + word % (2**160 + 0xb) + word % 1)  # transfer to a dirty address
    w.raw("a", w.x, "0xa9059cbb" + word % 0xb + "00" * 31)  # one byte short
    w.raw("a", w.x, "0xdeadbeef")
    w.raw("a", w.x, "0xa9059c")
    w.raw("a", "P", "0x")
    w.raw("a", "P", "0xdeadbeef" + word % 1)
    w.raw("a", w.y, "0x095ea7b3" + word % 0xb + word % 1, "1")  # approve with 1 wei
    yield "malformed-calls", "Dirty, short, unknown and paid calls fail with no data", w

    for seed in (290017, 290018, 290019):
        rng = random.Random(seed)
        w = World(order, (rng.randrange(1, 10**6), rng.randrange(1, 10**6)))
        for t in "XY":
            w.give("b", t, 10**6)
            w.ok("c", t, "approve", "P", 500)
        for _ in range(14):
            who, small = rng.choice("abc"), rng.choice((1, 10**3, 10**6))
            r, total = w.c["P"].r, max(w.c["P"].total, 1)
            d = rng.randrange(small)
            op = rng.choice(["swapXForY", "swapYForX", "addLiquidity", "removeLiquidity", "transfer"])
            if op.startswith("swap"):
                i = op == "swapYForX"
                w.do(who, "P", op, d, (quote(r[i], r[1 - i], d) if d and all(r) else 0) + (rng.randrange(4) == 0))
            elif op == "addLiquidity":
                cost = [-(-d * v // total) for v in r]
                w.do(who, "P", op, d, cost[0], max(cost[1] - (rng.randrange(4) == 0), 0))
            elif op == "removeLiquidity":
                paid = [d * v // total for v in r]
                w.do(who, "P", op, d, paid[0] + (rng.randrange(4) == 0), paid[1])
            else:
                w.do(who, rng.choice("XY"), op, rng.choice(["a", "b", "c", "P"]), d)
        yield f"random-{seed}", f"A random history from seed {seed}", w


def rollbacks(order):
    """Histories in which an inner transfer succeeds and a later step fails."""
    w = World(order)
    w.ok("a", w.x, "approve", "P", 5000)
    w.ok("a", w.y, "approve", "P", 5999)
    w.fails("a", "P", "seed", 5000, 6000)
    w.ok("a", w.y, "approve", "P", 6000)
    w.ok("a", "P", "seed", 5000, 6000)
    yield "seed-second-pull-fails", "The first token is pulled and the second allowance is one short", w

    w = World(order, (3001, 9001))
    w.ok("a", w.x, "transfer", "b", 700)
    w.ok("a", w.y, "transfer", "b", 2098)
    w.ok("b", w.x, "approve", "P", 700)
    w.ok("b", w.y, "approve", "P", 9000)
    w.fails("b", "P", "addLiquidity", 700, 700, 9000)
    w.ok("b", "P", "addLiquidity", 699, 700, 9000)
    yield "join-second-pull-fails", "The second balance is short after the first pull", w

    for mood, name in ((1, "reverts"), (2, "returns-nothing"), (3, "returns-two-words"), (5, "burns-its-gas"),
                       (6, "returns-false")):
        w = World(order, (2718, 31415), moody=1)
        w.ok("a", w.y, "setMood", mood)
        w.fails("a", "P", "swapXForY", 161, at_least(w, 161))
        w.fails("a", "P", "removeLiquidity", 1000, 0, 0)
        w.ok("a", w.y, "setMood", 0)
        w.ok("a", "P", "removeLiquidity", 1000, 0, 0)
        w.ok("a", "P", "swapXForY", 161, at_least(w, 161))
        yield f"payout-{name}", "The input is pulled, or the first share paid, before the payout fails", w

    w = World(order, (2718, 31415), moody=1)
    w.ok("a", w.y, "fund", "P", 100)
    w.ok("a", w.y, "setMood", 4)
    w.ok("a", "P", "swapXForY", 161, 0)
    w.ok("a", w.y, "setMood", 4)
    w.fails("a", "P", "swapXForY", 161, 0)
    yield "reentrant-payout", "The payout swaps back into the pool, then a second time without the funds", w

    w = World(order, (45678, 12321), router=True)
    w.ok("a", w.x, "approve", "R", 10**6)
    out = quote(45678, 12321, 2222)
    w.fails("a", "R", "swapThenCheck", 2222, out + 1)
    w.ok("a", "R", "swapThenCheck", 2222, out)
    yield "router-check-fails-last", "A router reverts after the pool's whole swap and its own payout", w

    w = World(order, (45678, 12321), router=True)
    w.ok("a", w.x, "approve", "R", 10**6)
    out = quote(45678 + 500, 12321 - quote(45678, 12321, 500), 900)
    w.fails("a", "R", "swapTwice", 500, 900, out + 1)
    w.ok("a", "R", "swapTwice", 500, 900, out)
    yield "router-second-swap-fails", "The second swap's minimum undoes the first swap", w

    w = World(order, (2718, 31415), moody=1, router=True)
    w.ok("a", w.x, "approve", "R", 10**6)
    w.ok("a", w.y, "setMood", 1)
    w.ok("a", "R", "trySwap", 161, 0)
    w.ok("a", w.y, "setMood", 0)
    w.ok("a", "R", "trySwap", 162, 0)
    assert w.steps[-3]["expect"]["logs"][-1]["args"][0] is False
    yield "caught-failure", "The outer call succeeds and only the pool's part is undone", w


def at_least(w, d):
    return quote(*w.c["P"].r, d)


def cases():
    for order in ("xy", "yx"):
        for capability, source in (("exchange", scenarios), ("rollback", rollbacks)):
            for name, title, w in source(order):
                yield {
                    "id": f"exchange/{name}-{order}",
                    "title": f"{title} (the pool holds {w.x}, then {w.y})",
                    "capability": f"review.{capability}",
                    "class": "runtime-failure" if w.failures else "valid",
                    "derivation": "exchange.py: the constant product with a 0.3% fee, the ERC-20 rules and integers.",
                    "components": w.components,
                    "steps": w.steps,
                }
