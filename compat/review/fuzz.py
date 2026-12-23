"""Random paired programs: one tree is written as Barchan and as Solidity, and evaluated in Python integers.

`python3 fuzz.py DIR FIRST COUNT` writes a suite of COUNT programs from seed FIRST; generate.py keeps a few of them.
Operands are evaluated left to right. Solidity leaves that order open, so a step where two operands could fail with
different panic codes is dropped, as is a function whose operands write state.
"""
import json
import pathlib
import random
import sys

from programs import INDEX, Panic, bounds, div, fit, rem, wrap


class Unclear(Exception):
    """Two operands fail with different panic codes, so the result depends on the order."""


def both(x, y, e):
    got = []
    for n in (x, y):
        try:
            got.append(n.ev(e))
        except Panic as p:
            got.append(p)
    failed = [p for p in got if isinstance(p, Panic)]
    if len({p.args[0] for p in failed}) > 1:
        raise Unclear
    if failed:
        raise failed[0]
    return got


class Node:
    def __init__(self, t, prec, b, s, ev):
        self.t, self.prec, self.b, self.s, self.ev = t, prec, b, s, ev


def paren(n, least):
    return (f"({n.b})", f"({n.s})") if n.prec < least else (n.b, n.s)


PREC = {"*": 11, "/": 11, "%": 11, "+": 10, "-": 10, "<<": 9, ">>": 9, "&": 8, "^": 7, "|": 6,
        "<": 5, "<=": 5, ">": 5, ">=": 5, "==": 4, "!=": 4, "&&": 3, "||": 2}
WRAPS = {"+": "add", "-": "sub", "*": "mul", "/": "div"}


def signed(t):
    return t.startswith("int")


def size(t):
    return 8 * int(t[5:]) if t.startswith("bytes") else int(t.lstrip("uint"))


def arith(op, t, a, b, wrapping=False):
    v = {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b, "/": lambda: div(a, b), "%": lambda: rem(a, b),
         "&": lambda: a & b, "|": lambda: a | b, "^": lambda: a ^ b}[op]()
    return wrap(t, v) if wrapping else v if t.startswith("bytes") else fit(t, v)


def shift(op, t, a, n):
    if op == ">>":
        return a >> min(n, 300)
    v = a << n if n < size(t) else 0
    return v % 2 ** size(t) if t.startswith("bytes") else wrap(t, v)


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.helpers = {}

    def int_type(self):
        return self.r.choice(["uint", "int"]) + str(8 * self.r.choice([1, 1, 2, 3, 5, 8, 13, 16, 17, 31, 32, 32]))

    def value(self, t):
        r = self.r
        if t == "bool":
            return r.random() < 0.5
        if t.startswith("bytes"):
            return r.choice([0, 2 ** size(t) - 1, r.randrange(2 ** size(t)), r.randrange(2 ** size(t))])
        lo, hi = bounds(t)
        return r.choice([lo, hi, 0, 1, hi - 1, min(hi, 7), max(lo, -1), r.randint(lo, hi), r.randint(lo, hi),
                         r.randint(max(lo, -300), min(hi, 300)), r.randint(max(lo, -300), min(hi, 300))])

    def literal(self, t, v):
        if t == "bool":
            return str(v).lower()
        if t.startswith("bytes"):
            return f"{t}(uint{size(t)}({v}))" if t == "bytes20" else f"{t}(0x{v:0{size(t) // 4}x})"
        return f"{t}({v})"

    def lit(self, t):
        v = self.value(t)
        x = self.literal(t, v)
        return Node(t, 13, x, x, lambda e: v)

    def leaf(self, t, scope):
        fits = [n for n, u in scope.items() if u == t]
        if fits and self.r.random() < 0.8:
            n = self.r.choice(fits)
            return Node(t, 14, n, n, lambda e: e[n])
        return self.lit(t)

    def narrower(self, t):
        if t.startswith("bytes"):
            return f"bytes{self.r.randint(1, int(t[5:]))}"
        base = t.rstrip("0123456789")
        return base + str(8 * self.r.randint(1, size(t) // 8))

    def binary(self, op, t, x, y, ev):
        p = PREC[op]
        (xb, xs), (yb, ys) = paren(x, p), paren(y, p + 1)
        return Node(t, p, f"{xb} {op} {yb}", f"{xs} {op} {ys}", ev)

    def expr(self, t, scope, depth):
        r = self.r
        if depth <= 0 or r.random() < 0.1:
            return self.leaf(t, scope)
        sub = lambda u: self.expr(u, scope, depth - 1)
        if r.random() < 0.1:
            c, x, y = sub("bool"), sub(t), sub(t)
            return Node(t, 0, f"{paren(c, 1)[0]} ? {paren(x, 1)[0]} : {paren(y, 1)[0]}",
                        f"{paren(c, 1)[1]} ? {paren(x, 1)[1]} : {paren(y, 1)[1]}",
                        lambda e: x.ev(e) if c.ev(e) else y.ev(e))
        if t == "bool":
            k = r.choice(["cmp", "cmp", "cmp", "logic", "not"])
            if k == "not":
                x = sub(t)
                b, s = paren(x, 12)
                return Node(t, 12, "!" + b, "!" + s, lambda e: not x.ev(e))
            if k == "logic":
                op, x, y = r.choice(["&&", "||"]), sub(t), sub(t)
                return self.binary(op, t, x, y, (lambda e: x.ev(e) and y.ev(e)) if op == "&&" else
                                   (lambda e: x.ev(e) or y.ev(e)))
            u = r.choice([self.int_type(), self.int_type(), f"bytes{r.randint(1, 32)}"])
            v = self.narrower(u)
            x, y = sub(u), sub(v)
            if r.random() < 0.5:
                x, y = y, x
            op = r.choice(["<", "<=", ">", ">=", "==", "!="])

            def compare(e):
                a, b = both(x, y, e)
                if u.startswith("bytes"):
                    a, b = a << 256 - size(x.t), b << 256 - size(y.t)
                return {"<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b, "==": a == b, "!=": a != b}[op]
            return self.binary(op, t, x, y, compare)
        k = r.choice(["arith", "arith", "arith", "wrap", "bits", "shift", "unary", "cast", "cast"])
        by = t.startswith("bytes")
        if by and k in ("arith", "wrap", "unary"):
            k = r.choice(["bits", "shift", "not", "cast"])
        if k == "unary":
            k = r.choice(["neg", "wneg", "not"]) if signed(t) else "not"
        if k in ("neg", "wneg", "not"):
            x = sub(t)
            b, s = paren(x, 13)
            if k == "neg":
                return Node(t, 12, "-" + b, "-" + s, lambda e: fit(t, -x.ev(e)))
            if k == "wneg":
                h = f"neg_{t}"
                self.helpers[h] = f"function {h}({t} a) pure returns ({t}) {{ unchecked {{ return -a; }} }}"
                return Node(t, 12, "-%" + b, f"{h}({x.s})", lambda e: wrap(t, -x.ev(e)))
            return Node(t, 12, "~" + b, "~" + s, lambda e: ~x.ev(e) % 2 ** size(t) if not signed(t) else ~x.ev(e))
        if k == "shift":
            x, op = sub(t), r.choice(["<<", ">>"])
            y = sub("uint8") if r.random() < 0.7 else sub(r.choice(["uint16", "uint256"]))
            return self.binary(op, t, x, y, lambda e: shift(op, t, *both(x, y, e)))
        if k == "cast":
            if by:
                if r.random() < 0.3:
                    x = sub(f"uint{size(t)}")
                    return Node(t, 14, f"{t}({x.b})", f"{t}({x.s})", lambda e: x.ev(e))
                u = f"bytes{r.randint(1, 32)}"
                x = sub(u)
                d = size(t) - size(u)
                return Node(t, 14, f"{t}({x.b})", f"{t}({x.s})", lambda e: x.ev(e) << d if d >= 0 else x.ev(e) >> -d)
            flip = r.random()
            if flip < 0.4:
                u = t[1:] if t[0] == "u" else "u" + t
            elif flip < 0.55 and not signed(t):
                u = f"bytes{size(t) // 8}"
            else:
                u = t.rstrip("0123456789") + str(8 * r.randint(1, 32))
            x = sub(u)
            return Node(t, 14, f"{t}({x.b})", f"{t}({x.s})", lambda e: wrap(t, x.ev(e)))
        x, y = sub(t), sub(self.narrower(t) if r.random() < 0.4 else t)
        if r.random() < 0.3:
            x, y = y, x
        if k == "wrap":
            op = r.choice("+-*/")
            h = f"{WRAPS[op]}_{t}"
            self.helpers[h] = f"function {h}({t} a, {t} b) pure returns ({t}) {{ unchecked {{ return a {op} b; }} }}"
            p = PREC[op]
            return Node(t, p, f"{paren(x, p)[0]} {op}% {paren(y, p + 1)[0]}", f"{h}({x.s}, {y.s})",
                        lambda e: arith(op, t, *both(x, y, e), True))
        op = r.choice("&|^" if k == "bits" else "+-*/%")

        def run(e):
            a, b = both(x, y, e)
            if by:
                a, b = a << size(t) - size(x.t), b << size(t) - size(y.t)
            return arith(op, t, a, b)
        return self.binary(op, t, x, y, run)

    def body(self, scope, indent, depth, loops=0):
        """Statements over mutable locals. Each is (Barchan lines, Solidity lines, run)."""
        out = []
        for _ in range(self.r.randint(1, 4)):
            out.append(self.statement(scope, indent, depth, loops))

        def run(e):
            for _, _, f in out:
                flow = f(e)
                if flow:
                    return flow
        return [x for b, _, _ in out for x in b], [x for _, s, _ in out for x in s], run

    def statement(self, scope, pad, depth, loops):
        r = self.r
        own = [n for n in scope if n[0] == "v"]
        k = r.choice(["set", "set", "compound", "array", "if", "for", "leave"]) if depth else r.choice(["set", "compound", "array"])
        if k == "leave" and loops:
            c = self.expr("bool", scope, 2)
            word = r.choice(["break", "continue"])
            return ([f"{pad}if {c.b} {{ {word}; }}"], [f"{pad}if ({c.s}) {word};"], lambda e: word if c.ev(e) else None)
        if k == "if":
            c = self.expr("bool", scope, 2)
            tb, ts, tr = self.body(scope, pad + "    ", depth - 1, loops)
            fb, fs, fr = self.body(scope, pad + "    ", depth - 1, loops)
            return ([f"{pad}if {c.b} {{", *tb, f"{pad}}} else {{", *fb, pad + "}"],
                    [f"{pad}if ({c.s}) {{", *ts, f"{pad}}} else {{", *fs, pad + "}"], lambda e: tr(e) if c.ev(e) else fr(e))
        if k == "for":
            i, n = f"i{len(pad)}_{r.randrange(10**6)}", r.randint(0, 5)
            b, s, f = self.body({**scope, i: "uint256"}, pad + "    ", depth - 1, 1)

            def run(e):
                for v in range(n):
                    e[i] = v
                    if f(e) == "break":
                        break
            return ([f"{pad}for {i} in 0..{n} {{", *b, pad + "}"],
                    [f"{pad}for (uint256 {i} = 0; {i} < {n}; {i}++) {{", *s, pad + "}"], run)
        if k == "array":
            at = self.leaf("uint8", scope)
            if at.prec == 13:  # Barchan refuses a constant index past the end
                at = self.lit("uint8")
                at = Node("uint8", 14, f"uint8(p0 == p0 ? {at.b} : 0)", f"uint8(p0 == p0 ? {at.s} : 0)", at.ev)
            bound = r.choice([3, 3, 3, 4])
            idx = self.binary("%", "uint8", at, Node("uint8", 13, str(bound), str(bound), None), None)
            v, op = self.expr("uint64", scope, 2), r.choice(["", "+", "^"])

            def run(e):
                x, j = both(v, at, e)
                j %= bound
                if j > 2:
                    raise Panic(INDEX)
                e["arr"][j] = arith(op, "uint64", e["arr"][j], x) if op else x
            return [f"{pad}arr[{idx.b}] {op}= {v.b};"], [f"{pad}arr[{idx.s}] {op}= {v.s};"], run
        n = r.choice(own)
        t = scope[n]
        x = self.expr(t, scope, 3)
        if k == "compound" and t != "bool":
            op = r.choice("&|^" if t.startswith("bytes") else "+-*/%&|^")

            def run(e):
                v = x.ev(e)
                e[n] = arith(op, t, e[n], v)
            return [f"{pad}{n} {op}= {x.b};"], [f"{pad}{n} {op}= {x.s};"], run
        return [f"{pad}{n} = {x.b};"], [f"{pad}{n} = {x.s};"], lambda e: e.__setitem__(n, x.ev(e))


def show(t, v):
    return v if t == "bool" else f"0x{v:0{size(t) // 4}x}" if t.startswith("bytes") else str(v)


def program(seed, functions=6, inputs=5):
    g = Gen(seed)
    barchan, solidity, steps = [], [], [{"deploy": "C", "from": "a"}]
    for f in range(functions):
        params = {f"p{i}": g.r.choice([g.int_type(), g.int_type(), "uint8", f"bytes{g.r.randint(1, 32)}", "bool"])
                  for i in range(3)}
        if f % 2 == 0:
            t = g.r.choice([g.int_type(), g.int_type(), "bool", f"bytes{g.r.randint(1, 32)}"])
            x = g.expr(t, params, 4)
            outs, bb, sb, run = [t], [f"        return {x.b};"], [f"        return {x.s};"], lambda e: [x.ev(e)]
        else:
            outs = [g.int_type(), g.r.choice([g.int_type(), "bytes7", "bool"])]
            start = [g.lit(t) for t in outs]
            scope = {**params, "v0": outs[0], "v1": outs[1]}
            b, s, go = g.body(scope, "        ", 2)
            bb = [f"        let mut v{i}: {t} = {n.b};" for i, (t, n) in enumerate(zip(outs, start))]
            sb = [f"        {t} v{i} = {n.s};" for i, (t, n) in enumerate(zip(outs, start))]
            bb += ["        let mut arr: [uint64; 3] = [1, 2, 3];", *b, "        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);"]
            sb += ["        uint64[3] memory arr = [uint64(1), 2, 3];", *s, "        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);"]

            def run(e, start=start, go=go):
                e = {**e, "v0": start[0].ev(e), "v1": start[1].ev(e), "arr": [1, 2, 3]}
                go(e)
                a = e["arr"]
                return [e["v0"], e["v1"], a[0] ^ a[1] ^ a[2]]
            outs = [*outs, "uint64"]
        bp = ", ".join(f"{n}: {t}" for n, t in params.items())
        sp = ", ".join(f"{t} {n}" for n, t in params.items())
        many = ", ".join(outs)
        barchan += [f"    fn f{f}({bp}) external pure -> {'(' + many + ')' if len(outs) > 1 else many} {{", *bb, "    }"]
        solidity += [f"    function f{f}({sp}) external pure returns ({many}) {{", *sb, "    }"]
        for _ in range(inputs):
            args = {n: g.value(t) for n, t in params.items()}
            try:
                expect = {"status": "success", "returns": {"types": f"({','.join(outs)})",
                          "values": [show(t, v) for t, v in zip(outs, run(dict(args)))]}}
            except Panic as p:
                expect = {"status": "revert", "panic": p.args[0]}
            except Unclear:
                continue
            steps.append({"view": "C", "from": "a", "signature": f"f{f}({','.join(params.values())})",
                          "args": [show(params[n], v) for n, v in args.items()], "expect": expect})
    head = ["// SPDX-License-Identifier: Apache-2.0", "pragma solidity 0.8.30;", "", *g.helpers.values(), ""]
    return ("\n".join(["contract C {", *barchan, "}", ""]), "\n".join([*head, "contract C {", *solidity, "}", ""]), steps)


def case(seed, area="fuzz"):
    b, s, steps = program(seed)
    name = f"fuzz-{seed}"
    return name, b, s, {
        "id": f"{area}/{name}", "title": f"Random program {seed}", "capability": "review.programs",
        "class": "runtime-failure" if any(x.get("expect", {}).get("status") == "revert" for x in steps) else "valid",
        "derivation": f"fuzz.py, seed {seed}: the same tree evaluated in Python integers, left to right.",
        "components": {"C": {"reference": {"source": f"{name}.sol", "contract": "C"}, "barchan": {"program": f"{name}.barchan"}}},
        "steps": steps}


if __name__ == "__main__":
    out, first, count = pathlib.Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    (out / "cases/fuzz").mkdir(parents=True)
    (out / "inventory").mkdir()
    for seed in range(first, first + count):
        name, b, s, c = case(seed)
        (out / f"cases/fuzz/{name}.barchan").write_text(b)
        (out / f"cases/fuzz/{name}.sol").write_text(s)
        (out / f"cases/fuzz/{name}.json").write_text(json.dumps({"schema": "barchan.compat-case/1", "mandatory": True, **c}))
    (out / "inventory/fuzz.json").write_text(json.dumps({
        "schema": "barchan.compat-inventory/1", "area": "fuzz",
        "sections": [{"docs": "docs/rfcs/0029-compat.md", "capabilities": ["review.programs"]}],
        "capabilities": [{"id": "review.programs", "title": "Random programs", "owner": "COMPAT3"}]}))
