//! Fixed programs. Every expected value is worked out by hand from `docs/language.md`.

/// `mark(n)` appends the digit `n` to `log`, so `log` spells the order of evaluation.
pub const ORDER: &str = r#"
struct P { a: uint256, b: uint256 }
contract Order {
    storage log: uint256;
    storage grid: uint256 => uint256 => uint256;
    storage small: uint8;
    event Pair(x: uint256, y: uint256 indexed, z: uint256);

    fn mark(n: uint256) internal -> uint256 { log = log * 10 + n; return n; }
    fn yes(n: uint256) internal -> bool { mark(n); return true; }
    fn no(n: uint256) internal -> bool { mark(n); return false; }
    fn fail() internal pure -> uint256 { require(1 == uint256(2)); return 0; }
    fn three(a: uint256, b: uint256, c: uint256) internal pure -> uint256 { return a * 100 + b * 10 + c; }
    fn pair(p: P, n: uint256) internal pure -> uint256 { return p.a * 100 + p.b * 10 + n; }
    fn two(a: uint256) internal -> (uint256, uint256) { return (mark(a), mark(a + 1)); }

    fn binary() external -> (uint256, uint256) { let x = mark(1) + mark(2) * mark(3); return (x, log); }
    fn left_group() external -> (uint256, uint256) { let x = mark(9) - mark(2) - mark(3); return (x, log); }
    fn arguments() external -> (uint256, uint256) { let x = three(mark(1), mark(2), mark(3)); return (x, log); }
    fn fields() external -> (uint256, uint256, uint256) {
        let p = P { b: mark(1), a: mark(2) };
        return (p.a, p.b, log);
    }
    fn elements() external -> (uint256, uint256) { let a = [mark(1), mark(2), mark(3)]; return (a[2], log); }
    fn aggregate_argument() external -> (uint256, uint256) {
        let x = pair(P { b: mark(1), a: mark(2) }, mark(3));
        return (x, log);
    }
    fn once() external -> (uint256, uint256) { let a = [mark(4); 3]; return (a[0] + a[1] + a[2], log); }
    fn assign_index() external -> uint256 {
        let mut a = [uint256(0), 0, 0];
        a[mark(1)] = mark(2);
        return log * 10 + a[1];
    }
    fn assign_keys() external -> (uint256, uint256) { grid[mark(1)][mark(2)] = mark(3); return (log, grid[1][2]); }
    fn compound_keys() external -> (uint256, uint256) {
        grid[1][2] = 5;
        grid[mark(1)][mark(2)] += mark(3);
        return (log, grid[1][2]);
    }
    fn compound_loads_last() external -> uint256 { log += mark(1); return log; }
    fn read_before_call() external -> uint256 { log = 7; return log + mark(1); }
    fn read_after_call() external -> uint256 { log = 7; return mark(1) + log; }
    fn argument_read_before_call() external -> uint256 { log = 7; return three(log, mark(1), log); }
    fn tuple_targets() external -> (uint256, uint256, uint256) {
        let mut a = [uint256(0); 6];
        (a[mark(3)], grid[mark(4)][mark(5)]) = (mark(1), mark(2));
        return (log, a[3], grid[4][5]);
    }
    fn stores_left_to_right() external pure -> (uint256, uint256, uint256) {
        let mut a = [uint256(10), 20, 30];
        let mut i: uint256 = 0;
        (i, a[i]) = (2, 99);
        return (i, a[0], a[2]);
    }
    fn tuple_results() external -> (uint256, uint256, uint256) {
        let (x, y) = two(3);
        return (x, y, log);
    }
    fn and_or() external -> uint256 {
        let a = no(1) && yes(2);
        let b = yes(3) || no(4);
        let c = yes(5) && no(6) || yes(7);
        require(!a && b && c);
        return log;
    }
    fn conditional(c: bool) external -> (uint256, uint256) {
        let x = yes(1) == c ? mark(2) : mark(3);
        return (x, log);
    }
    fn events() external { emit Pair(mark(1), mark(2), mark(3)); emit Pair(log, grid[0][0], mark(4)); }

    // The first failure decides the revert data.
    fn zero_then_index(b: uint256, i: uint256) external pure -> uint256 {
        let a = [uint256(1), 2];
        return 6 / b + a[i];
    }
    fn index_then_zero(b: uint256, i: uint256) external pure -> uint256 {
        let a = [uint256(1), 2];
        return a[i] + 6 / b;
    }
    fn overflow_then_reject(x: uint8) external pure -> uint256 { return uint256(x + 1) + fail(); }
    fn reject_then_overflow(x: uint8) external pure -> uint256 { return fail() + uint256(x + 1); }
    fn value_before_index(b: uint256, i: uint256) external pure -> uint256 {
        let mut a = [uint256(1), 2];
        a[i] = 6 / b;
        return a[0];
    }
    fn nested_index(i: uint256, b: uint256) external pure -> uint256 {
        let a: [[uint256; 2]; 2] = [[1, 2], [3, 4]];
        return a[i][6 / b];
    }
    fn dirty_then_zero(b: uint8) external view -> uint8 { return small / b; }
    fn dirty_then_overflow(x: uint8) external view -> uint8 { return small + (x + 1); }
    fn overflow_then_dirty(x: uint8) external view -> uint8 { return (x + 1) + small; }
    fn dirty_compound(b: uint8) external { small /= b; }
}
"#;

/// Structs and arrays are values.
pub const VALUES: &str = r#"
struct Inner { x: uint8, ys: [uint256; 2] }
struct Outer { flag: bool, inner: Inner, tail: int8 }
enum Color { Red, Green, Blue }
contract Values {
    storage color: Color;
    event Color3(c: Color indexed, d: Color);

    fn copies() external pure -> (uint256, uint256) {
        let a = [uint256(1), 2];
        let mut b = a;
        b[0] = 9;
        return (a[0], b[0]);
    }
    fn swap() external pure -> (uint256, uint256, uint256, uint256) {
        let mut a = [uint256(1), 2];
        let mut b = [uint256(3), 4];
        (a, b) = (b, a);
        return (a[0], a[1], b[0], b[1]);
    }
    fn swap_words(x: uint256, y: uint256) external pure -> (uint256, uint256) {
        let mut a = x;
        let mut b = y;
        (a, b) = (b, a);
        return (a, b);
    }
    fn element_copy() external pure -> (uint256, uint256, uint256) {
        let mut a: [[uint256; 2]; 2] = [[1, 2], [3, 4]];
        a[0] = a[1];
        a[1][0] = 7;
        return (a[0][0], a[0][1], a[1][0]);
    }
    fn swap_elements(i: uint256, j: uint256) external pure -> uint256 {
        let mut a: [[uint256; 2]; 3] = [[1, 2], [3, 4], [5, 6]];
        (a[i], a[j]) = (a[j], a[i]);
        return digits(a);
    }
    fn digits(a: [[uint256; 2]; 3]) internal pure -> uint256 {
        let mut n: uint256 = 0;
        for row in a { for x in row { n = n * 10 + x; } }
        return n;
    }
    fn reversed(a: [uint256; 3]) internal pure -> [uint256; 3] { return [a[2], a[1], a[0]]; }
    fn self_call() external pure -> uint256 {
        let mut a = [uint256(1), 2, 3];
        a = reversed(a);
        a = [a[1], a[2], a[0]];
        return a[0] * 100 + a[1] * 10 + a[2];
    }
    fn clobber(mut a: [uint256; 3]) internal pure -> uint256 { a[0] = 9; a[1] += 5; return a[0] + a[1]; }
    fn mutable_parameter() external pure -> (uint256, uint256, uint256) {
        let a = [uint256(1), 2, 3];
        let r = clobber(a);
        return (r, a[0], a[1]);
    }
    fn iterate_copy() external pure -> (uint256, uint256) {
        let mut a = [uint256(1), 2, 3];
        let mut n: uint256 = 0;
        for x in a { a[2] = 8; a[1] = 7; n = n * 10 + x; }
        return (n, a[1]);
    }
    fn iterate_rows() external pure -> uint256 {
        let mut a: [[uint256; 2]; 2] = [[1, 2], [3, 4]];
        let mut n: uint256 = 0;
        for row in a { a[1][1] = 9; a[0][1] = 8; n = n * 100 + row[0] * 10 + row[1]; }
        return n;
    }
    fn make(x: uint8) internal pure -> Outer {
        return Outer { tail: -5, flag: true, inner: Inner { ys: [uint256(x) + 1, uint256(x) + 2], x: x } };
    }
    fn nested(x: uint8, i: uint8) external pure -> (bool, uint8, uint256, int8, uint256) {
        let mut o = make(x);
        let saved = o.inner;
        o.inner.ys[i] *= 10;
        o.inner.x = 0;
        return (o.flag, saved.x, o.inner.ys[i], o.tail, saved.ys[i] + make(x).inner.ys[1]);
    }
    fn choose(c: bool) external pure -> (uint256, uint256) {
        let a = [uint256(1), 2];
        let mut b = c ? a : [uint256(3), 4];
        b[0] += 10;
        return (b[0], a[0]);
    }
    fn split(a: [uint256; 2]) internal pure -> ([uint256; 2], uint256, [uint256; 2]) {
        return ([a[1], a[0]], a[0] + a[1], a);
    }
    fn mixed_tuple() external pure -> (uint256, uint256, uint256) {
        let mut a = [uint256(4), 5];
        let mut s: uint256 = 0;
        let (b, _, c) = split(a);
        (a, s, _) = split(b);
        return (a[0] * 10 + a[1], s, b[0] * 10 + c[0]);
    }
    fn repeated(i: uint256, j: uint256) external pure -> uint256 {
        let mut a = [[uint256(3); 5]; 7];
        a[i][j] = 100;
        let mut n: uint256 = 0;
        for row in a { for x in row { n += x; } }
        return n;
    }
    fn zeroed() external pure -> uint256 {
        let mut n: uint256 = 0;
        for i in uint8(0)..3 {
            let mut a = [uint256(0); 4];
            n += a[0] + a[3];
            a[0] = 5;
            a[i] += 7;
        }
        return n;
    }
    fn to_color(x: uint256) external pure -> Color { return Color(x); }
    fn store_color(c: Color) external -> Color { color = c; emit Color3(c, color); return color; }
    fn load_color() external view -> Color { return color; }
    fn index_small(i: uint8) external pure -> uint256 { let a = [uint256(5), 6, 7]; return a[i]; }
    fn asserts(x: bool) external pure { assert(x); }
    fn requires(x: bool) external pure { require(x); }
    fn reverts() external pure { revert(); }
}
"#;

/// Lowering hashes a mapping entry once when one assignment reads and writes it. Nothing else may change.
pub const SHARING: &str = r#"
contract Sharing {
    storage m: uint256 => uint256;
    storage pair: address => uint256 => uint256;
    storage small: uint256 => uint8;

    fn take(k: uint256, x: uint256) external -> uint256 { m[k] = x; m[k] = m[k] - 1; return m[k]; }
    fn swap(j: uint256, k: uint256) external -> (uint256, uint256) {
        m[j] = 3;
        m[k] = 4;
        (m[j], m[k]) = (m[k], m[j]);
        return (m[j], m[k]);
    }
    fn moving_key(k: uint256) external -> (uint256, uint256, uint256) {
        let mut i = k;
        m[k] = 5;
        (i, m[i]) = (k + 1, m[i] + 1);
        return (i, m[k], m[k + 1]);
    }
    fn bump(k: uint256) internal -> uint256 { m[k] += 10; return 1; }
    fn read_then_call(k: uint256) external -> uint256 { m[k] = 2; m[k] = m[k] + bump(k); return m[k]; }
    fn call_then_read(k: uint256) external -> uint256 { m[k] = 2; m[k] = bump(k) + m[k]; return m[k]; }
    fn nested(k: uint256) external -> uint256 {
        pair[caller][k] = 6;
        pair[caller][k] = k == 0 ? 1 : pair[caller][k] * 2;
        return pair[caller][k];
    }
    fn mark(k: uint256) external -> uint8 { small[k] = small[k] | 1; return small[k]; }
WIDE}
"#;

/// Loops, recursion and frames.
pub const FLOW: &str = r#"
struct Row { at: uint256, xs: [uint256; 8] }
contract Flow {
    fn range8(a: uint8, b: uint8) external pure -> (uint256, uint256) {
        let mut n: uint256 = 0;
        let mut last: uint256 = 0;
        for i in a..b { n += 1; last = i; }
        return (n, last);
    }
    fn near_max() external pure -> uint256 {
        let mut n: uint256 = 0;
        for i in uint256.max - 3..uint256.max { n += uint256.max - i; }
        return n;
    }
    fn skips(limit: uint256) external pure -> uint256 {
        let mut n: uint256 = 0;
        for i in 0..limit {
            if i % 2 == 0 { continue; }
            if i > 7 { break; }
            n = n * 10 + i;
        }
        return n;
    }
    fn skips_array() external pure -> uint256 {
        let mut n: uint256 = 0;
        for x in [uint256(1), 2, 3, 4, 5] {
            if x == 2 { continue; }
            if x == 5 { break; }
            n = n * 10 + x;
        }
        return n;
    }
    fn bounds_once() external pure -> uint256 {
        let mut b: uint256 = 3;
        let mut n: uint256 = 0;
        for i in 0..b { b = 10; n += i + 1; }
        return n;
    }
    fn collatz(x: uint256) external pure -> uint256 {
        let mut v = x;
        let mut n: uint256 = 0;
        while v != 1 && n < 1000 { n += 1; if v % 2 == 0 { v /= 2; continue; } v = 3 * v + 1; }
        return n;
    }
    fn returns_early(x: uint256) external pure -> uint256 {
        for i in uint256(0)..10 {
            let a = [i, i * 2];
            if a[1] == x { return a[0]; }
        }
        while true { return 99; }
        return 98;
    }
    fn even(n: uint256) internal pure -> bool { return n == 0 ? true : odd(n - 1); }
    fn odd(n: uint256) internal pure -> bool { return n == 0 ? false : even(n - 1); }
    fn parity(n: uint256) external pure -> bool { return even(n); }
    fn walk(row: Row, depth: uint256) internal pure -> Row {
        let mut mine = row;
        mine.xs[depth] += depth;
        mine.at += 1;
        if depth == 7 { return mine; }
        let next = walk(mine, depth + 1);
        // The callee had its own frame, so this one is intact.
        require(mine.xs[depth] == row.xs[depth] + depth);
        mine.xs[depth] = next.xs[depth] * 2;
        return Row { at: next.at + mine.at, xs: mine.xs };
    }
    fn recurse(x: uint256) external pure -> (uint256, uint256, uint256) {
        let r = walk(Row { at: 0, xs: [x; 8] }, 0);
        return (r.at, r.xs[0], r.xs[1]);
    }
    fn fib(n: uint256) internal pure -> uint256 { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
    fn fibonacci(n: uint256) external pure -> uint256 { return fib(n); }

    fn build(i: uint256) internal pure -> Row { return Row { at: i, xs: [i; 8] }; }
    fn churn(n: uint256) external -> uint256 {
        let mut total: uint256 = 0;
        for i in 0..n {
            let row = build(i);
            let mut other = [row, build(i + 1)];
            (other[0], other[1]) = (other[1], other[0]);
            total += other[0].at + other[1].xs[7] + build(1).xs[3];
        }
        return total;
    }
    fn count(n: uint256) external -> uint256 {
        let mut total: uint256 = 0;
        for i in 0..n { total += i; }
        return total;
    }
    fn wrapping_count(n: uint256) external -> uint256 {
        let mut total: uint256 = 0;
        for i in 0..n { total = total +% i; }
        return total;
    }
    fn sum_array(n: uint256) external -> uint256 {
        let a = [uint256(1), 2, 3, 4, 5, 6, 7, 8];
        let mut total: uint256 = 0;
        for i in 0..n { total += a[i % 8]; }
        return total;
    }
}
"#;

/// Construction, storage and events.
pub const STATE: &str = r#"
struct Limits { low: int16, high: int16 }
contract State layout whole {
    storage owner: address;
    storage total: uint256;
    storage limit: int16;
    storage ok: bool;
    storage tag: bytes3;
    storage balances: address => uint256;
    storage nested: bytes2 => bool => int8 => uint64;
    event Built(owner: address indexed, tag: bytes3 indexed, low: int16, ok: bool);
    event Many(a: uint8, b: uint256, c: uint256 indexed, d: bool, e: address);
    event Bare();

    constructor(first: address, start: uint256, low: int16, t: bytes3, flag: bool) {
        require(start != 13);
        let limits = Limits { high: 5, low: low };
        owner = first;
        total = start;
        limit = limits.low + limits.high;
        tag = t;
        ok = flag;
        balances[first] = start;
        emit Built(first, t, limits.low, flag);
    }
    fn state() external view -> (address, uint256, int16, bool, bytes3, uint256) {
        return (owner, total, limit, ok, tag, balances[owner]);
    }
    fn put(a: bytes2, b: bool, c: int8, v: uint64) external { nested[a][b][c] = v; }
    fn get(a: bytes2, b: bool, c: int8) external view -> uint64 { return nested[a][b][c]; }
    fn add(who: address, v: uint256) external { balances[who] += v; }
    fn balance(who: address) external view -> uint256 { return balances[who]; }
    fn many(a: uint8, b: uint256) external { emit Many(a, b, b + 1, a == 1, this); emit Bare(); }
    fn me() external view -> (address, address) { return (caller, this); }
    fn undone() external { total = 0; emit Bare(); revert(); }
}
"#;
