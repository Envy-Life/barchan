// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

enum Kind { A, B, C }
struct P { int16 a; bytes3 b; }
struct D { uint64 id; string name; uint16[] tags; P p; }
struct Box { uint256[] xs; uint256[][2] inner; }

// Barchan's lists are values, so this side copies wherever that shows.
contract Values {
    uint256[] log;
    D[] held;
    uint256[] saved;
    Box saved_box;

    event Text(string indexed s, bytes indexed b, Kind indexed k, string plain);
    event Lists(uint8[] indexed xs, int16[2][] indexed ys, bytes3[2] indexed zs, D d);
    event Structs(D indexed d, P indexed p, string[] indexed names);
    event Nested(string[][2] indexed x, D[] indexed ds) anonymous;
    event Four(uint8[] indexed a, string indexed b, P indexed c, int16 indexed d, D[] e) anonymous;
    event Silent(uint256[] xs) anonymous;

    function texts(string memory s, bytes memory b, Kind k) external { emit Text(s, b, k, s); }
    function lists(uint8[] memory xs, int16[2][] memory ys, bytes3[2] memory zs, D memory d) external { emit Lists(xs, ys, zs, d); }
    function structs(D memory d, P memory p, string[] memory names) external { emit Structs(d, p, names); }
    function nested(string[][2] memory x, D[] memory ds) external { emit Nested(x, ds); }
    function four(uint8[] memory a, string memory b, P memory c, int16 d, D[] memory e) external { emit Four(a, b, c, d, e); }
    function silent(uint256[] memory xs) external { emit Silent(xs); }

    function byte_at(bytes memory b, uint256 i) external pure returns (bytes1) { return b[i]; }
    function slices(bytes calldata b, uint256 i, uint256 j) external pure returns (bytes memory) { return b[i:j]; }
    function tail(bytes calldata b, uint256 i) external pure returns (bytes memory) { return b[i:]; }
    function joined(bytes memory a, bytes3 b, bytes memory c) external pure returns (bytes memory) { return bytes.concat(a, b, c, a); }
    function text_joined(string memory a, string memory b) external pure returns (string memory) { return string.concat(a, "-", b, a); }
    function narrow(bytes memory b) external pure returns (bytes4, bytes32, bytes16, bytes1) { return (bytes4(b), bytes32(b), bytes16(b), bytes1(b)); }
    function new_list(uint256 n, int72 x) external pure returns (int72[] memory r) { r = new int72[](n); for (uint256 i = 0; i < n; i++) r[i] = x; }
    function new_points(uint256 n, P memory p) external pure returns (P[] memory r) { r = new P[](n); for (uint256 i = 0; i < n; i++) r[i] = p; }
    function new_lists(uint256 n) external pure returns (uint8[][] memory a) { a = new uint8[][](n); for (uint256 i = 0; i < n; i++) { a[i] = new uint8[](i); for (uint256 j = 0; j < i; j++) a[i][j] = uint8(i); } }
    function literal(uint8 a, string memory s) external pure returns (uint8[] memory x, string[] memory y, uint256) { x = new uint8[](3); (x[0], x[1], x[2]) = (a, 2, a); y = new string[](3); (y[0], y[1], y[2]) = (s, "two", s); return (x, y, 6); }
    function total(uint256[] memory xs) external pure returns (uint256 t) { unchecked { for (uint256 i = 0; i < xs.length; i++) t = t * 31 + xs[i]; } }
    function total_nested(P[][] memory xs) external pure returns (int256 t) { unchecked { for (uint256 i = 0; i < xs.length; i++) for (uint256 j = 0; j < xs[i].length; j++) t = t * 7 + xs[i][j].a; } }
    function skips(uint256[] memory xs) external pure returns (uint256 t) { unchecked { for (uint256 i = 0; i < xs.length; i++) { if (xs[i] == 3) continue; if (xs[i] == 5) break; t = t * 31 + xs[i]; } } }
    function iterates_a_copy(uint256[] memory xs) external pure returns (uint256[] memory a, uint256 t) { a = copy(xs); unchecked { for (uint256 i = 0; i < xs.length; i++) { a[a.length - 1] = 1000; t = t * 31 + xs[i]; } } }
    function at(uint8[3][] memory xs, uint256 i, uint256 j) external pure returns (uint8) { return xs[i][j]; }

    function copy(uint256[] memory xs) internal pure returns (uint256[] memory r) { return abi.decode(abi.encode(xs), (uint256[])); }
    function copy(uint256[][] memory xs) internal pure returns (uint256[][] memory r) { return abi.decode(abi.encode(xs), (uint256[][])); }
    function copy(Box memory xs) internal pure returns (Box memory r) { return abi.decode(abi.encode(xs), (Box)); }
    function change(uint256[] memory ys) internal pure returns (uint256[] memory) { uint256[] memory xs = copy(ys); xs[0] += 100; return xs; }
    function changed(Box memory b) internal pure returns (Box memory) { Box memory c = copy(b); c.xs[0] = 77; c.inner[1][0] = 78; return c; }
    function copies(uint256[] memory xs) external pure returns (uint256[] memory a, uint256[] memory b, uint256[] memory c, uint256[] memory d) { a = copy(xs); b = copy(a); a[0] = 9; c = change(a); d = copy(a); d[0] = 5; }
    function boxes(Box memory b) external pure returns (Box memory a, Box memory c, Box memory e) { a = copy(b); c = changed(a); a.xs[1] = 5; a.inner[0] = copy(a.xs); a.xs[0] = 6; e = copy(a); e.inner[0][0] = 11; }
    function rows(uint256[][] memory xs) external pure returns (uint256[][] memory a, uint256[][] memory b) { a = copy(xs); a[0] = copy(a[1]); a[0][0] = 42; uint256[] memory r = copy(a[1]); r[0] = 43; b = copy(a); a[1] = r; }
    function swapped(uint256[][] memory xs) external pure returns (uint256[][] memory a) { a = copy(xs); (a[0], a[1]) = (a[1], a[0]); a[0] = copy(a[0]); a[0][0] = 8; }
    function stored(D memory d) external returns (D memory, D memory m) { held.push(d); m = held[held.length - 1]; m.tags[0] = 99; m.name = "new"; held.push(m); return (held[held.length - 2], m); }
    function bound(uint256[] memory xs) external pure returns (uint256[] memory b, uint256 n, uint256[] memory c) { b = copy(xs); b[0] = 3; n = b.length; xs[1]; c = copy(b); c[0] = n; }
    function kept(uint256[] memory xs) external returns (uint256[] memory first, uint256[] memory) { uint256[] memory a = copy(xs); saved = a; first = saved; a[0] = 9; saved = a; a[1]; return (first, saved); }
    function kept_box(Box memory b) external returns (Box memory a, Box memory) { saved_box = b; a = copy(b); a.xs[0] = 9; a.inner[1][0] = 8; return (a, saved_box); }
    function picks(bool c, uint256[] memory xs, uint256[] memory ys) external pure returns (uint256[] memory r, uint256[] memory) { r = copy(c ? xs : ys); r[0] = 1; return (r, xs); }

    function note(uint256 x) internal returns (uint256) { log.push(x); return x; }
    // Each step on its own line, in the order that Barchan guarantees.
    function order(uint256[] memory a) external returns (uint256[] memory out, uint256) {
        uint256 v = note(7);
        v += log.length;
        uint256 i = note(1);
        a[i] = v;
        uint256[] memory r = new uint256[](3);
        r[0] = note(3);
        r[1] = log.length;
        r[2] = note(4);
        out = new uint256[](3);
        out[0] = r[note(0)];
        out[1] = r[note(1)];
        out[2] = a[note(1)];
        return (out, log.length);
    }
}
