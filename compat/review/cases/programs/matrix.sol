// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

struct Cell { int64 v; uint8 n; }
struct Grid { Cell[3][2] cells; int256 sum; }

contract C {
    function fill(int64 seed) internal pure returns (Grid memory g) {
        for (uint256 r = 0; r < 2; r++) for (uint256 c = 0; c < 3; c++) {
            g.cells[r][c] = Cell({n: uint8(r * 3 + c), v: seed * (int64(uint64(c)) - 1)});
            g.sum += g.cells[r][c].v;
        }
    }
    function pick(int64 seed, uint256 r, uint256 c) external pure returns (int64, uint8, int256) {
        Grid memory g = fill(seed);
        return (g.cells[r][c].v, g.cells[r][c].n, g.sum);
    }
    function sorted(uint32 a, uint32 b, uint32 c, uint32 d) external pure returns (uint32, uint32, uint32, uint32) {
        uint32[4] memory x = [a, b, c, d];
        for (uint256 i = 1; i < x.length; i++) {
            uint256 j = i;
            while (j > 0 && x[j - 1] > x[j]) { (x[j - 1], x[j]) = (x[j], x[j - 1]); j--; }
        }
        return (x[0], x[1], x[2], x[3]);
    }
}
