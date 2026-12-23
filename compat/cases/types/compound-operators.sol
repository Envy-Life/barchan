// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function all(uint256 a) external pure returns (uint256[10] memory r) {
        r[0] = (a += 5);
        r[1] = (a -= 3);
        r[2] = (a *= 4);
        r[3] = (a /= 5);
        r[4] = (a %= 5);
        r[5] = (a |= 3);
        r[6] = (a &= 6);
        r[7] = (a ^= 5);
        r[8] = (a <<= 4);
        r[9] = (a >>= 2);
    }

    function steps(uint256 a) external pure returns (uint256 w, uint256 x, uint256 y, uint256 z) {
        w = a++;
        x = ++a;
        y = a--;
        z = --a;
    }
}
