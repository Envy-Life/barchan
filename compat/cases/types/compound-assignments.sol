// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function arithmetic(uint256 a) external pure returns (uint256 v, uint256 w, uint256 x, uint256 y, uint256 z) {
        a += 5;
        v = a;
        a -= 3;
        w = a;
        a *= 4;
        x = a;
        a /= 5;
        y = a;
        a %= 5;
        z = a;
    }

    function bits(uint256 a) external pure returns (uint256 v, uint256 w, uint256 x, uint256 y, uint256 z) {
        a |= 3;
        v = a;
        a &= 6;
        w = a;
        a ^= 5;
        x = a;
        a <<= 4;
        y = a;
        a >>= 2;
        z = a;
    }
}
