// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function values(uint256 a, uint256 b, uint256 c) external pure returns (uint256, uint256, uint256) {
        return (a + b * c, 1 << a + 1, c | a ^ 6 & b);
    }

    function left(uint256 a, uint256 b, uint256 c) external pure returns (uint256, uint256, uint256, uint256) {
        return (a - b - c, a / b * c, a % b * c, a << b >> c);
    }

    function minus(int256 a, int256 b) external pure returns (int256, int256) {
        return (-a - -b, -a * b);
    }

    function logic(bool t, bool f, uint256 a, uint256 b, uint256 c) external pure returns (bool, bool, bool, bool) {
        return (t || f && f, !t == f, a + 1 > b == t, a & b == c);
    }

    function choose(uint256 a, uint256 b) external pure returns (uint256) {
        return a < b ? b : a + 10;
    }
}
