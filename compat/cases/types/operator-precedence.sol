// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function values(uint256 a, uint256 b, uint256 c) external pure returns (uint256, uint256, uint256) {
        return (a + b * c ** a, 1 << a + 1, c | a ^ 6 & b);
    }

    function minus(int256 b, uint256 a) external pure returns (int256) {
        return -b ** a;
    }

    function logic(bool t, bool f, uint256 a) external pure returns (bool, bool) {
        return (t || f && f, 1 + 1 == a);
    }
}
