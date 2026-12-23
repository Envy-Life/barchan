// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function compare(int256 a, int256 b) external pure returns (bool, bool, bool, bool, bool, bool) {
        return (a < b, a <= b, a == b, a != b, a >= b, a > b);
    }
}
