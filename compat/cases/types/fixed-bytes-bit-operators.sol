// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function shift(bytes4 x, uint256 n) external pure returns (bytes4, bytes4) {
        return (x << n, x >> n);
    }

    function shiftWord(bytes32 x, uint256 n) external pure returns (bytes32, bytes32) {
        return (x << n, x >> n);
    }

    function logic(bytes4 x, bytes4 y) external pure returns (bytes4, bytes4, bytes4, bytes4) {
        return (x & y, x | y, x ^ y, ~x);
    }

    function less(bytes2 x, bytes2 y) external pure returns (bool) {
        return x < y;
    }

    function compare(bytes32 x, bytes32 y) external pure returns (bool, bool, bool, bool) {
        return (x < y, x <= y, x == y, x > y);
    }

    function widen(bytes2 x) external pure returns (bytes4) {
        return x;
    }
}
