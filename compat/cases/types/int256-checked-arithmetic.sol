// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function add(int256 a, int256 b) external pure returns (int256) {
        return a + b;
    }

    function sub(int256 a, int256 b) external pure returns (int256) {
        return a - b;
    }

    function mul(int256 a, int256 b) external pure returns (int256) {
        return a * b;
    }
}
