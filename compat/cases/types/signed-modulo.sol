// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function mod(int256 a, int256 b) external pure returns (int256) {
        return a % b;
    }
}
