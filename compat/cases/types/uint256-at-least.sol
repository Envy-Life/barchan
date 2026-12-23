// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function atLeast(uint256 a, uint256 b) external pure returns (bool) {
        return a >= b;
    }
}
