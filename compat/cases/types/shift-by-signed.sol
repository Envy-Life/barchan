// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint256 x, int256 y) external pure returns (uint256) {
        return x << y;
    }
}
