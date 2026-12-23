// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint256 x) external pure returns (uint256) {
        return x;
    }

    function f(uint256 y) external pure returns (uint256) {
        return y;
    }
}
