// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 value;

    function f(uint256 mode) external returns (uint256) {
        if (mode == 1) {
            uint256 inner = value;
            value = mode;
        }
        return inner;
    }
}
