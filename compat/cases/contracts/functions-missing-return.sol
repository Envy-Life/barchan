// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(bool c) external pure returns (uint256) {
        if (c) {
            return 7;
        }
    }
}
