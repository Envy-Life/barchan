// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint256[] values) external pure returns (uint256) {
        return values.length;
    }
}
