// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 total;

    function add(uint256 v) external returns (uint256) {
        total += v;
        return total;
    }
}
