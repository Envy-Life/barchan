// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint128 low;
    uint64 mid;

    function fill() external {
        low = 5;
        mid = 6;
    }

    function read() external view returns (uint128, uint64) {
        return (low, mid);
    }
}
