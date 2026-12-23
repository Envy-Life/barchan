// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    uint128 transient low;
    uint64 transient middle;
    bool transient high;
    uint256 public seen;

    function run() external returns (uint256, uint256, bool) {
        low = type(uint128).max;
        middle = type(uint64).max;
        high = true;
        middle = 9;
        low = 8;
        seen = middle;
        return (low, middle, high);
    }

    function clearMiddle() external returns (uint256, uint256, bool) {
        (low, middle, high) = (5, 6, true);
        delete middle;
        return (low, middle, high);
    }
}
