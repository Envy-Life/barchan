// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 count;

    function touch(bool value) internal returns (bool) {
        count++;
        return value;
    }

    function or(bool left, bool right) external returns (bool, uint256) {
        bool result = left || touch(right);
        return (result, count);
    }

    function and(bool left, bool right) external returns (bool, uint256) {
        bool result = left && touch(right);
        return (result, count);
    }

    function notAndEquality(bool x, bool y) external pure returns (bool, bool, bool) {
        return (!x, x == y, x != y);
    }
}
