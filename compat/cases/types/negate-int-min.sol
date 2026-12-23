// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function negate(int256 x) external pure returns (int256) {
        return -x;
    }

    function negateUnchecked(int256 x) external pure returns (int256) {
        unchecked {
            return -x;
        }
    }
}
