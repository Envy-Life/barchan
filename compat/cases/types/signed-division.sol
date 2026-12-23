// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function div(int256 a, int256 b) external pure returns (int256) {
        return a / b;
    }

    function divUnchecked(int256 a, int256 b) external pure returns (int256) {
        unchecked {
            return a / b;
        }
    }
}
