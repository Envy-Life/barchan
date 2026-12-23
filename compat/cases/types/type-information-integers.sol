// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function bounds() external pure returns (int8, int8, int256, int256, uint64, uint256) {
        return (type(int8).min, type(int8).max, type(int256).min, type(int256).max, type(uint64).max, type(uint256).max);
    }
}
