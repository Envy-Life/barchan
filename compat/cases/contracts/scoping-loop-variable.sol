// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint256 n) external pure returns (uint256) {
        uint256 sum = 0;
        for (uint256 i = 0; i < n; i++) {
            sum += i;
        }
        return i;
    }
}
