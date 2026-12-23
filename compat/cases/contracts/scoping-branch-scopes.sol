// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint256 n) external pure returns (uint256) {
        uint256 total = 100;
        if (n > 5) {
            uint256 same = n * 2;
            total += same;
        } else {
            uint256 same = n + 1;
            total = same;
        }
        for (uint256 i = 0; i < 3; i++) {
            uint256 same = i * 10;
            total += same;
        }
        return total;
    }
}
