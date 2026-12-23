// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function units(uint256 n) external pure returns (uint256, uint256, uint256, uint256, uint256, uint256) {
        return (1 seconds, 1 minutes, 1 hours, 1 days, 1 weeks, n * 1 days);
    }
}
