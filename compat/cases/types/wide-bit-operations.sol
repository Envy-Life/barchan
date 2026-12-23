// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function bits(uint256 x, uint256 y) external pure returns (uint256, uint256, uint256, uint256) {
        return (x & y, x | y, x ^ y, ~x);
    }
}
