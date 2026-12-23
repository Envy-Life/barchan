// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function swap(uint256 x, uint256 y) external pure returns (uint256, uint256) {
        (x, y) = (y, x);
        return (x, y);
    }
}
