// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function left8(uint8 x, uint256 y) external pure returns (uint8) {
        return x << y;
    }

    function right(int256 x, uint256 y) external pure returns (int256) {
        return x >> y;
    }

    function both(uint256 x, uint256 y) external pure returns (uint256, uint256) {
        return (x << y, x >> y);
    }
}
