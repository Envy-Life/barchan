// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function small(uint8 x, uint256 y) external pure returns (uint256) {
        return x + y;
    }
}
