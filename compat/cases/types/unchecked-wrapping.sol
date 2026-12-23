// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function wrap(uint256 a, uint256 b) external pure returns (uint256, uint256, uint256) {
        unchecked {
            return (a + b, a - b, a * b);
        }
    }
}
