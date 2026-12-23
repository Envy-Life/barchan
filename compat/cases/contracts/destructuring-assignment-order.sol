// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function last(uint256 a, uint256 b) external pure returns (uint256) {
        uint256 x;
        (x, x) = (a, b);
        return x;
    }
}
