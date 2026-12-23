// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function div(uint256 a, uint64 d) external pure returns (uint256) {
        return a / d;
    }
}
