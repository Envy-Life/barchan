// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 value;

    function get() external pure returns (uint256) {
        return value;
    }
}
