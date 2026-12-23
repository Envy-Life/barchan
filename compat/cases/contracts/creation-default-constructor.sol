// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 value;

    function set(uint256 v) external {
        value = v;
    }

    function get() external view returns (uint256) {
        return value;
    }
}
