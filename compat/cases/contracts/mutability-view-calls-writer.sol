// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 value;

    function store(uint256 v) internal {
        value = v;
    }

    function set(uint256 v) external view {
        store(v);
    }
}
