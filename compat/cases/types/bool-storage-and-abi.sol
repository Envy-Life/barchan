// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    mapping(address => bool) flags;

    function set(bool value) external {
        flags[msg.sender] = value;
    }

    function get(address who) external view returns (bool) {
        return flags[who];
    }
}
