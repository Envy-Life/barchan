// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    string text;

    function set(string calldata value) external {
        text = value;
    }
}
