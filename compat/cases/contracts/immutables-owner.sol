// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    address public immutable owner;
    uint256 count;

    constructor() {
        owner = msg.sender;
    }

    function set() external {
        count = 1;
    }

    function counted() external view returns (uint256) {
        return count;
    }
}
