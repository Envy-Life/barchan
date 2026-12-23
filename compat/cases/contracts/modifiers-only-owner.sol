// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    address owner;
    uint256 value;

    modifier onlyOwner() {
        require(msg.sender == owner);
        _;
    }

    constructor() {
        owner = msg.sender;
    }

    function set(uint256 v) external onlyOwner {
        value = v;
    }
}
