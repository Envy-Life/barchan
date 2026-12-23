// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

error InsufficientBalance(uint256 available, uint256 required);

contract C {
    mapping(address => uint256) balance;

    constructor() {
        balance[msg.sender] = 100;
    }

    function transfer(address to, uint256 amount) external {
        require(to != msg.sender);
        if (amount > balance[msg.sender]) {
            revert InsufficientBalance({available: balance[msg.sender], required: amount});
        }
        balance[msg.sender] -= amount;
        balance[to] += amount;
    }
}
