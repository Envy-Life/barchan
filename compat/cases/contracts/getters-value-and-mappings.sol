// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 public total;
    mapping(address => uint256) public last;
    mapping(address => mapping(address => uint256)) public allowed;

    function grant(address to, uint256 amount) external {
        total = amount;
        last[msg.sender] = amount;
        allowed[msg.sender][to] = amount;
    }
}
