// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    mapping(address => uint256) one;
    mapping(address => mapping(address => uint256)) two;

    function fill(address other) external {
        one[msg.sender] = 5;
        two[msg.sender][other] = 6;
    }
}
