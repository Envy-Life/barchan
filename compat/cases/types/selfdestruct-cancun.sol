// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 public marker = 1;

    constructor() payable {}

    function end(address payable to) external {
        selfdestruct(to);
        marker = 2;
    }
}

contract Closed {}
