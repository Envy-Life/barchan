// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 public received;

    constructor() payable {
        received = msg.value;
    }
}
