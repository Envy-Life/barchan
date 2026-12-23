// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Base {
    uint256 public x;

    constructor(uint256 value) {
        x = value;
    }
}

contract C is Base {}
