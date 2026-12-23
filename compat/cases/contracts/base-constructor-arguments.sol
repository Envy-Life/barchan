// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Base {
    uint256 public x;

    constructor(uint256 value) {
        x = value;
    }
}

contract Fixed is Base(7) {}

contract Squared is Base {
    constructor(uint256 y) Base(y * y) {}
}
