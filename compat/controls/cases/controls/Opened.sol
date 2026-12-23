// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Opened {
    event Open(uint256 fee);

    uint256 fee;

    constructor(uint256 x) {
        fee = x;
        emit Open(x);
    }
}

// Rejects every fee.
contract NeverOpened {
    constructor(uint256) {
        revert();
    }
}
