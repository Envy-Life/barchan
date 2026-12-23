// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    address owner;

    constructor(address initial) {
        require(initial != address(0));
        owner = initial;
    }

    function current() external view returns (address) {
        return owner;
    }
}
