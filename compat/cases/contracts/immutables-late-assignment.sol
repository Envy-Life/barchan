// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 immutable limit = 1;

    function set() external {
        limit = 2;
    }
}
