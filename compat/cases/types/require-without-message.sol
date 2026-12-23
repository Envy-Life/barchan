// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 last;

    function set(uint256 x) external {
        last = x;
        require(x != 0);
    }
}
