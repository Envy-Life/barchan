// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 first;
    uint256 second;

    function route(uint256 mode, uint256 v) external {
        if (mode == 1) {
            first = v;
        } else if (mode == 2) {
            second = v;
        } else {
            revert();
        }
    }
}
