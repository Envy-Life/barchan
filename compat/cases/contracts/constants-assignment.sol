// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 constant FEE = 997;

    function set() external {
        FEE = 1;
    }
}
