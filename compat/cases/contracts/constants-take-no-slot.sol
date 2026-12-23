// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 public constant FEE = 997;
    uint256 public stored;

    function store() external {
        stored = FEE;
    }
}
