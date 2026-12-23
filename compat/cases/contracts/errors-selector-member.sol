// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    error InsufficientBalance(uint256 available, uint256 required);

    function id() external pure returns (bytes4) {
        return InsufficientBalance.selector;
    }
}
