// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f() external pure returns (uint256, uint256) {
        return (10, 7);
    }
}
