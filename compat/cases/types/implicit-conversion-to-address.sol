// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint256 x) external pure returns (address) {
        address a = x;
        return a;
    }
}
