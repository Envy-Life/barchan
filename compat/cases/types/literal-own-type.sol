// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint8 x) external pure returns (uint256) {
        return x * 256;
    }
}
