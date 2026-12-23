// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint8 a, int8 b) external pure returns (bool) {
        return a < b;
    }
}
