// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint8 a) external pure returns (uint8) {
        return -a;
    }
}
