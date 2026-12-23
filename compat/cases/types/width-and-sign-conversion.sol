// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint8 a) external pure returns (int16) {
        return int16(a);
    }
}
