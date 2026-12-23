// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f() external pure returns (bytes2) {
        bytes2 b = 0x12;
        return b;
    }
}
