// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f() external pure returns (uint8, uint32, uint8, int8, uint256) {
        uint8 a = 12;
        uint32 b = 1234;
        return (a, b, 0xff, -128, 2 ** 256 - 1);
    }
}
