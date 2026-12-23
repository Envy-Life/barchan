// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f() external pure returns (bytes2, bytes2, bytes4, bytes4, bytes2, bytes2) {
        bytes2 d = 0x1234;
        bytes2 e = 0x0012;
        bytes4 g = 0;
        bytes4 h = 0x0;
        bytes2 i = hex"12";
        bytes2 j = "x";
        return (d, e, g, h, i, j);
    }
}
