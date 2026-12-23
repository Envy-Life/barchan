// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f() external pure returns (bytes2, bytes2, bytes4, bytes32) {
        bytes2 d = 0x1234;
        bytes2 e = 0x0012;
        bytes32 g = 0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20;
        return (d, e, bytes4(0), g);
    }
}
