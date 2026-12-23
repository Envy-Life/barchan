// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f() external pure returns (uint8, uint32, uint8, int8, uint256, uint256, int256) {
        uint8 a = 12;
        uint32 b = 1234;
        return (
            a,
            b,
            0xff,
            -128,
            115792089237316195423570985008687907853269984665640564039457584007913129639935,
            0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
            -57896044618658097711785492504343953926634992332820282019728792003956564819968
        );
    }
}
