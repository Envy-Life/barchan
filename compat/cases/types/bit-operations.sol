// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function bits(uint8 a, uint8 b) external pure returns (uint8, uint8, uint8, uint8) {
        return (a & b, a | b, a ^ b, ~a);
    }

    function complement(int256 a) external pure returns (int256) {
        return ~a;
    }
}
