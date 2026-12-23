// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function add8(uint8 a, uint8 b) external pure returns (uint8) {
        return a + b;
    }

    function sub64(uint64 a, uint64 b) external pure returns (uint64) {
        return a - b;
    }

    function add64(uint64 a, uint64 b) external pure returns (uint64) {
        return a + b;
    }

    function mul64(uint64 a, uint64 b) external pure returns (uint64) {
        return a * b;
    }

    function mul128(uint128 a, uint128 b) external pure returns (uint128) {
        return a * b;
    }

    function add248(uint248 a, uint248 b) external pure returns (uint248) {
        return a + b;
    }

    function iadd8(int8 a, int8 b) external pure returns (int8) {
        return a + b;
    }

    function isub8(int8 a, int8 b) external pure returns (int8) {
        return a - b;
    }

    function imul8(int8 a, int8 b) external pure returns (int8) {
        return a * b;
    }

    function idiv8(int8 a, int8 b) external pure returns (int8) {
        return a / b;
    }

    function imul128(int128 a, int128 b) external pure returns (int128) {
        return a * b;
    }

    function isub248(int248 a, int248 b) external pure returns (int248) {
        return a - b;
    }
}
