// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function add8(uint8 a, uint8 b) external pure returns (uint8) {
        unchecked {
            return a + b;
        }
    }

    function sub64(uint64 a, uint64 b) external pure returns (uint64) {
        unchecked {
            return a - b;
        }
    }

    function mul128(uint128 a, uint128 b) external pure returns (uint128) {
        unchecked {
            return a * b;
        }
    }

    function iadd8(int8 a, int8 b) external pure returns (int8) {
        unchecked {
            return a + b;
        }
    }

    function isub8(int8 a, int8 b) external pure returns (int8) {
        unchecked {
            return a - b;
        }
    }

    function imul8(int8 a, int8 b) external pure returns (int8) {
        unchecked {
            return a * b;
        }
    }

    function idiv8(int8 a, int8 b) external pure returns (int8) {
        unchecked {
            return a / b;
        }
    }

    function neg8(int8 a) external pure returns (int8) {
        unchecked {
            return -a;
        }
    }

    function imul128(int128 a, int128 b) external pure returns (int128) {
        unchecked {
            return a * b;
        }
    }
}
