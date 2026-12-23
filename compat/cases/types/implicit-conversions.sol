// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function add(uint8 y, uint16 z) external pure returns (uint32) {
        uint32 x = y + z;
        return x;
    }

    function widen(int128 y) external pure returns (int256) {
        return y;
    }
}
