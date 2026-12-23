// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function mixed(uint8 x, uint32 z) external pure returns (uint32) {
        return x + z;
    }

    function narrow(uint8 x, uint8 y) external pure returns (uint16) {
        uint16 sum = x + y;
        return sum;
    }
}
