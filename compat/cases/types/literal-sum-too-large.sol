// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f() external pure returns (uint8) {
        uint8 x = 255 + 1;
        return x;
    }
}
