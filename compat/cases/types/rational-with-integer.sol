// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint128 a) external pure returns (uint128) {
        uint128 b = 2.5 + a + 0.5;
        return b;
    }
}
