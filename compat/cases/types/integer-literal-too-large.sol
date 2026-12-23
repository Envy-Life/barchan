// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f() external pure returns (uint64) {
        uint64 c = 18446744073709551616;
        return c;
    }
}
