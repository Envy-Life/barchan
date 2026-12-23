// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint16 a) external pure returns (bytes4) {
        return bytes4(a);
    }
}
