// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(string memory s) external pure {
        s[0];
    }
}
