// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f() external pure returns (bytes memory) {
        return unicode"Hello 😃";
    }
}
