// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract B {}

contract C {
    function f(B value) external pure returns (B) {
        return value;
    }

    function f(address value) external pure returns (address) {
        return value;
    }
}
