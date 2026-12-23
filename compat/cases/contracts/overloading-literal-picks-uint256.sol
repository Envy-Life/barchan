// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint8 x) public pure returns (uint8) {
        return x;
    }

    function f(uint256 x) public pure returns (uint256) {
        return x + 1;
    }

    function g() external pure returns (uint256) {
        return f(256);
    }
}
