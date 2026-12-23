// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint256 x) public pure returns (uint256) {
        return x;
    }

    function f(uint256 x, bool one) public pure returns (uint256) {
        return one ? x + 1 : x + 2;
    }
}
