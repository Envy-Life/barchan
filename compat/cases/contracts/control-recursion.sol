// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function fib(uint256 n) public pure returns (uint256) {
        if (n < 2) {
            return n;
        }
        return fib(n - 1) + fib(n - 2);
    }
}
