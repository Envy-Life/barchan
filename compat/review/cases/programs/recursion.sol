// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    function ack(uint256 m, uint256 n) public pure returns (uint256) {
        if (m == 0) return n + 1;
        if (n == 0) return ack(m - 1, 1);
        return ack(m - 1, ack(m, n - 1));
    }
    function even(uint256 n) public pure returns (bool) { return n == 0 ? true : odd(n - 1); }
    function odd(uint256 n) public pure returns (bool) { return n == 0 ? false : even(n - 1); }
    function power(uint256 base, uint256 exp) public pure returns (uint256) {
        if (exp == 0) return 1;
        uint256 half = power(base, exp / 2);
        return exp % 2 == 0 ? half * half : half * half * base;
    }
}
