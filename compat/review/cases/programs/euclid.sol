// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

library Num {
    function gcd(uint128 a, uint128 b) internal pure returns (uint128) {
        while (b != 0) (a, b) = (b, a % b);
        return a;
    }
    function root(uint256 n) internal pure returns (uint256) {
        if (n < 2) return n;
        uint256 x = n / 2 + 1;
        uint256 y = (x + n / x) / 2;
        while (y < x) { x = y; y = (x + n / x) / 2; }
        return x;
    }
}

contract C {
    function gcd(uint128 a, uint128 b) external pure returns (uint128) { return Num.gcd(a, b); }
    function root(uint256 n) external pure returns (uint256) { return Num.root(n); }
    function collatz(uint64 n) external pure returns (uint32, uint64) {
        uint32 steps;
        uint64 top = n;
        while (n != 1) {
            n = n % 2 == 0 ? n / 2 : 3 * n + 1;
            if (n > top) top = n;
            steps++;
        }
        return (steps, top);
    }
}
