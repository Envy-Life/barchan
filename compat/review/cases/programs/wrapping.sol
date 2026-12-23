// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    function all56(int56 a, int56 b) external pure returns (int56, int56, int56, int56) {
        unchecked { return (a + b, a - b, a * b, -a); }
    }
    function hash(uint32 seed, uint8 n) external pure returns (uint32) {
        uint32 h = seed;
        for (uint256 i = 0; i < n; i++) { unchecked { h = (h ^ uint32(i)) * 16777619; h += h << 5; } }
        return h;
    }
    function mixed(uint128 a, uint128 b) external pure returns (uint128) {
        uint128 p;
        unchecked { p = a * b; }
        return p + 1;
    }
}
