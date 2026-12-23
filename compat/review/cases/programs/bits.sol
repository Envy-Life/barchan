// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

library Bits {
    uint256 internal constant M = 0xff;
    function count(uint256 x) internal pure returns (uint8 n) { while (x != 0) { x &= x - 1; n++; } }
    function log2(uint256 x) internal pure returns (uint256 r) {
        require(x > 0);
        for (uint8 s = 128; s != 0; s >>= 1) if (x >> s != 0) { x >>= s; r += s; }
    }
    function reverse(uint32 x) internal pure returns (uint32 out) {
        for (uint8 i = 0; i < 32; i++) out |= (x >> i & 1) << (31 - i);
    }
}

contract C {
    function count(uint256 x) external pure returns (uint8) { return Bits.count(x); }
    function log2(uint256 x) external pure returns (uint256) { return Bits.log2(x); }
    function reverse(uint32 x) external pure returns (uint32) { return Bits.reverse(x); }
    function mask(uint256 x) external pure returns (uint256, uint256, uint256) { return (x & Bits.M, x | Bits.M ^ 1, ~x & 0xf0f0); }
}
