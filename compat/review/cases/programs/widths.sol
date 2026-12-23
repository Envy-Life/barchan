// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    function add24(uint24 a, uint24 b) external pure returns (uint24) { return a + b; }
    function sub136(uint136 a, uint136 b) external pure returns (uint136) { return a - b; }
    function mul40(int40 a, int40 b) external pure returns (int40) { return a * b; }
    function mul248(uint248 a, uint248 b) external pure returns (uint248) { return a * b; }
    function neg72(int72 a) external pure returns (int72) { return -a; }
    function mul256(int256 a, int256 b) external pure returns (int256) { return a * b; }
    function widen(uint16 a, uint64 b) external pure returns (uint64) { return a * b + a; }
}
