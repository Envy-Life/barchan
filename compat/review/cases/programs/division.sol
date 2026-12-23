// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    function quot(int16 a, int16 b) external pure returns (int16) { return a / b; }
    function rest(int16 a, int16 b) external pure returns (int16) { return a % b; }
    function wrap_quot(int16 a, int16 b) external pure returns (int16) { unchecked { return a / b; } }
    function quot256(int256 a, int256 b) external pure returns (int256) { return a / b; }
    function udiv(uint96 a, uint96 b) external pure returns (uint96, uint96) { return (a / b, a % b); }
}
