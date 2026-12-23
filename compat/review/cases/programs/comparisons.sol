// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    function ints(int24 a, int24 b) external pure returns (bool, bool, bool, bool, bool) { return (a < b, a <= b, a > b, a >= b, a == b); }
    function mixed(int8 a, int200 b) external pure returns (bool, bool) { return (a < b, a != b); }
    function fixed_bytes(bytes2 a, bytes6 b) external pure returns (bool, bool, bool) { return (a < b, a == b, a > b); }
    function people(address a, address b) external pure returns (bool, address) { return (a < b, a > b ? a : b); }
}
