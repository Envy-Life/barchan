// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    function signed(int72 a, uint16 n) external pure returns (int72, int72) { return (a << n, a >> n); }
    function unsigned(uint40 a, uint256 n) external pure returns (uint40, uint40) { return (a << n, a >> n); }
    function fixed_bytes(bytes5 a, uint8 n) external pure returns (bytes5, bytes5, bytes5) { return (a << n, a >> n, ~a); }
    function nth(bytes32 word, uint8 i) external pure returns (bytes1) { return word[i]; }
}
