// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    struct Pair {
        uint256 left;
        uint256 right;
    }

    function f(uint256[2] calldata) external pure returns (uint256) { return 1; }
    function f(Pair calldata) external pure returns (uint256) { return 2; }
    function f(uint256[] calldata) external pure returns (uint256) { return 3; }
    function f(bytes calldata) external pure returns (uint256) { return 4; }
    function f(string calldata) external pure returns (uint256) { return 5; }
    function f(uint256, uint256) external pure returns (uint256) { return 6; }
}
