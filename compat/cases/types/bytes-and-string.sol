// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function size(string calldata s) external pure returns (uint256) {
        return bytes(s).length;
    }

    function patch(string memory s, uint256 i) external pure returns (string memory) {
        bytes(s)[i] = "x";
        return s;
    }

    function same(string calldata a, string calldata b) external pure returns (bool) {
        return keccak256(bytes(a)) == keccak256(bytes(b));
    }
}
