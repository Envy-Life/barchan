// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function joinBytes(bytes calldata a, bytes2 b) external pure returns (bytes memory) {
        return bytes.concat(a, b, hex"ff");
    }

    function joinString(string calldata a, string calldata b) external pure returns (string memory) {
        return string.concat(a, "", b);
    }

    function empty() external pure returns (uint256, uint256) {
        return (bytes.concat().length, bytes(string.concat()).length);
    }
}
