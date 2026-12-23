// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function hashes(bytes calldata data) external pure returns (bytes32, bytes32, bytes20) {
        return (keccak256(data), sha256(data), ripemd160(data));
    }
}
