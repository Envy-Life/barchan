// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function integers(int256 y, uint32 a) external pure returns (uint256, uint16, uint64) {
        return (uint256(y), uint16(a), uint64(a));
    }

    function fixedBytes(bytes2 a) external pure returns (bytes1, bytes4, uint32, uint32, uint8, uint8) {
        return (bytes1(a), bytes4(a), uint16(a), uint32(bytes4(a)), uint8(uint16(a)), uint8(bytes1(a)));
    }

    function dynamicBytes(bytes calldata s) external pure returns (bytes16, bytes3) {
        return (bytes16(s), bytes3(s));
    }
}
