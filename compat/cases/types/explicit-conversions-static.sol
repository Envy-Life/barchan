// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function integers(int256 y, uint32 a) external pure returns (uint256, uint16, uint64) {
        return (uint256(y), uint16(a), uint64(a));
    }

    function narrow(uint256 x) external pure returns (uint8, uint64, uint128, uint248) {
        return (uint8(x), uint64(x), uint128(x), uint248(x));
    }

    function narrowSigned(int256 x) external pure returns (int8, int64, int128) {
        return (int8(x), int64(x), int128(x));
    }

    function resign(uint8 x, int8 y) external pure returns (int8, uint8, int256) {
        return (int8(x), uint8(y), int256(int8(x)));
    }

    function fixedBytes(bytes2 a) external pure returns (bytes1, bytes4, uint32, uint32, uint8, uint8) {
        return (bytes1(a), bytes4(a), uint16(a), uint32(bytes4(a)), uint8(uint16(a)), uint8(bytes1(a)));
    }

    function words(bytes32 b) external pure returns (uint256, bytes16, bytes32) {
        return (uint256(b), bytes16(b), bytes32(uint256(b)));
    }
}
