// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Packer {
    function example() external pure returns (bytes memory) {
        return abi.encodePacked(int16(-1), bytes1(0x42), uint16(0x03), string("Hello, world!"));
    }

    function array(uint8 a, uint8 b) external pure returns (bytes memory) {
        uint8[] memory list = new uint8[](2);
        (list[0], list[1]) = (a, b);
        return abi.encodePacked(list, uint8(3));
    }

    function pair(string calldata a, string calldata b) external pure returns (bytes memory) {
        return abi.encodePacked(a, b);
    }
}
