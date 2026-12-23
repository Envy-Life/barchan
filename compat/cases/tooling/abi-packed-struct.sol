// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Packer {
    struct Pair {
        uint8 a;
        uint8 b;
    }

    function pack(Pair memory p) external pure returns (bytes memory) {
        return abi.encodePacked(p);
    }
}
