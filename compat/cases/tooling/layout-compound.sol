// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Compound {
    enum Mode {
        Off,
        On
    }

    struct Record {
        uint128 low;
        uint128 high;
        uint256[2] pair;
        bytes text;
    }

    uint8 lead;
    Record record;
    uint16[20] small;
    Mode mode;
    mapping(uint256 => mapping(bytes32 => Record)) records;
    uint256[] list;
    string name;
}
