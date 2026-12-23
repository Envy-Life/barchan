// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    struct Box {
        uint256 value;
        string name;
        uint16[] list;
        mapping(uint256 => uint256) kept;
        uint64[5] fixed_;
    }

    mapping(address => Box) boxes;

    function fill() external {
        Box storage b = boxes[msg.sender];
        b.value = 8;
        b.name = "0123456789abcdef0123456789abcdefXY";
        b.list.push(5);
        b.list.push(6);
        b.kept[1] = 9;
        b.fixed_[0] = 1;
        b.fixed_[4] = 4;
    }

    function wipe() external {
        delete boxes[msg.sender];
    }

    function read() external view returns (uint256, string memory, uint256, uint256, uint64[5] memory) {
        Box storage b = boxes[msg.sender];
        return (b.value, b.name, b.list.length, b.kept[1], b.fixed_);
    }
}
