// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    struct Entry {
        uint256 value;
        mapping(uint256 => uint256) inner;
    }

    uint256[] list;
    Entry entry;
    uint256 data = 6;

    function element() external returns (uint256[] memory) {
        list = [1, 2, 3];
        delete list[1];
        return list;
    }

    function array() external returns (uint256) {
        list = [1, 2, 3];
        delete list;
        return list.length;
    }

    function structure() external returns (uint256, uint256) {
        entry.value = 8;
        entry.inner[1] = 9;
        delete entry;
        return (entry.value, entry.inner[1]);
    }

    function local() external view returns (uint256, uint256) {
        uint256 x = data;
        delete x;
        return (x, data);
    }
}
