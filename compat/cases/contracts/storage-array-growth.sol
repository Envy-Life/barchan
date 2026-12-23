// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    struct Item {
        uint8 kind;
        uint256[] parts;
    }

    uint16[] public small;
    string[] public names;
    Item[] items;

    function grow(uint16 first, uint256 count) external {
        for (uint256 i = 0; i < count; i++) {
            small.push(first + uint16(i));
        }
    }

    function shrink(uint256 count) external {
        for (uint256 i = 0; i < count; i++) {
            small.pop();
        }
    }

    function assign(uint16[] calldata a) external {
        small = a;
    }

    function clear() external {
        delete small;
    }

    function pushName(string calldata s) external {
        names.push(s);
    }

    function popName() external {
        names.pop();
    }

    function pushItem(uint8 kind, uint256[] calldata parts) external {
        items.push(Item(kind, parts));
    }

    function popItem() external {
        items.pop();
    }

    function lengths() external view returns (uint256, uint256, uint256) {
        return (small.length, names.length, items.length);
    }
}
