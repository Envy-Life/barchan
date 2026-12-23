// SPDX-License-Identifier: Apache-2.0
// The itmap of iterable-mapping.sol, with the functions of its library in the contract.
pragma solidity 0.8.30;

struct IndexValue {
    uint256 keyIndex;
    uint256 value;
}

struct KeyFlag {
    uint256 key;
    bool deleted;
}

struct Itmap {
    mapping(uint256 => IndexValue) data;
    KeyFlag[] keys;
    uint256 size;
}

contract C {
    Itmap data;

    function insert(uint256 key, uint256 value) external returns (uint256) {
        uint256 keyIndex = data.data[key].keyIndex;
        data.data[key].value = value;
        if (keyIndex == 0) {
            data.keys.push(KeyFlag(key, false));
            data.data[key].keyIndex = data.keys.length;
            data.size++;
        }
        return data.size;
    }

    function remove(uint256 key) external returns (uint256) {
        uint256 keyIndex = data.data[key].keyIndex;
        if (keyIndex != 0) {
            delete data.data[key];
            data.keys[keyIndex - 1].deleted = true;
            data.size--;
        }
        return data.size;
    }

    function sum() external view returns (uint256 total) {
        for (uint256 i = 0; i < data.keys.length; i++) {
            if (!data.keys[i].deleted) total += data.data[data.keys[i].key].value;
        }
    }
}
