// SPDX-License-Identifier: MIT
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

library IterableMapping {
    function insert(Itmap storage self, uint256 key, uint256 value) internal {
        uint256 keyIndex = self.data[key].keyIndex;
        self.data[key].value = value;
        if (keyIndex > 0) return;
        self.keys.push(KeyFlag(key, false));
        self.data[key].keyIndex = self.keys.length;
        self.size++;
    }

    function remove(Itmap storage self, uint256 key) internal {
        uint256 keyIndex = self.data[key].keyIndex;
        if (keyIndex == 0) return;
        delete self.data[key];
        self.keys[keyIndex - 1].deleted = true;
        self.size--;
    }

    function sum(Itmap storage self) internal view returns (uint256 total) {
        for (uint256 i = 0; i < self.keys.length; i++) {
            if (!self.keys[i].deleted) total += self.data[self.keys[i].key].value;
        }
    }
}

contract C {
    using IterableMapping for Itmap;

    Itmap data;

    function insert(uint256 k, uint256 v) external returns (uint256) {
        data.insert(k, v);
        return data.size;
    }

    function remove(uint256 k) external returns (uint256) {
        data.remove(k);
        return data.size;
    }

    /// The key at a position, whether it was removed, and the value stored for that key.
    function entry(uint256 i) external view returns (uint256, bool, uint256) {
        KeyFlag storage k = data.keys[i];
        return (k.key, k.deleted, data.data[k.key].value);
    }

    function sizes() external view returns (uint256, uint256) {
        return (data.keys.length, data.size);
    }

    function sum() external view returns (uint256) {
        return data.sum();
    }
}
