// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

library Lists {
    struct Entry {
        uint256 key;
    }

    function get(mapping(uint256 => uint256) storage map, uint256 key) external view returns (uint256) {
        return map[key];
    }

    function last(uint256[] storage list) external view returns (uint256) {
        return list[list.length - 1];
    }

    function key(Entry memory entry) external pure returns (uint256) {
        return entry.key;
    }
}
