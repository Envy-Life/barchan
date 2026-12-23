// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

library Set {
    struct Data {
        mapping(uint256 => bool) flags;
    }

    function insert(Data storage self, uint256 value) internal returns (bool) {
        if (self.flags[value]) {
            return false;
        }
        self.flags[value] = true;
        return true;
    }

    function remove(Data storage self, uint256 value) internal returns (bool) {
        if (!self.flags[value]) {
            return false;
        }
        self.flags[value] = false;
        return true;
    }
}

contract C {
    Set.Data known;

    function add(uint256 value) external returns (bool) {
        return Set.insert(known, value);
    }

    function drop(uint256 value) external returns (bool) {
        return Set.remove(known, value);
    }
}
