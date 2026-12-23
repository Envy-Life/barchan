// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

library L {
    struct Data {
        uint256 total;
    }

    event Added(address indexed by, uint256 total);

    function add(Data storage self, uint256 v) external returns (uint256) {
        self.total += v;
        emit Added(msg.sender, self.total);
        return self.total;
    }
}

contract C {
    L.Data data;

    function add(uint256 v) external returns (uint256) {
        return L.add(data, v);
    }
}
