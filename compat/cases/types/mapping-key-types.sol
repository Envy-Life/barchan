// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    enum Kind { A, B }

    mapping(uint256 id => uint256 value) public byId;
    mapping(string => uint256) byName;
    mapping(Kind => uint256) byKind;

    function store() external {
        byId[2 ** 200] = 1;
        byName["alice"] = 2;
        byKind[Kind.B] = 3;
    }

    function named(string calldata name) external view returns (uint256) {
        return byName[name];
    }

    function kind(Kind k) external view returns (uint256) {
        return byKind[k];
    }
}
