// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    enum Kind { A, B }

    mapping(uint256 => uint256) byId;
    mapping(int64 => uint256) bySigned;
    mapping(bool => uint256) byFlag;
    mapping(bytes4 => uint256) byBytes;
    mapping(Kind => uint256) byKind;
    mapping(address => mapping(uint8 => uint256)) byPair;

    function store() external {
        byId[2 ** 200] = 1;
        bySigned[-3] = 2;
        byFlag[true] = 3;
        byBytes[0x12345678] = 4;
        byKind[Kind.B] = 5;
        byPair[msg.sender][7] = 6;
    }

    function get(uint256 id, int64 negative, bool flag, bytes4 word, Kind kind, uint8 inner)
        external
        view
        returns (uint256, uint256, uint256, uint256, uint256, uint256)
    {
        return (byId[id], bySigned[negative], byFlag[flag], byBytes[word], byKind[kind], byPair[msg.sender][inner]);
    }
}
