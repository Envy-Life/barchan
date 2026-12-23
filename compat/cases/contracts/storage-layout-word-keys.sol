// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    mapping(uint256 => mapping(uint256 => uint256)) grid;
    mapping(bytes4 => uint256) tags;
    mapping(int8 => uint256) deltas;
    mapping(bool => uint256) sides;

    function fill(uint256 x, uint256 y, bytes4 tag, int8 delta, bool side) external {
        grid[x][y] = 11;
        tags[tag] = 12;
        deltas[delta] = 13;
        sides[side] = 14;
    }

    function read(uint256 x, uint256 y, bytes4 tag, int8 delta, bool side)
        external
        view
        returns (uint256, uint256, uint256, uint256)
    {
        return (grid[x][y], tags[tag], deltas[delta], sides[side]);
    }
}
