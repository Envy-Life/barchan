// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    struct S {
        uint16 a;
        uint16 b;
        uint256 c;
    }

    uint256 x;
    mapping(uint256 => mapping(uint256 => S)) data;
    mapping(string => uint256) named;

    function fill() external {
        data[4][9] = S(1, 2, 3);
        named["key"] = 4;
    }
}
