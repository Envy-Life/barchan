// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    struct Data {
        uint256 a;
        bytes3 b;
        mapping(uint256 => uint256) map;
        uint256[3] c;
        uint256[] d;
        bytes e;
    }

    mapping(uint256 => mapping(bool => Data[])) public data;

    function fill() external {
        Data storage entry = data[4][true].push();
        entry.a = 11;
        entry.b = 0x010203;
        entry.c[0] = 99;
        entry.d.push(98);
        entry.e = hex"beef";
    }
}
