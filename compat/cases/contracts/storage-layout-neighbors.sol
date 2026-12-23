// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    enum Mode {
        Off,
        On,
        Auto
    }

    struct Pair {
        uint64 x;
        int64 y;
        uint128 z;
    }

    uint8 public a = 0xa1;
    int16 public b = -2;
    bool public c = true;
    bytes3 public d = 0x010203;
    address public e = 0x1111111111111111111111111111111111111111;
    Mode public f = Mode.Auto;
    mapping(address => Pair) public pairs;
    uint24[10] public many;

    function setA(uint8 v) external { a = v; }
    function setB(int16 v) external { b = v; }
    function setC(bool v) external { c = v; }
    function setD(bytes3 v) external { d = v; }
    function setE(address v) external { e = v; }
    function setF(Mode v) external { f = v; }
    function setPair(address k, Pair calldata v) external { pairs[k] = v; }
    function setY(address k, int64 v) external { pairs[k].y = v; }
    function setMany(uint256 i, uint24 v) external { many[i] = v; }
}
