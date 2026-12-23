// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

struct S {
    int32 x;
    bool y;
}

contract A {
    uint256 a;
    uint128 transient b;
    uint256 constant c = 10;
    uint256 immutable d = 12;
}

contract B {
    uint8[] e;
    mapping(uint256 => S) f;
    uint16 g;
    uint16 h;
    bytes16 transient i;
    S s;
    int8 k;
}

contract C is A, B layout at 42 {
    bytes21 l;
    uint8[10] m;
    bytes5[8] n;
    bytes5 o;

    function fill() external {
        a = 0xA1;
        b = 1;
        e.push(7);
        f[5] = S(-2, true);
        g = 1;
        h = 2;
        s = S(3, true);
        k = -1;
        l = hex"ababababababababababababababababababababab";
        m[0] = 1;
        m[9] = 10;
        n[5] = 0x00000000c5;
        n[6] = 0x00000000c6;
        n[7] = 0x00000000c7;
        o = 0x00000000d0;
    }
}
