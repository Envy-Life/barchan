// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract A {
    uint256 a;

    constructor(uint256 x) {
        a = x;
    }
}

contract B {
    uint256 b;

    constructor(uint256 x) {
        b = x;
    }
}

contract C is A, B {
    event At(uint256 place);

    constructor() A(note(1)) B(note(2)) {}

    function note(uint256 place) internal returns (uint256) {
        emit At(place);
        return place * 10;
    }
}
