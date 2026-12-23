// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

abstract contract A {
    function f() public pure virtual returns (uint256) {
        return 1;
    }
}

abstract contract B {
    function f() public pure virtual returns (uint256) {
        return 2;
    }
}

contract C is A, B {
    function f() public pure override(A) returns (uint256) {
        return 3;
    }
}
