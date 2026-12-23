// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract A {
    function f() public pure virtual returns (uint256) {
        return 1;
    }
}

contract B {
    function f() public pure virtual returns (uint256) {
        return 2;
    }
}

contract C is A, B {}
