// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

pragma abicoder v1;

contract C {
    struct S {
        uint256 x;
    }

    function f(S memory s) public pure returns (uint256) {
        return s.x;
    }
}
