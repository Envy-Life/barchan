// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Base {
    function f() public pure virtual returns (uint256) {
        return 1;
    }
}

contract C is Base {
    function f() public pure returns (uint256) {
        return 2;
    }
}
