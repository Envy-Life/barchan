// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

abstract contract Base {
    function f() public pure virtual returns (uint256) {
        return 1;
    }
}

contract C is Base {
    function f() external pure override returns (uint256) {
        return 2;
    }
}
