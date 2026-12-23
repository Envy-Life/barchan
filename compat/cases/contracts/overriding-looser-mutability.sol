// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Base {
    function f() public view virtual returns (uint256) {
        return 1;
    }
}

contract C is Base {
    function f() public override returns (uint256) {
        return 2;
    }
}
