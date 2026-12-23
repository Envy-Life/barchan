// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

abstract contract Base {
    function f() public virtual returns (uint256);
}

contract C is Base {}
