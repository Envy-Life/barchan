// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f() external pure {
        uint256[] memory x = new uint256[](1);
        x.push(2);
    }
}
