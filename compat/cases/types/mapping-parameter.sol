// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(mapping(uint256 => uint256) storage m) public view returns (uint256) {
        return m[0];
    }
}
