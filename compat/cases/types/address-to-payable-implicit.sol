// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(address a) external pure returns (address payable) {
        address payable p = a;
        return p;
    }
}
