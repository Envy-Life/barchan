// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(function () internal g) external {
        g();
    }
}
