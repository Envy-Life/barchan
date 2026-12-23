// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 x;

    function read() internal view returns (uint256) {
        return x;
    }

    function f() external pure returns (uint256) {
        function () pure returns (uint256) g = read;
        return g();
    }
}
