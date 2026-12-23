// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f() internal pure returns (uint256) {
        return 1;
    }

    function g() external pure returns (uint256) {
        try f() returns (uint256 v) {
            return v;
        } catch {
            return 0;
        }
    }
}
