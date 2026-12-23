// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Undeclared {
    function f() external pure returns (uint256) {
        return missing;
    }
}
