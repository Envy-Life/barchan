// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C layout at 2**256 {
    uint256 x;

    function get() external view returns (uint256) {
        return x;
    }
}
