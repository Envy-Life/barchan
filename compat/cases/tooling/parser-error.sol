// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Broken {
    uint256 value

    function get() external view returns (uint256) {
        return value;
    }
}
