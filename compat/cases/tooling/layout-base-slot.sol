// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Based layout at 0xabc {
    uint256 first;
    mapping(address => uint256) second;

    function set(uint256 v) external {
        first = v;
        second[msg.sender] = v;
    }
}
