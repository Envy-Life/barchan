// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    mapping(address => uint256) balances;

    function set(uint256 value) external {
        balances[msg.sender] = value;
    }

    function clear() external {
        delete balances[msg.sender];
    }

    function get(address who) external view returns (uint256) {
        return balances[who];
    }
}
