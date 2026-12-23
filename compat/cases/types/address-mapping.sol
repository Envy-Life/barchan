// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    mapping(address => uint256) balances;
    mapping(address => mapping(address => uint256)) allowances;

    function update(uint256 value) external {
        balances[msg.sender] = value;
    }

    function approve(address spender, uint256 value) external {
        allowances[msg.sender][spender] = value;
    }

    function balanceOf(address who) external view returns (uint256) {
        return balances[who];
    }

    function allowance(address owner, address spender) external view returns (uint256) {
        return allowances[owner][spender];
    }
}
