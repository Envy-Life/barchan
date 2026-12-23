// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 supply;
    mapping(address => uint256) balances;

    event Created(address indexed holder, uint256 amount);

    constructor(address holder, uint256 amount) {
        supply = amount;
        balances[holder] = amount;
        emit Created(holder, amount);
    }

    function totalSupply() external view returns (uint256) {
        return supply;
    }

    function balanceOf(address account) external view returns (uint256) {
        return balances[account];
    }
}
