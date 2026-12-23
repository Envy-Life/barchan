// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 supply;
    mapping(address => uint256) balances;

    function get(address who) external view returns (uint256, uint256) {
        return (supply, balances[who]);
    }
}
