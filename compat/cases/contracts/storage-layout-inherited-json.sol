// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

abstract contract Base {
    uint256 supply;
}

contract C is Base {
    mapping(address => uint256) balances;

    function get(address who) external view returns (uint256, uint256) {
        return (supply, balances[who]);
    }
}
