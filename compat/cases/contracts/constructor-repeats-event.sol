// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 supply;

    event Minted(address indexed holder, uint256 amount);

    constructor(address holder, uint256 amount) {
        supply = amount;
        emit Minted(holder, amount);
        emit Minted(address(0), 7);
    }

    function totalSupply() external view returns (uint256) {
        return supply;
    }
}
