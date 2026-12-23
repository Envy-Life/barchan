// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    event E(address indexed who, uint256 value);

    function topic() external pure returns (bytes32) {
        return E.selector;
    }
}
