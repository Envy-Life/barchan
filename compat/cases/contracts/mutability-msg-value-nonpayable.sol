// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function amount() external returns (uint256) {
        return msg.value;
    }
}
