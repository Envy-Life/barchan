// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    event Received(address indexed from, uint256 value);

    receive() external payable {
        emit Received(msg.sender, msg.value);
    }
}
