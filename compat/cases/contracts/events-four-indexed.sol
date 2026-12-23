// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    event E(address indexed a, address indexed b, address indexed c, address indexed d);

    function fire() external {
        emit E(msg.sender, msg.sender, msg.sender, msg.sender);
    }
}
