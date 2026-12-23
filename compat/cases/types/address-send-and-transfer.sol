// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    constructor() payable {}

    function pay(address payable to, uint256 amount) external {
        to.transfer(amount);
    }

    function trySend(address payable to, uint256 amount) external returns (bool) {
        return to.send(amount);
    }

    function balances(address other) external view returns (uint256, uint256) {
        return (address(this).balance, other.balance);
    }
}

contract Sink {
    receive() external payable {}
}

contract Closed {}
