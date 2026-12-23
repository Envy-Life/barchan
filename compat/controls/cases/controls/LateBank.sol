// SPDX-License-Identifier: Apache-2.0
// The Bank of contracts/callback.sol, except that it stores nothing until the receiver has returned.
pragma solidity 0.8.30;

interface IReceiver {
    function received(address from, uint256 amount, bytes calldata data) external returns (bytes4);
}

contract LateBank {
    mapping(address => uint256) credit;

    event Sent(address indexed from, address indexed to, uint256 amount);

    constructor() {
        credit[msg.sender] = 100;
    }

    function creditOf(address who) external view returns (uint256) {
        return credit[who];
    }

    function send(address to, uint256 amount, bytes calldata data) external {
        uint256 mine = credit[msg.sender] - amount;
        uint256 theirs = credit[to] + amount;
        emit Sent(msg.sender, to, amount);
        require(IReceiver(to).received(msg.sender, amount, data) == IReceiver.received.selector, "refused");
        credit[msg.sender] = mine;
        credit[to] = theirs;
    }
}
