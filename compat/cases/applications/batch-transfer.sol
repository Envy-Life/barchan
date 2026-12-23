// SPDX-License-Identifier: Apache-2.0
// Reference batch transfer over a fixed-supply ledger. A zero recipient ends the batch early and keeps the
// transfers before it. A transfer the sender cannot cover reverts, undoing the whole batch.
pragma solidity 0.8.30;

contract BatchLedger {
    event Transfer(address indexed from, address indexed to, uint256 value);

    mapping(address => uint256) public balanceOf;

    constructor(uint256 supply) {
        balanceOf[msg.sender] = supply;
        emit Transfer(address(0), msg.sender, supply);
    }

    /// Returns how many transfers were made.
    function batchTransfer(address[] calldata to, uint256[] calldata values) external returns (uint256 made) {
        require(to.length == values.length);
        for (uint256 i = 0; i < to.length; i++) {
            if (to[i] == address(0)) break;
            require(balanceOf[msg.sender] >= values[i]);
            balanceOf[msg.sender] -= values[i];
            balanceOf[to[i]] += values[i];
            emit Transfer(msg.sender, to[i], values[i]);
            made++;
        }
    }
}
