// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

/// Reports what a call sees.
contract Seen {
    event Context(address indexed sender, uint256 value, address self, address origin, bytes32 data, uint256 balance);

    function look(uint256 tag) external payable returns (address, uint256, address, address, uint256) {
        require(tag != 0);
        emit Context(msg.sender, msg.value, address(this), tx.origin, keccak256(msg.data), address(this).balance);
        return (msg.sender, msg.value, address(this), tx.origin, address(this).balance);
    }
}

/// Passes a call on with one wei less.
contract Relay {
    function pass(Seen to, uint256 tag) external payable returns (address, uint256, address, address, uint256) {
        return to.look{value: msg.value - 1}(tag);
    }
}
