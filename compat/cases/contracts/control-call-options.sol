// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Peer {
    function info() external payable returns (uint256) {
        return msg.value;
    }
}

contract C {
    function feed(Peer peer) external payable returns (uint256) {
        return peer.info{value: 10, gas: 80000}();
    }
}
