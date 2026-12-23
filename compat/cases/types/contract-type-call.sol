// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

interface Peer {
    function answer() external returns (uint256);
    function agree(uint256 x) external returns (bool);
}

contract C {
    function relay(Peer peer) external returns (uint256) {
        return peer.answer();
    }

    function ask(Peer peer, uint256 x) external returns (bool) {
        return peer.agree(x);
    }
}

contract Answering {
    function answer() external pure returns (uint256) {
        return 42;
    }

    function agree(uint256 x) external pure returns (bool) {
        return x == 42;
    }
}
