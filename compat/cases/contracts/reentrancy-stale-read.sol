// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

interface IPeer {
    function ping() external;
}

contract C {
    uint256 value;

    constructor() {
        value = 1;
    }

    function poke(uint256 v) external {
        value = v;
    }

    function set(address peer, uint256 v) external returns (uint256, uint256) {
        uint256 before = value;
        IPeer(peer).ping();
        uint256 afterwards = value;
        value = v;
        return (before, afterwards);
    }
}

contract Peer {
    function ping() external {
        C(msg.sender).poke(9);
    }
}
