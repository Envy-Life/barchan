// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

/// One of two equal contracts that call each other.
contract Node {
    uint256 value;

    event Set(address indexed by, uint256 from, uint256 to);

    function read() external view returns (uint256) {
        return value;
    }

    function set(uint256 to) external returns (uint256 from) {
        from = value;
        value = to;
        emit Set(msg.sender, from, to);
    }

    function pull(Node peer) external view returns (uint256) {
        return peer.read() + 1;
    }

    function push(Node peer, uint256 to) external returns (uint256) {
        return peer.set(to);
    }

    /// Calls `peer`, which calls this contract back.
    function bounce(Node peer, uint256 to) external returns (uint256) {
        return peer.push(this, to);
    }
}
