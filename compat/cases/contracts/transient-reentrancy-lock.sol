// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

interface IPeer {
    function ping() external;
}

contract C {
    uint256 public entries;
    bool transient locked;

    modifier nonReentrant() {
        require(!locked, "Reentrancy attempt");
        locked = true;
        _;
        locked = false;
    }

    function enter(address peer) external nonReentrant {
        IPeer(peer).ping();
        entries += 1;
    }
}

contract Peer {
    bool attack;

    constructor(bool reenter) {
        attack = reenter;
    }

    function ping() external {
        if (attack) {
            C(msg.sender).enter(address(this));
        }
    }
}
