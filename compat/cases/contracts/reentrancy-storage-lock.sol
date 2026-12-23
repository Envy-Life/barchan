// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

interface IPeer {
    function ping() external;
}

contract C {
    bool locked;
    uint256 count;

    function enter(address peer) external {
        require(locked == false);
        locked = true;
        IPeer(peer).ping();
        count = 1;
        locked = false;
    }
}

contract Forward {
    uint256 pings;

    function ping() external {
        pings += 1;
        if (pings > 1) {
            return;
        }
        C(msg.sender).enter(address(this));
    }
}

contract Catch {
    bool caught;
    uint256 pings;

    function ping() external {
        pings += 1;
        if (pings > 1) {
            return;
        }
        try C(msg.sender).enter(address(this)) {}
        catch {
            caught = true;
        }
    }
}
