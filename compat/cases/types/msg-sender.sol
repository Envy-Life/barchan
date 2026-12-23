// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function whoami() external view returns (address) {
        return msg.sender;
    }
}

contract Forwarder {
    function ask(C c) external view returns (address) {
        return c.whoami();
    }
}
