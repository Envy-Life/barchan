// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

pragma abicoder v2;

contract C {
    address who;

    function set(address account) external {
        who = account;
    }
}
